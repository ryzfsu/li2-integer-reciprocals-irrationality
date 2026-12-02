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

def q11EdgeS005G019082F04U : Rat := ((1661353237890041211629 : Rat) / 336019785482100605000)
def q11EdgeS005G019082F04LogArgument : Rat := ((2865752865777933536320569807044018364833641 : Rat) / 112909296235436908513360843341366025000000)
def q11EdgeS005G019082F04AtanArgument : Rat := ((1661353237890041211629 : Rat) / 325051203243750000000)
theorem q11EdgeS005G019082F04U_exact : q11EdgeS005G019082X + frequencyEdge 4 = q11EdgeS005G019082F04U := by
  have hBridge1 : q11EdgeS005G019082X = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((149264203220588489129 : Int) * 2 + (9 : Int) * 336019785482100605000) * (336019785482100605000 : Int) = (1661353237890041211629 : Int) * 336019785482100605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082X + frequencyEdge 4) = N3.frac (1661353237890041211629) (336019785482100605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G019082F04U = N3.frac (1661353237890041211629) (336019785482100605000) := by simp only [q11EdgeS005G019082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1661353237890041211629 : Int) * 336019785482100605000 = (1661353237890041211629 : Int) * 336019785482100605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G019082X + frequencyEdge 4) = q11EdgeS005G019082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G019082F04LogArgument_exact : q11EdgeS005G019082F04U ^ 2 + q11EdgeS005G019082Y ^ 2 = q11EdgeS005G019082F04LogArgument := by
  have hBridge1 : q11EdgeS005G019082F04U = N3.frac (1661353237890041211629) (336019785482100605000) := by simp only [q11EdgeS005G019082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1661353237890041211629 : Int) * (1661353237890041211629 : Int) * (112909296235436908513360843341366025000000 : Int) = (2760094581047723865798655744544018364833641 : Int) * 336019785482100605000 * 336019785482100605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F04U * q11EdgeS005G019082F04U) = N3.frac (2760094581047723865798655744544018364833641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F04U ^ 2) = (q11EdgeS005G019082F04U * q11EdgeS005G019082F04U) := pow_two q11EdgeS005G019082F04U
  have hBridge8 : (q11EdgeS005G019082F04U ^ 2) = N3.frac (2760094581047723865798655744544018364833641) (112909296235436908513360843341366025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2760094581047723865798655744544018364833641 : Int) * 4516371849417476340534433733654641 + (4226331389208386820876562500000000 : Int) * 112909296235436908513360843341366025000000) * (112909296235436908513360843341366025000000 : Int) = (2865752865777933536320569807044018364833641 : Int) * 112909296235436908513360843341366025000000 * 4516371849417476340534433733654641 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G019082F04U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = N3.frac (2865752865777933536320569807044018364833641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082F04LogArgument = N3.frac (2865752865777933536320569807044018364833641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2865752865777933536320569807044018364833641 : Int) * 112909296235436908513360843341366025000000 = (2865752865777933536320569807044018364833641 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G019082F04U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = q11EdgeS005G019082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G019082F04AtanArgument_exact : q11EdgeS005G019082F04U / q11EdgeS005G019082Y = q11EdgeS005G019082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G019082F04U = N3.frac (1661353237890041211629) (336019785482100605000) := by simp only [q11EdgeS005G019082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65010240648750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1661353237890041211629 : Int) * 67203957096420121 * (325051203243750000000 : Int) = (1661353237890041211629 : Int) * 336019785482100605000 * (65010240648750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F04U / q11EdgeS005G019082Y) = N3.frac (1661353237890041211629) (325051203243750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G019082F04AtanArgument = N3.frac (1661353237890041211629) (325051203243750000000) := by simp only [q11EdgeS005G019082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1661353237890041211629 : Int) * 325051203243750000000 = (1661353237890041211629 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082F04U / q11EdgeS005G019082Y) = q11EdgeS005G019082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G019082F04LogK : Int := 5
def q11EdgeS005G019082F04LogDown : Rat := ((872085133629 : Rat) / 1099511627776)
def q11EdgeS005G019082F04LogUp : Rat := ((436042566815 : Rat) / 549755813888)
def q11EdgeS005G019082F04LogY : Rat := ((-227426494147 : Rat) / 1971596761405)
theorem q11EdgeS005G019082F04LogK_exact : logRed q11EdgeS005G019082F04LogArgument = q11EdgeS005G019082F04LogK := by
  have hBridge1 : q11EdgeS005G019082F04LogArgument = N3.frac (2865752865777933536320569807044018364833641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (112909296235436908513360843341366025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-27382588583009089884228925469848902968039 : Int) * 2865752865777933536320569807044018364833641 + (694997970233985429258302817969992985640695 : Int) * 112909296235436908513360843341366025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G019082F04LogArgument.num = (2865752865777933536320569807044018364833641 : Int) ∧ q11EdgeS005G019082F04LogArgument.den = (112909296235436908513360843341366025000000 : Nat) := N3.canonical hInt2 (-27382588583009089884228925469848902968039) (694997970233985429258302817969992985640695) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 2865752865777933536320569807044018364833641 := by decide +kernel
  have hInt6 : (2865752865777933536320569807044018364833641 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2865752865777933536320569807044018364833641 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 112909296235436908513360843341366025000000 := by decide +kernel
  have hInt9 : (112909296235436908513360843341366025000000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 112909296235436908513360843341366025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3613097479533981072427546986923712800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2865752865777933536320569807044018364833641 : Int) * 1 * (3613097479533981072427546986923712800000000 : Int) = (2865752865777933536320569807044018364833641 : Int) * 112909296235436908513360843341366025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082F04LogArgument / pow2z (5 : Int)) = N3.frac (2865752865777933536320569807044018364833641) (3613097479533981072427546986923712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3613097479533981072427546986923712800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (2865752865777933536320569807044018364833641 : Int) * 3 ≤ (4 : Int) * 3613097479533981072427546986923712800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G019082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (3613097479533981072427546986923712800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 3613097479533981072427546986923712800000000 ≤ (2865752865777933536320569807044018364833641 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G019082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G019082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G019082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2865752865777933536320569807044018364833641 : Int) - (Nat.log2 112909296235436908513360843341366025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G019082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G019082F04LogDown_exact : rdn (q11EdgeS005G019082F04LogArgument / pow2z q11EdgeS005G019082F04LogK) = q11EdgeS005G019082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G019082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G019082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F04LogArgument = N3.frac (2865752865777933536320569807044018364833641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3613097479533981072427546986923712800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2865752865777933536320569807044018364833641 : Int) * 1 * (3613097479533981072427546986923712800000000 : Int) = (2865752865777933536320569807044018364833641 : Int) * 112909296235436908513360843341366025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F04LogArgument / pow2z q11EdgeS005G019082F04LogK) = N3.frac (2865752865777933536320569807044018364833641) (3613097479533981072427546986923712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3613097479533981072427546986923712800000000 : Nat) := by decide +kernel
  have hInt17 : (872085133629 : Int) * 3613097479533981072427546986923712800000000 ≤ (2865752865777933536320569807044018364833641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2865752865777933536320569807044018364833641 : Int) * 1099511627776 < ((872085133629 : Int)+1) * 3613097479533981072427546986923712800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G019082F04LogArgument / pow2z q11EdgeS005G019082F04LogK)) = N3.frac (872085133629) 1099511627776 := root129_rdn_cert (872085133629 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082F04LogDown = N3.frac (872085133629) (1099511627776) := by simp only [q11EdgeS005G019082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (872085133629 : Int) * 1099511627776 = (872085133629 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G019082F04LogArgument / pow2z q11EdgeS005G019082F04LogK)) = q11EdgeS005G019082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082F04LogUp_exact : rup (q11EdgeS005G019082F04LogArgument / pow2z q11EdgeS005G019082F04LogK) = q11EdgeS005G019082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G019082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G019082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F04LogArgument = N3.frac (2865752865777933536320569807044018364833641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3613097479533981072427546986923712800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2865752865777933536320569807044018364833641 : Int) * 1 * (3613097479533981072427546986923712800000000 : Int) = (2865752865777933536320569807044018364833641 : Int) * 112909296235436908513360843341366025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F04LogArgument / pow2z q11EdgeS005G019082F04LogK) = N3.frac (2865752865777933536320569807044018364833641) (3613097479533981072427546986923712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3613097479533981072427546986923712800000000 : Nat) := by decide +kernel
  have hInt17 : ((872085133630 : Int)-1) * 3613097479533981072427546986923712800000000 < (2865752865777933536320569807044018364833641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2865752865777933536320569807044018364833641 : Int) * 1099511627776 ≤ (872085133630 : Int) * 3613097479533981072427546986923712800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G019082F04LogArgument / pow2z q11EdgeS005G019082F04LogK)) = N3.frac (872085133630) 1099511627776 := root129_rup_cert (872085133630 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082F04LogUp = N3.frac (436042566815) (549755813888) := by simp only [q11EdgeS005G019082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (872085133630 : Int) * 549755813888 = (436042566815 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G019082F04LogArgument / pow2z q11EdgeS005G019082F04LogK)) = q11EdgeS005G019082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082F04LogY_exact : logCoordinate q11EdgeS005G019082F04LogDown = q11EdgeS005G019082F04LogY := by
  have hBridge1 : q11EdgeS005G019082F04LogDown = N3.frac (872085133629) (1099511627776) := by simp only [q11EdgeS005G019082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((872085133629 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227426494147 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082F04LogDown - (1 : Rat)) = N3.frac (-227426494147) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((872085133629 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971596761405 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082F04LogDown + (1 : Rat)) = N3.frac (1971596761405) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-227426494147 : Int) * 1099511627776 * (1971596761405 : Int) = (-227426494147 : Int) * 1099511627776 * (1971596761405 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G019082F04LogDown - (1 : Rat)) / (q11EdgeS005G019082F04LogDown + (1 : Rat))) = N3.frac (-227426494147) (1971596761405) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G019082F04LogDown = ((q11EdgeS005G019082F04LogDown - (1 : Rat)) / (q11EdgeS005G019082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G019082F04LogDown = N3.frac (-227426494147) (1971596761405) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G019082F04LogY = N3.frac (-227426494147) (1971596761405) := by simp only [q11EdgeS005G019082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-227426494147 : Int) * 1971596761405 = (-227426494147 : Int) * 1971596761405 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G019082F04LogDown = q11EdgeS005G019082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G019082F04LogH0 : Rat := ((617805296539558406969591987644100266735916242640528176315463660723188162966558217519508000794772245196966098984836625023202012 : Rat) / 615055343050453540610775069320010291033970841619202763128052273755704660574933403852577426816228065387386511563059815361328125)
def q11EdgeS005G019082F04LogH1 : Rat := ((53167132186843635523821479391485884614561298529440413400082833637312285277072479504960016789616546343 : Rat) / 158226056210200862343684595154680527704656617880867597585254378130536078589370925791267873129145703125)
def q11EdgeS005G019082F04LogH2 : Rat := ((8219071008274208240813428735394378107258023225334927727398197071345103510752 : Rat) / 40704442529783794810232639403347680370815390751380830095417268226882327078125)
def q11EdgeS005G019082F04LogH3 : Rat := ((1511567178091833584743505918259113461162378140844703 : Rat) / 10471420961534742807332329277187958954654475807533125)
def q11EdgeS005G019082F04LogH4 : Rat := ((43224636977569488300632756 : Rat) / 384832185168685765259828475)
def q11EdgeS005G019082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082F04LogP1 : Rat := ((51722810239995425257609 : Rat) / 3887193789582684497574025)
def q11EdgeS005G019082F04LogP2 : Rat := ((2675249099122575620534826867160587944012396881 : Rat) / 15110275557770191641172192319174543946110354700625)
def q11EdgeS005G019082F04LogP3 : Rat := ((138371401498635690745512856753804414032423902816058904393358973117529 : Rat) / 58736569307047322958488657147687850462937071791314329142016260067651265625)
def q11EdgeS005G019082F04LogP4 : Rat := ((7156957742356152437805347731734209041014627592891819291723314193813732369263759010658528161 : Rat) / 228320427431747276109212980021184022661842161444253387568909636552000113404575650492450033375390625)
def q11EdgeS005G019082F04LogP5 : Rat := ((370177967203553341799144850438926034229617099869366756999675902134535303000689564145953589725293100850396206027049 : Rat) / 887525747547552006653355078383853233815253739710249297443076874106355931565560467319736546632363730717729453914949228515625)
def q11EdgeS005G019082F04LogP6 : Rat := ((19146644752696639482756248990327193717699377534517081814883957554939807814362812889433741901156818976068190672759639588508902489247065841 : Rat) / 3449984573961573636711164828519456846203902353797459597453578571638160190090712228015363368225839635535034120975498601698040711234818740664306640625)
theorem q11EdgeS005G019082F04LogH6_exact : hsum (q11EdgeS005G019082F04LogY ^ 2) 6 0 = q11EdgeS005G019082F04LogH6 := by
  have hBridge1 : q11EdgeS005G019082F04LogY = N3.frac (-227426494147) (1971596761405) := by simp only [q11EdgeS005G019082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-227426494147 : Int) * (-227426494147 : Int) * (3887193789582684497574025 : Int) = (51722810239995425257609 : Int) * 1971596761405 * 1971596761405 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) = N3.frac (51722810239995425257609) (3887193789582684497574025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F04LogY ^ 2) = (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) := pow_two q11EdgeS005G019082F04LogY
  have hBridge8 : (q11EdgeS005G019082F04LogY ^ 2) = N3.frac (51722810239995425257609) (3887193789582684497574025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G019082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G019082F04LogH5_exact : hsum (q11EdgeS005G019082F04LogY ^ 2) 5 1 = q11EdgeS005G019082F04LogH5 := by
  have hBridge1 : q11EdgeS005G019082F04LogY = N3.frac (-227426494147) (1971596761405) := by simp only [q11EdgeS005G019082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-227426494147 : Int) * (-227426494147 : Int) * (3887193789582684497574025 : Int) = (51722810239995425257609 : Int) * 1971596761405 * 1971596761405 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) = N3.frac (51722810239995425257609) (3887193789582684497574025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F04LogY ^ 2) = (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) := pow_two q11EdgeS005G019082F04LogY
  have hBridge8 : (q11EdgeS005G019082F04LogY ^ 2) = N3.frac (51722810239995425257609) (3887193789582684497574025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (51722810239995425257609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3887193789582684497574025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F04LogY ^ 2) * q11EdgeS005G019082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082F04LogY ^ 2) * q11EdgeS005G019082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082F04LogY ^ 2) * q11EdgeS005G019082F04LogH6)) = q11EdgeS005G019082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F04LogY ^ 2) 5 0 q11EdgeS005G019082F04LogH6 q11EdgeS005G019082F04LogH5 q11EdgeS005G019082F04LogH6_exact hBridge32
theorem q11EdgeS005G019082F04LogH4_exact : hsum (q11EdgeS005G019082F04LogY ^ 2) 4 2 = q11EdgeS005G019082F04LogH4 := by
  have hBridge1 : q11EdgeS005G019082F04LogY = N3.frac (-227426494147) (1971596761405) := by simp only [q11EdgeS005G019082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-227426494147 : Int) * (-227426494147 : Int) * (3887193789582684497574025 : Int) = (51722810239995425257609 : Int) * 1971596761405 * 1971596761405 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) = N3.frac (51722810239995425257609) (3887193789582684497574025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F04LogY ^ 2) = (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) := pow_two q11EdgeS005G019082F04LogY
  have hBridge8 : (q11EdgeS005G019082F04LogY ^ 2) = N3.frac (51722810239995425257609) (3887193789582684497574025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F04LogH4 = N3.frac (43224636977569488300632756) (384832185168685765259828475) := by simp only [q11EdgeS005G019082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42759131685409529473314275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (51722810239995425257609 : Int) * (1 : Int) * (42759131685409529473314275 : Int) = (51722810239995425257609 : Int) * 3887193789582684497574025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F04LogY ^ 2) * q11EdgeS005G019082F04LogH5) = N3.frac (51722810239995425257609) (42759131685409529473314275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42759131685409529473314275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (384832185168685765259828475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 42759131685409529473314275 + (51722810239995425257609 : Int) * 9) * (384832185168685765259828475 : Int) = (43224636977569488300632756 : Int) * 9 * 42759131685409529473314275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082F04LogY ^ 2) * q11EdgeS005G019082F04LogH5)) = N3.frac (43224636977569488300632756) (384832185168685765259828475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384832185168685765259828475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (384832185168685765259828475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43224636977569488300632756 : Int) * 384832185168685765259828475 = (43224636977569488300632756 : Int) * 384832185168685765259828475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082F04LogY ^ 2) * q11EdgeS005G019082F04LogH5)) = q11EdgeS005G019082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F04LogY ^ 2) 4 1 q11EdgeS005G019082F04LogH5 q11EdgeS005G019082F04LogH4 q11EdgeS005G019082F04LogH5_exact hBridge32
theorem q11EdgeS005G019082F04LogH3_exact : hsum (q11EdgeS005G019082F04LogY ^ 2) 3 3 = q11EdgeS005G019082F04LogH3 := by
  have hBridge1 : q11EdgeS005G019082F04LogY = N3.frac (-227426494147) (1971596761405) := by simp only [q11EdgeS005G019082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-227426494147 : Int) * (-227426494147 : Int) * (3887193789582684497574025 : Int) = (51722810239995425257609 : Int) * 1971596761405 * 1971596761405 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) = N3.frac (51722810239995425257609) (3887193789582684497574025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F04LogY ^ 2) = (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) := pow_two q11EdgeS005G019082F04LogY
  have hBridge8 : (q11EdgeS005G019082F04LogY ^ 2) = N3.frac (51722810239995425257609) (3887193789582684497574025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F04LogH3 = N3.frac (1511567178091833584743505918259113461162378140844703) (10471420961534742807332329277187958954654475807533125) := by simp only [q11EdgeS005G019082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F04LogH4 = N3.frac (43224636977569488300632756) (384832185168685765259828475) := by simp only [q11EdgeS005G019082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (384832185168685765259828475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1495917280219248972476047039598279850664925115361875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (51722810239995425257609 : Int) * (43224636977569488300632756 : Int) * (1495917280219248972476047039598279850664925115361875 : Int) = (2235699696083516038208411237261944356779003640404 : Int) * 3887193789582684497574025 * 384832185168685765259828475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F04LogY ^ 2) * q11EdgeS005G019082F04LogH4) = N3.frac (2235699696083516038208411237261944356779003640404) (1495917280219248972476047039598279850664925115361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1495917280219248972476047039598279850664925115361875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10471420961534742807332329277187958954654475807533125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1495917280219248972476047039598279850664925115361875 + (2235699696083516038208411237261944356779003640404 : Int) * 7) * (10471420961534742807332329277187958954654475807533125 : Int) = (1511567178091833584743505918259113461162378140844703 : Int) * 7 * 1495917280219248972476047039598279850664925115361875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082F04LogY ^ 2) * q11EdgeS005G019082F04LogH4)) = N3.frac (1511567178091833584743505918259113461162378140844703) (10471420961534742807332329277187958954654475807533125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10471420961534742807332329277187958954654475807533125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10471420961534742807332329277187958954654475807533125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1511567178091833584743505918259113461162378140844703 : Int) * 10471420961534742807332329277187958954654475807533125 = (1511567178091833584743505918259113461162378140844703 : Int) * 10471420961534742807332329277187958954654475807533125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082F04LogY ^ 2) * q11EdgeS005G019082F04LogH4)) = q11EdgeS005G019082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F04LogY ^ 2) 3 2 q11EdgeS005G019082F04LogH4 q11EdgeS005G019082F04LogH3 q11EdgeS005G019082F04LogH4_exact hBridge32
theorem q11EdgeS005G019082F04LogH2_exact : hsum (q11EdgeS005G019082F04LogY ^ 2) 2 4 = q11EdgeS005G019082F04LogH2 := by
  have hBridge1 : q11EdgeS005G019082F04LogY = N3.frac (-227426494147) (1971596761405) := by simp only [q11EdgeS005G019082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-227426494147 : Int) * (-227426494147 : Int) * (3887193789582684497574025 : Int) = (51722810239995425257609 : Int) * 1971596761405 * 1971596761405 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) = N3.frac (51722810239995425257609) (3887193789582684497574025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F04LogY ^ 2) = (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) := pow_two q11EdgeS005G019082F04LogY
  have hBridge8 : (q11EdgeS005G019082F04LogY ^ 2) = N3.frac (51722810239995425257609) (3887193789582684497574025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F04LogH2 = N3.frac (8219071008274208240813428735394378107258023225334927727398197071345103510752) (40704442529783794810232639403347680370815390751380830095417268226882327078125) := by simp only [q11EdgeS005G019082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F04LogH3 = N3.frac (1511567178091833584743505918259113461162378140844703) (10471420961534742807332329277187958954654475807533125) := by simp only [q11EdgeS005G019082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10471420961534742807332329277187958954654475807533125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40704442529783794810232639403347680370815390751380830095417268226882327078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (51722810239995425257609 : Int) * (1511567178091833584743505918259113461162378140844703 : Int) * (40704442529783794810232639403347680370815390751380830095417268226882327078125 : Int) = (78182502317449278766900854724842033094945075058761708314743425968638095127 : Int) * 3887193789582684497574025 * 10471420961534742807332329277187958954654475807533125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F04LogY ^ 2) * q11EdgeS005G019082F04LogH3) = N3.frac (78182502317449278766900854724842033094945075058761708314743425968638095127) (40704442529783794810232639403347680370815390751380830095417268226882327078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40704442529783794810232639403347680370815390751380830095417268226882327078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (40704442529783794810232639403347680370815390751380830095417268226882327078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40704442529783794810232639403347680370815390751380830095417268226882327078125 + (78182502317449278766900854724842033094945075058761708314743425968638095127 : Int) * 5) * (40704442529783794810232639403347680370815390751380830095417268226882327078125 : Int) = (8219071008274208240813428735394378107258023225334927727398197071345103510752 : Int) * 5 * 40704442529783794810232639403347680370815390751380830095417268226882327078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082F04LogY ^ 2) * q11EdgeS005G019082F04LogH3)) = N3.frac (8219071008274208240813428735394378107258023225334927727398197071345103510752) (40704442529783794810232639403347680370815390751380830095417268226882327078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40704442529783794810232639403347680370815390751380830095417268226882327078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40704442529783794810232639403347680370815390751380830095417268226882327078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8219071008274208240813428735394378107258023225334927727398197071345103510752 : Int) * 40704442529783794810232639403347680370815390751380830095417268226882327078125 = (8219071008274208240813428735394378107258023225334927727398197071345103510752 : Int) * 40704442529783794810232639403347680370815390751380830095417268226882327078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082F04LogY ^ 2) * q11EdgeS005G019082F04LogH3)) = q11EdgeS005G019082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F04LogY ^ 2) 2 3 q11EdgeS005G019082F04LogH3 q11EdgeS005G019082F04LogH2 q11EdgeS005G019082F04LogH3_exact hBridge32
theorem q11EdgeS005G019082F04LogH1_exact : hsum (q11EdgeS005G019082F04LogY ^ 2) 1 5 = q11EdgeS005G019082F04LogH1 := by
  have hBridge1 : q11EdgeS005G019082F04LogY = N3.frac (-227426494147) (1971596761405) := by simp only [q11EdgeS005G019082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-227426494147 : Int) * (-227426494147 : Int) * (3887193789582684497574025 : Int) = (51722810239995425257609 : Int) * 1971596761405 * 1971596761405 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) = N3.frac (51722810239995425257609) (3887193789582684497574025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F04LogY ^ 2) = (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) := pow_two q11EdgeS005G019082F04LogY
  have hBridge8 : (q11EdgeS005G019082F04LogY ^ 2) = N3.frac (51722810239995425257609) (3887193789582684497574025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F04LogH1 = N3.frac (53167132186843635523821479391485884614561298529440413400082833637312285277072479504960016789616546343) (158226056210200862343684595154680527704656617880867597585254378130536078589370925791267873129145703125) := by simp only [q11EdgeS005G019082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F04LogH2 = N3.frac (8219071008274208240813428735394378107258023225334927727398197071345103510752) (40704442529783794810232639403347680370815390751380830095417268226882327078125) := by simp only [q11EdgeS005G019082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40704442529783794810232639403347680370815390751380830095417268226882327078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (158226056210200862343684595154680527704656617880867597585254378130536078589370925791267873129145703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (51722810239995425257609 : Int) * (8219071008274208240813428735394378107258023225334927727398197071345103510752 : Int) * (158226056210200862343684595154680527704656617880867597585254378130536078589370925791267873129145703125 : Int) = (425113450110014742593281006592375379675759235817880871664707593800259080615504241204059079901311968 : Int) * 3887193789582684497574025 * 40704442529783794810232639403347680370815390751380830095417268226882327078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F04LogY ^ 2) * q11EdgeS005G019082F04LogH2) = N3.frac (425113450110014742593281006592375379675759235817880871664707593800259080615504241204059079901311968) (158226056210200862343684595154680527704656617880867597585254378130536078589370925791267873129145703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (158226056210200862343684595154680527704656617880867597585254378130536078589370925791267873129145703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (158226056210200862343684595154680527704656617880867597585254378130536078589370925791267873129145703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 158226056210200862343684595154680527704656617880867597585254378130536078589370925791267873129145703125 + (425113450110014742593281006592375379675759235817880871664707593800259080615504241204059079901311968 : Int) * 3) * (158226056210200862343684595154680527704656617880867597585254378130536078589370925791267873129145703125 : Int) = (53167132186843635523821479391485884614561298529440413400082833637312285277072479504960016789616546343 : Int) * 3 * 158226056210200862343684595154680527704656617880867597585254378130536078589370925791267873129145703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082F04LogY ^ 2) * q11EdgeS005G019082F04LogH2)) = N3.frac (53167132186843635523821479391485884614561298529440413400082833637312285277072479504960016789616546343) (158226056210200862343684595154680527704656617880867597585254378130536078589370925791267873129145703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158226056210200862343684595154680527704656617880867597585254378130536078589370925791267873129145703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (158226056210200862343684595154680527704656617880867597585254378130536078589370925791267873129145703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (53167132186843635523821479391485884614561298529440413400082833637312285277072479504960016789616546343 : Int) * 158226056210200862343684595154680527704656617880867597585254378130536078589370925791267873129145703125 = (53167132186843635523821479391485884614561298529440413400082833637312285277072479504960016789616546343 : Int) * 158226056210200862343684595154680527704656617880867597585254378130536078589370925791267873129145703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082F04LogY ^ 2) * q11EdgeS005G019082F04LogH2)) = q11EdgeS005G019082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F04LogY ^ 2) 1 4 q11EdgeS005G019082F04LogH2 q11EdgeS005G019082F04LogH1 q11EdgeS005G019082F04LogH2_exact hBridge32
theorem q11EdgeS005G019082F04LogH0_exact : hsum (q11EdgeS005G019082F04LogY ^ 2) 0 6 = q11EdgeS005G019082F04LogH0 := by
  have hBridge1 : q11EdgeS005G019082F04LogY = N3.frac (-227426494147) (1971596761405) := by simp only [q11EdgeS005G019082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-227426494147 : Int) * (-227426494147 : Int) * (3887193789582684497574025 : Int) = (51722810239995425257609 : Int) * 1971596761405 * 1971596761405 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) = N3.frac (51722810239995425257609) (3887193789582684497574025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F04LogY ^ 2) = (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) := pow_two q11EdgeS005G019082F04LogY
  have hBridge8 : (q11EdgeS005G019082F04LogY ^ 2) = N3.frac (51722810239995425257609) (3887193789582684497574025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F04LogH0 = N3.frac (617805296539558406969591987644100266735916242640528176315463660723188162966558217519508000794772245196966098984836625023202012) (615055343050453540610775069320010291033970841619202763128052273755704660574933403852577426816228065387386511563059815361328125) := by simp only [q11EdgeS005G019082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F04LogH1 = N3.frac (53167132186843635523821479391485884614561298529440413400082833637312285277072479504960016789616546343) (158226056210200862343684595154680527704656617880867597585254378130536078589370925791267873129145703125) := by simp only [q11EdgeS005G019082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (158226056210200862343684595154680527704656617880867597585254378130536078589370925791267873129145703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (615055343050453540610775069320010291033970841619202763128052273755704660574933403852577426816228065387386511563059815361328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (51722810239995425257609 : Int) * (53167132186843635523821479391485884614561298529440413400082833637312285277072479504960016789616546343 : Int) * (615055343050453540610775069320010291033970841619202763128052273755704660574933403852577426816228065387386511563059815361328125 : Int) = (2749953489104866358816918324089975701945401021325413187411386967483502391624813666930573978544179809579587421776809661873887 : Int) * 3887193789582684497574025 * 158226056210200862343684595154680527704656617880867597585254378130536078589370925791267873129145703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F04LogY ^ 2) * q11EdgeS005G019082F04LogH1) = N3.frac (2749953489104866358816918324089975701945401021325413187411386967483502391624813666930573978544179809579587421776809661873887) (615055343050453540610775069320010291033970841619202763128052273755704660574933403852577426816228065387386511563059815361328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (615055343050453540610775069320010291033970841619202763128052273755704660574933403852577426816228065387386511563059815361328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (615055343050453540610775069320010291033970841619202763128052273755704660574933403852577426816228065387386511563059815361328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 615055343050453540610775069320010291033970841619202763128052273755704660574933403852577426816228065387386511563059815361328125 + (2749953489104866358816918324089975701945401021325413187411386967483502391624813666930573978544179809579587421776809661873887 : Int) * 1) * (615055343050453540610775069320010291033970841619202763128052273755704660574933403852577426816228065387386511563059815361328125 : Int) = (617805296539558406969591987644100266735916242640528176315463660723188162966558217519508000794772245196966098984836625023202012 : Int) * 1 * 615055343050453540610775069320010291033970841619202763128052273755704660574933403852577426816228065387386511563059815361328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082F04LogY ^ 2) * q11EdgeS005G019082F04LogH1)) = N3.frac (617805296539558406969591987644100266735916242640528176315463660723188162966558217519508000794772245196966098984836625023202012) (615055343050453540610775069320010291033970841619202763128052273755704660574933403852577426816228065387386511563059815361328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (615055343050453540610775069320010291033970841619202763128052273755704660574933403852577426816228065387386511563059815361328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (615055343050453540610775069320010291033970841619202763128052273755704660574933403852577426816228065387386511563059815361328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (617805296539558406969591987644100266735916242640528176315463660723188162966558217519508000794772245196966098984836625023202012 : Int) * 615055343050453540610775069320010291033970841619202763128052273755704660574933403852577426816228065387386511563059815361328125 = (617805296539558406969591987644100266735916242640528176315463660723188162966558217519508000794772245196966098984836625023202012 : Int) * 615055343050453540610775069320010291033970841619202763128052273755704660574933403852577426816228065387386511563059815361328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082F04LogY ^ 2) * q11EdgeS005G019082F04LogH1)) = q11EdgeS005G019082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F04LogY ^ 2) 0 5 q11EdgeS005G019082F04LogH1 q11EdgeS005G019082F04LogH0 q11EdgeS005G019082F04LogH1_exact hBridge32
theorem q11EdgeS005G019082F04LogP0_exact : (q11EdgeS005G019082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G019082F04LogP0 := by
  have hBridge1 : q11EdgeS005G019082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G019082F04LogP1_exact : (q11EdgeS005G019082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G019082F04LogP1 := by
  have hBridge1 : q11EdgeS005G019082F04LogP1 = N3.frac (51722810239995425257609) (3887193789582684497574025) := by simp only [q11EdgeS005G019082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F04LogY = N3.frac (-227426494147) (1971596761405) := by simp only [q11EdgeS005G019082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-227426494147 : Int) * (-227426494147 : Int) * (3887193789582684497574025 : Int) = (51722810239995425257609 : Int) * 1971596761405 * 1971596761405 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) = N3.frac (51722810239995425257609) (3887193789582684497574025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F04LogY ^ 2) = (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) := pow_two q11EdgeS005G019082F04LogY
  have hBridge10 : (q11EdgeS005G019082F04LogY ^ 2) = N3.frac (51722810239995425257609) (3887193789582684497574025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (51722810239995425257609 : Int) * (3887193789582684497574025 : Int) = (51722810239995425257609 : Int) * 1 * 3887193789582684497574025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F04LogP0 * (q11EdgeS005G019082F04LogY ^ 2)) = N3.frac (51722810239995425257609) (3887193789582684497574025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (51722810239995425257609 : Int) * 3887193789582684497574025 = (51722810239995425257609 : Int) * 3887193789582684497574025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F04LogP0 * (q11EdgeS005G019082F04LogY ^ 2)) = q11EdgeS005G019082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F04LogY ^ 2) 0 q11EdgeS005G019082F04LogP0 q11EdgeS005G019082F04LogP1 q11EdgeS005G019082F04LogP0_exact hBridge19
theorem q11EdgeS005G019082F04LogP2_exact : (q11EdgeS005G019082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G019082F04LogP2 := by
  have hBridge1 : q11EdgeS005G019082F04LogP2 = N3.frac (2675249099122575620534826867160587944012396881) (15110275557770191641172192319174543946110354700625) := by simp only [q11EdgeS005G019082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F04LogP1 = N3.frac (51722810239995425257609) (3887193789582684497574025) := by simp only [q11EdgeS005G019082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F04LogY = N3.frac (-227426494147) (1971596761405) := by simp only [q11EdgeS005G019082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-227426494147 : Int) * (-227426494147 : Int) * (3887193789582684497574025 : Int) = (51722810239995425257609 : Int) * 1971596761405 * 1971596761405 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) = N3.frac (51722810239995425257609) (3887193789582684497574025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F04LogY ^ 2) = (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) := pow_two q11EdgeS005G019082F04LogY
  have hBridge10 : (q11EdgeS005G019082F04LogY ^ 2) = N3.frac (51722810239995425257609) (3887193789582684497574025) := hBridge9.trans hBridge8
  have hInt11 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15110275557770191641172192319174543946110354700625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (51722810239995425257609 : Int) * (51722810239995425257609 : Int) * (15110275557770191641172192319174543946110354700625 : Int) = (2675249099122575620534826867160587944012396881 : Int) * 3887193789582684497574025 * 3887193789582684497574025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F04LogP1 * (q11EdgeS005G019082F04LogY ^ 2)) = N3.frac (2675249099122575620534826867160587944012396881) (15110275557770191641172192319174543946110354700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15110275557770191641172192319174543946110354700625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15110275557770191641172192319174543946110354700625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2675249099122575620534826867160587944012396881 : Int) * 15110275557770191641172192319174543946110354700625 = (2675249099122575620534826867160587944012396881 : Int) * 15110275557770191641172192319174543946110354700625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F04LogP1 * (q11EdgeS005G019082F04LogY ^ 2)) = q11EdgeS005G019082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F04LogY ^ 2) 1 q11EdgeS005G019082F04LogP1 q11EdgeS005G019082F04LogP2 q11EdgeS005G019082F04LogP1_exact hBridge19
theorem q11EdgeS005G019082F04LogP3_exact : (q11EdgeS005G019082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G019082F04LogP3 := by
  have hBridge1 : q11EdgeS005G019082F04LogP3 = N3.frac (138371401498635690745512856753804414032423902816058904393358973117529) (58736569307047322958488657147687850462937071791314329142016260067651265625) := by simp only [q11EdgeS005G019082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F04LogP2 = N3.frac (2675249099122575620534826867160587944012396881) (15110275557770191641172192319174543946110354700625) := by simp only [q11EdgeS005G019082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F04LogY = N3.frac (-227426494147) (1971596761405) := by simp only [q11EdgeS005G019082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-227426494147 : Int) * (-227426494147 : Int) * (3887193789582684497574025 : Int) = (51722810239995425257609 : Int) * 1971596761405 * 1971596761405 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) = N3.frac (51722810239995425257609) (3887193789582684497574025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F04LogY ^ 2) = (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) := pow_two q11EdgeS005G019082F04LogY
  have hBridge10 : (q11EdgeS005G019082F04LogY ^ 2) = N3.frac (51722810239995425257609) (3887193789582684497574025) := hBridge9.trans hBridge8
  have hInt11 : (15110275557770191641172192319174543946110354700625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (58736569307047322958488657147687850462937071791314329142016260067651265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2675249099122575620534826867160587944012396881 : Int) * (51722810239995425257609 : Int) * (58736569307047322958488657147687850462937071791314329142016260067651265625 : Int) = (138371401498635690745512856753804414032423902816058904393358973117529 : Int) * 15110275557770191641172192319174543946110354700625 * 3887193789582684497574025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F04LogP2 * (q11EdgeS005G019082F04LogY ^ 2)) = N3.frac (138371401498635690745512856753804414032423902816058904393358973117529) (58736569307047322958488657147687850462937071791314329142016260067651265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58736569307047322958488657147687850462937071791314329142016260067651265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (58736569307047322958488657147687850462937071791314329142016260067651265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (138371401498635690745512856753804414032423902816058904393358973117529 : Int) * 58736569307047322958488657147687850462937071791314329142016260067651265625 = (138371401498635690745512856753804414032423902816058904393358973117529 : Int) * 58736569307047322958488657147687850462937071791314329142016260067651265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F04LogP2 * (q11EdgeS005G019082F04LogY ^ 2)) = q11EdgeS005G019082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F04LogY ^ 2) 2 q11EdgeS005G019082F04LogP2 q11EdgeS005G019082F04LogP3 q11EdgeS005G019082F04LogP2_exact hBridge19
theorem q11EdgeS005G019082F04LogP4_exact : (q11EdgeS005G019082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G019082F04LogP4 := by
  have hBridge1 : q11EdgeS005G019082F04LogP4 = N3.frac (7156957742356152437805347731734209041014627592891819291723314193813732369263759010658528161) (228320427431747276109212980021184022661842161444253387568909636552000113404575650492450033375390625) := by simp only [q11EdgeS005G019082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F04LogP3 = N3.frac (138371401498635690745512856753804414032423902816058904393358973117529) (58736569307047322958488657147687850462937071791314329142016260067651265625) := by simp only [q11EdgeS005G019082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F04LogY = N3.frac (-227426494147) (1971596761405) := by simp only [q11EdgeS005G019082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-227426494147 : Int) * (-227426494147 : Int) * (3887193789582684497574025 : Int) = (51722810239995425257609 : Int) * 1971596761405 * 1971596761405 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) = N3.frac (51722810239995425257609) (3887193789582684497574025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F04LogY ^ 2) = (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) := pow_two q11EdgeS005G019082F04LogY
  have hBridge10 : (q11EdgeS005G019082F04LogY ^ 2) = N3.frac (51722810239995425257609) (3887193789582684497574025) := hBridge9.trans hBridge8
  have hInt11 : (58736569307047322958488657147687850462937071791314329142016260067651265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (228320427431747276109212980021184022661842161444253387568909636552000113404575650492450033375390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (138371401498635690745512856753804414032423902816058904393358973117529 : Int) * (51722810239995425257609 : Int) * (228320427431747276109212980021184022661842161444253387568909636552000113404575650492450033375390625 : Int) = (7156957742356152437805347731734209041014627592891819291723314193813732369263759010658528161 : Int) * 58736569307047322958488657147687850462937071791314329142016260067651265625 * 3887193789582684497574025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F04LogP3 * (q11EdgeS005G019082F04LogY ^ 2)) = N3.frac (7156957742356152437805347731734209041014627592891819291723314193813732369263759010658528161) (228320427431747276109212980021184022661842161444253387568909636552000113404575650492450033375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228320427431747276109212980021184022661842161444253387568909636552000113404575650492450033375390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (228320427431747276109212980021184022661842161444253387568909636552000113404575650492450033375390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7156957742356152437805347731734209041014627592891819291723314193813732369263759010658528161 : Int) * 228320427431747276109212980021184022661842161444253387568909636552000113404575650492450033375390625 = (7156957742356152437805347731734209041014627592891819291723314193813732369263759010658528161 : Int) * 228320427431747276109212980021184022661842161444253387568909636552000113404575650492450033375390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F04LogP3 * (q11EdgeS005G019082F04LogY ^ 2)) = q11EdgeS005G019082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F04LogY ^ 2) 3 q11EdgeS005G019082F04LogP3 q11EdgeS005G019082F04LogP4 q11EdgeS005G019082F04LogP3_exact hBridge19
theorem q11EdgeS005G019082F04LogP5_exact : (q11EdgeS005G019082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G019082F04LogP5 := by
  have hBridge1 : q11EdgeS005G019082F04LogP5 = N3.frac (370177967203553341799144850438926034229617099869366756999675902134535303000689564145953589725293100850396206027049) (887525747547552006653355078383853233815253739710249297443076874106355931565560467319736546632363730717729453914949228515625) := by simp only [q11EdgeS005G019082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F04LogP4 = N3.frac (7156957742356152437805347731734209041014627592891819291723314193813732369263759010658528161) (228320427431747276109212980021184022661842161444253387568909636552000113404575650492450033375390625) := by simp only [q11EdgeS005G019082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F04LogY = N3.frac (-227426494147) (1971596761405) := by simp only [q11EdgeS005G019082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-227426494147 : Int) * (-227426494147 : Int) * (3887193789582684497574025 : Int) = (51722810239995425257609 : Int) * 1971596761405 * 1971596761405 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) = N3.frac (51722810239995425257609) (3887193789582684497574025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F04LogY ^ 2) = (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) := pow_two q11EdgeS005G019082F04LogY
  have hBridge10 : (q11EdgeS005G019082F04LogY ^ 2) = N3.frac (51722810239995425257609) (3887193789582684497574025) := hBridge9.trans hBridge8
  have hInt11 : (228320427431747276109212980021184022661842161444253387568909636552000113404575650492450033375390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (887525747547552006653355078383853233815253739710249297443076874106355931565560467319736546632363730717729453914949228515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7156957742356152437805347731734209041014627592891819291723314193813732369263759010658528161 : Int) * (51722810239995425257609 : Int) * (887525747547552006653355078383853233815253739710249297443076874106355931565560467319736546632363730717729453914949228515625 : Int) = (370177967203553341799144850438926034229617099869366756999675902134535303000689564145953589725293100850396206027049 : Int) * 228320427431747276109212980021184022661842161444253387568909636552000113404575650492450033375390625 * 3887193789582684497574025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F04LogP4 * (q11EdgeS005G019082F04LogY ^ 2)) = N3.frac (370177967203553341799144850438926034229617099869366756999675902134535303000689564145953589725293100850396206027049) (887525747547552006653355078383853233815253739710249297443076874106355931565560467319736546632363730717729453914949228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (887525747547552006653355078383853233815253739710249297443076874106355931565560467319736546632363730717729453914949228515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (887525747547552006653355078383853233815253739710249297443076874106355931565560467319736546632363730717729453914949228515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (370177967203553341799144850438926034229617099869366756999675902134535303000689564145953589725293100850396206027049 : Int) * 887525747547552006653355078383853233815253739710249297443076874106355931565560467319736546632363730717729453914949228515625 = (370177967203553341799144850438926034229617099869366756999675902134535303000689564145953589725293100850396206027049 : Int) * 887525747547552006653355078383853233815253739710249297443076874106355931565560467319736546632363730717729453914949228515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F04LogP4 * (q11EdgeS005G019082F04LogY ^ 2)) = q11EdgeS005G019082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F04LogY ^ 2) 4 q11EdgeS005G019082F04LogP4 q11EdgeS005G019082F04LogP5 q11EdgeS005G019082F04LogP4_exact hBridge19
theorem q11EdgeS005G019082F04LogP6_exact : (q11EdgeS005G019082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G019082F04LogP6 := by
  have hBridge1 : q11EdgeS005G019082F04LogP6 = N3.frac (19146644752696639482756248990327193717699377534517081814883957554939807814362812889433741901156818976068190672759639588508902489247065841) (3449984573961573636711164828519456846203902353797459597453578571638160190090712228015363368225839635535034120975498601698040711234818740664306640625) := by simp only [q11EdgeS005G019082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F04LogP5 = N3.frac (370177967203553341799144850438926034229617099869366756999675902134535303000689564145953589725293100850396206027049) (887525747547552006653355078383853233815253739710249297443076874106355931565560467319736546632363730717729453914949228515625) := by simp only [q11EdgeS005G019082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F04LogY = N3.frac (-227426494147) (1971596761405) := by simp only [q11EdgeS005G019082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-227426494147 : Int) * (-227426494147 : Int) * (3887193789582684497574025 : Int) = (51722810239995425257609 : Int) * 1971596761405 * 1971596761405 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) = N3.frac (51722810239995425257609) (3887193789582684497574025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F04LogY ^ 2) = (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) := pow_two q11EdgeS005G019082F04LogY
  have hBridge10 : (q11EdgeS005G019082F04LogY ^ 2) = N3.frac (51722810239995425257609) (3887193789582684497574025) := hBridge9.trans hBridge8
  have hInt11 : (887525747547552006653355078383853233815253739710249297443076874106355931565560467319736546632363730717729453914949228515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3449984573961573636711164828519456846203902353797459597453578571638160190090712228015363368225839635535034120975498601698040711234818740664306640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (370177967203553341799144850438926034229617099869366756999675902134535303000689564145953589725293100850396206027049 : Int) * (51722810239995425257609 : Int) * (3449984573961573636711164828519456846203902353797459597453578571638160190090712228015363368225839635535034120975498601698040711234818740664306640625 : Int) = (19146644752696639482756248990327193717699377534517081814883957554939807814362812889433741901156818976068190672759639588508902489247065841 : Int) * 887525747547552006653355078383853233815253739710249297443076874106355931565560467319736546632363730717729453914949228515625 * 3887193789582684497574025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F04LogP5 * (q11EdgeS005G019082F04LogY ^ 2)) = N3.frac (19146644752696639482756248990327193717699377534517081814883957554939807814362812889433741901156818976068190672759639588508902489247065841) (3449984573961573636711164828519456846203902353797459597453578571638160190090712228015363368225839635535034120975498601698040711234818740664306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3449984573961573636711164828519456846203902353797459597453578571638160190090712228015363368225839635535034120975498601698040711234818740664306640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3449984573961573636711164828519456846203902353797459597453578571638160190090712228015363368225839635535034120975498601698040711234818740664306640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19146644752696639482756248990327193717699377534517081814883957554939807814362812889433741901156818976068190672759639588508902489247065841 : Int) * 3449984573961573636711164828519456846203902353797459597453578571638160190090712228015363368225839635535034120975498601698040711234818740664306640625 = (19146644752696639482756248990327193717699377534517081814883957554939807814362812889433741901156818976068190672759639588508902489247065841 : Int) * 3449984573961573636711164828519456846203902353797459597453578571638160190090712228015363368225839635535034120975498601698040711234818740664306640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F04LogP5 * (q11EdgeS005G019082F04LogY ^ 2)) = q11EdgeS005G019082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F04LogY ^ 2) 5 q11EdgeS005G019082F04LogP5 q11EdgeS005G019082F04LogP6 q11EdgeS005G019082F04LogP5_exact hBridge19
def q11EdgeS005G019082F04LogPositive : QI := ⟨((3555822326941 : Rat) / 1099511627776), ((1777911163473 : Rat) / 549755813888)⟩
theorem q11EdgeS005G019082F04LogPositive_exact : logPos q11EdgeS005G019082F04LogArgument q11EdgeS005G019082F04LogK = q11EdgeS005G019082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G019082F04LogArgument q11EdgeS005G019082F04LogK q11EdgeS005G019082F04LogDown q11EdgeS005G019082F04LogUp q11EdgeS005G019082F04LogY q11EdgeS005G019082F04LogH0 q11EdgeS005G019082F04LogP6 q11EdgeS005G019082F04LogPositive
    q11EdgeS005G019082F04LogDown_exact q11EdgeS005G019082F04LogUp_exact q11EdgeS005G019082F04LogY_exact q11EdgeS005G019082F04LogH0_exact q11EdgeS005G019082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F04LogDown = N3.frac (872085133629) (1099511627776) := by simp only [q11EdgeS005G019082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082F04LogUp = N3.frac (436042566815) (549755813888) := by simp only [q11EdgeS005G019082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082F04LogY = N3.frac (-227426494147) (1971596761405) := by simp only [q11EdgeS005G019082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G019082F04LogH0 = N3.frac (617805296539558406969591987644100266735916242640528176315463660723188162966558217519508000794772245196966098984836625023202012) (615055343050453540610775069320010291033970841619202763128052273755704660574933403852577426816228065387386511563059815361328125) := by simp only [q11EdgeS005G019082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082F04LogP6 = N3.frac (19146644752696639482756248990327193717699377534517081814883957554939807814362812889433741901156818976068190672759639588508902489247065841) (3449984573961573636711164828519456846203902353797459597453578571638160190090712228015363368225839635535034120975498601698040711234818740664306640625) := by simp only [q11EdgeS005G019082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (872085133629 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G019082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971596761405 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-227426494147 : Int) * 1 < (0 : Int) * 1971596761405 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G019082F04LogY) = N3.frac (227426494147) (1971596761405) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227426494147) (1971596761405))
  have hInt18 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (615055343050453540610775069320010291033970841619202763128052273755704660574933403852577426816228065387386511563059815361328125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1212641122443115474184619772318246665363848420173622354041295210242293784933203484359294604772883653815639822934709316398691801129541015625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-227426494147 : Int) * (617805296539558406969591987644100266735916242640528176315463660723188162966558217519508000794772245196966098984836625023202012 : Int) * (1212641122443115474184619772318246665363848420173622354041295210242293784933203484359294604772883653815639822934709316398691801129541015625 : Int) = (-140505292657439479396634556184919065631896994151568313115797380261053346532093634613435139201071941370485859372932369342590486121316623764 : Int) * 1971596761405 * 615055343050453540610775069320010291033970841619202763128052273755704660574933403852577426816228065387386511563059815361328125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogH0) = N3.frac (-140505292657439479396634556184919065631896994151568313115797380261053346532093634613435139201071941370485859372932369342590486121316623764) (1212641122443115474184619772318246665363848420173622354041295210242293784933203484359294604772883653815639822934709316398691801129541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1212641122443115474184619772318246665363848420173622354041295210242293784933203484359294604772883653815639822934709316398691801129541015625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1212641122443115474184619772318246665363848420173622354041295210242293784933203484359294604772883653815639822934709316398691801129541015625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-140505292657439479396634556184919065631896994151568313115797380261053346532093634613435139201071941370485859372932369342590486121316623764 : Int) * (1212641122443115474184619772318246665363848420173622354041295210242293784933203484359294604772883653815639822934709316398691801129541015625 : Int) = (-281010585314878958793269112369838131263793988303136626231594760522106693064187269226870278402143882740971718745864738685180972242633247528 : Int) * 1 * 1212641122443115474184619772318246665363848420173622354041295210242293784933203484359294604772883653815639822934709316398691801129541015625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogH0)) = N3.frac (-281010585314878958793269112369838131263793988303136626231594760522106693064187269226870278402143882740971718745864738685180972242633247528) (1212641122443115474184619772318246665363848420173622354041295210242293784933203484359294604772883653815639822934709316398691801129541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3449984573961573636711164828519456846203902353797459597453578571638160190090712228015363368225839635535034120975498601698040711234818740664306640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6801978412919847273057160591314103299005269049019927845655810496669502416295447401924922327378337906057758827331464022462963100004411427565947550936085205078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (227426494147 : Int) * (19146644752696639482756248990327193717699377534517081814883957554939807814362812889433741901156818976068190672759639588508902489247065841 : Int) * (6801978412919847273057160591314103299005269049019927845655810496669502416295447401924922327378337906057758827331464022462963100004411427565947550936085205078125 : Int) = (4354454290783850541791633168426322181653292655159392397844226510352714632830489128133259060627749943389910899111250165213849400428141549925110132627 : Int) * 1971596761405 * 3449984573961573636711164828519456846203902353797459597453578571638160190090712228015363368225839635535034120975498601698040711234818740664306640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G019082F04LogY) * q11EdgeS005G019082F04LogP6) = N3.frac (4354454290783850541791633168426322181653292655159392397844226510352714632830489128133259060627749943389910899111250165213849400428141549925110132627) (6801978412919847273057160591314103299005269049019927845655810496669502416295447401924922327378337906057758827331464022462963100004411427565947550936085205078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1971596761405 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-227426494147 : Int) * (-227426494147 : Int) * (3887193789582684497574025 : Int) = (51722810239995425257609 : Int) * 1971596761405 * 1971596761405 := by decide +kernel
  have hBridge37 : (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) = N3.frac (51722810239995425257609) (3887193789582684497574025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G019082F04LogY ^ 2) = (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogY) := pow_two q11EdgeS005G019082F04LogY
  have hBridge39 : (q11EdgeS005G019082F04LogY ^ 2) = N3.frac (51722810239995425257609) (3887193789582684497574025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3887193789582684497574025 - (51722810239995425257609 : Int) * 1) * (3887193789582684497574025 : Int) = (3835470979342689072316416 : Int) * 1 * 3887193789582684497574025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G019082F04LogY ^ 2)) = N3.frac (3835470979342689072316416) (3887193789582684497574025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6801978412919847273057160591314103299005269049019927845655810496669502416295447401924922327378337906057758827331464022462963100004411427565947550936085205078125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3887193789582684497574025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6711471621194969467364648618921141081522015843621080482765921113360094035433876530037384675055335983758479060514637545543406261526298763954650034995200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3835470979342689072316416 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (4354454290783850541791633168426322181653292655159392397844226510352714632830489128133259060627749943389910899111250165213849400428141549925110132627 : Int) * 3887193789582684497574025 * (6711471621194969467364648618921141081522015843621080482765921113360094035433876530037384675055335983758479060514637545543406261526298763954650034995200000000000 : Int) = (4354454290783850541791633168426322181653292655159392397844226510352714632830489128133259060627749943389910899111250165213849400428141549925110132627 : Int) * 6801978412919847273057160591314103299005269049019927845655810496669502416295447401924922327378337906057758827331464022462963100004411427565947550936085205078125 * (3835470979342689072316416 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G019082F04LogY) * q11EdgeS005G019082F04LogP6) / ((1 : Rat) - (q11EdgeS005G019082F04LogY ^ 2))) = N3.frac (4354454290783850541791633168426322181653292655159392397844226510352714632830489128133259060627749943389910899111250165213849400428141549925110132627) (6711471621194969467364648618921141081522015843621080482765921113360094035433876530037384675055335983758479060514637545543406261526298763954650034995200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (6711471621194969467364648618921141081522015843621080482765921113360094035433876530037384675055335983758479060514637545543406261526298763954650034995200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3355735810597484733682324309460570540761007921810540241382960556680047017716938265018692337527667991879239530257318772771703130763149381977325017497600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (4354454290783850541791633168426322181653292655159392397844226510352714632830489128133259060627749943389910899111250165213849400428141549925110132627 : Int) * (3355735810597484733682324309460570540761007921810540241382960556680047017716938265018692337527667991879239530257318772771703130763149381977325017497600000000000 : Int) = (4354454290783850541791633168426322181653292655159392397844226510352714632830489128133259060627749943389910899111250165213849400428141549925110132627 : Int) * 1 * 6711471621194969467364648618921141081522015843621080482765921113360094035433876530037384675055335983758479060514637545543406261526298763954650034995200000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G019082F04LogY) * q11EdgeS005G019082F04LogP6) / ((1 : Rat) - (q11EdgeS005G019082F04LogY ^ 2)))) = N3.frac (4354454290783850541791633168426322181653292655159392397844226510352714632830489128133259060627749943389910899111250165213849400428141549925110132627) (3355735810597484733682324309460570540761007921810540241382960556680047017716938265018692337527667991879239530257318772771703130763149381977325017497600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G019082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G019082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G019082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G019082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((436042566815 : Int) * 1099511627776 - (872085133629 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G019082F04LogUp - q11EdgeS005G019082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (872085133629 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (872085133629 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (872085133629 : Int) = (1 : Int) * 1099511627776 * (872085133629 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082F04LogUp - q11EdgeS005G019082F04LogDown) / q11EdgeS005G019082F04LogDown) = N3.frac (1) (872085133629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1212641122443115474184619772318246665363848420173622354041295210242293784933203484359294604772883653815639822934709316398691801129541015625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3355735810597484733682324309460570540761007921810540241382960556680047017716938265018692337527667991879239530257318772771703130763149381977325017497600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (17226110494400421632902598121897595442573173998627439905765864190957574690946949760429287332642029024980096255320903033561409404584166827483601756487680000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-281010585314878958793269112369838131263793988303136626231594760522106693064187269226870278402143882740971718745864738685180972242633247528 : Int) * 3355735810597484733682324309460570540761007921810540241382960556680047017716938265018692337527667991879239530257318772771703130763149381977325017497600000000000 - (4354454290783850541791633168426322181653292655159392397844226510352714632830489128133259060627749943389910899111250165213849400428141549925110132627 : Int) * 1212641122443115474184619772318246665363848420173622354041295210242293784933203484359294604772883653815639822934709316398691801129541015625) * (17226110494400421632902598121897595442573173998627439905765864190957574690946949760429287332642029024980096255320903033561409404584166827483601756487680000000000 : Int) = (-3991881277293912421440725560839672753893066324324947775540919031369809449710292532216821706884571343863362144181207672108263435647590619958729122389029104850521 : Int) * 1212641122443115474184619772318246665363848420173622354041295210242293784933203484359294604772883653815639822934709316398691801129541015625 * 3355735810597484733682324309460570540761007921810540241382960556680047017716938265018692337527667991879239530257318772771703130763149381977325017497600000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082F04LogY) * q11EdgeS005G019082F04LogP6) / ((1 : Rat) - (q11EdgeS005G019082F04LogY ^ 2))))) = N3.frac (-3991881277293912421440725560839672753893066324324947775540919031369809449710292532216821706884571343863362144181207672108263435647590619958729122389029104850521) (17226110494400421632902598121897595442573173998627439905765864190957574690946949760429287332642029024980096255320903033561409404584166827483601756487680000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G019082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17226110494400421632902598121897595442573173998627439905765864190957574690946949760429287332642029024980096255320903033561409404584166827483601756487680000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (168223735296879117508814434784156205493878652330346092829744767489820065341278806254192259107832314697071252493368193687123138716642254174644548403200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-3991881277293912421440725560839672753893066324324947775540919031369809449710292532216821706884571343863362144181207672108263435647590619958729122389029104850521 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 17226110494400421632902598121897595442573173998627439905765864190957574690946949760429287332642029024980096255320903033561409404584166827483601756487680000000000) * (168223735296879117508814434784156205493878652330346092829744767489820065341278806254192259107832314697071252493368193687123138716642254174644548403200000000000000000000 : Int) = (544035823522898209580457076554178987900927070274065881617095296352143684252408729660256332763162178593528827790975450112157699230413745588308313560016060586054417224047 : Int) * 17226110494400421632902598121897595442573173998627439905765864190957574690946949760429287332642029024980096255320903033561409404584166827483601756487680000000000 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082F04LogY) * q11EdgeS005G019082F04LogP6) / ((1 : Rat) - (q11EdgeS005G019082F04LogY ^ 2))))) + ((q11EdgeS005G019082F04LogK : Rat) * L2.lo)) = N3.frac (544035823522898209580457076554178987900927070274065881617095296352143684252408729660256332763162178593528827790975450112157699230413745588308313560016060586054417224047) (168223735296879117508814434784156205493878652330346092829744767489820065341278806254192259107832314697071252493368193687123138716642254174644548403200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1212641122443115474184619772318246665363848420173622354041295210242293784933203484359294604772883653815639822934709316398691801129541015625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3355735810597484733682324309460570540761007921810540241382960556680047017716938265018692337527667991879239530257318772771703130763149381977325017497600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (258391657416006324493538971828463931638597609979411598586487962864363620364204246406439309989630435374701443829813545503421141068762502412254026347315200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-281010585314878958793269112369838131263793988303136626231594760522106693064187269226870278402143882740971718745864738685180972242633247528 : Int) * 3355735810597484733682324309460570540761007921810540241382960556680047017716938265018692337527667991879239530257318772771703130763149381977325017497600000000000 + (4354454290783850541791633168426322181653292655159392397844226510352714632830489128133259060627749943389910899111250165213849400428141549925110132627 : Int) * 1212641122443115474184619772318246665363848420173622354041295210242293784933203484359294604772883653815639822934709316398691801129541015625) * (258391657416006324493538971828463931638597609979411598586487962864363620364204246406439309989630435374701443829813545503421141068762502412254026347315200000000000 : Int) = (-59878219158738100360830170429159179800458341248899609564219239041279130863060069929796430277536048262613758671436068803160819009270926491715003037146969612333257 : Int) * 1212641122443115474184619772318246665363848420173622354041295210242293784933203484359294604772883653815639822934709316398691801129541015625 * 3355735810597484733682324309460570540761007921810540241382960556680047017716938265018692337527667991879239530257318772771703130763149381977325017497600000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082F04LogY) * q11EdgeS005G019082F04LogP6) / ((1 : Rat) - (q11EdgeS005G019082F04LogY ^ 2))))) = N3.frac (-59878219158738100360830170429159179800458341248899609564219239041279130863060069929796430277536048262613758671436068803160819009270926491715003037146969612333257) (258391657416006324493538971828463931638597609979411598586487962864363620364204246406439309989630435374701443829813545503421141068762502412254026347315200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (258391657416006324493538971828463931638597609979411598586487962864363620364204246406439309989630435374701443829813545503421141068762502412254026347315200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (872085133629 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (258391657416006324493538971828463931638597609979411598586487962864363620364204246406439309989630435374701443829813545503421141068762502412254026347315200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-59878219158738100360830170429159179800458341248899609564219239041279130863060069929796430277536048262613758671436068803160819009270926491715003037146969612333257 : Int) * 872085133629 + (1 : Int) * 258391657416006324493538971828463931638597609979411598586487962864363620364204246406439309989630435374701443829813545503421141068762502412254026347315200000000000) * (258391657416006324493538971828463931638597609979411598586487962864363620364204246406439309989630435374701443829813545503421141068762502412254026347315200000000000 : Int) = (-59878219158441808579842271402273520824412725716423945356270611149939076314496324021611560360532020936540654696993336222022625529750278084502361499918169612333257 : Int) * 258391657416006324493538971828463931638597609979411598586487962864363620364204246406439309989630435374701443829813545503421141068762502412254026347315200000000000 * 872085133629 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082F04LogY) * q11EdgeS005G019082F04LogP6) / ((1 : Rat) - (q11EdgeS005G019082F04LogY ^ 2))))) + ((q11EdgeS005G019082F04LogUp - q11EdgeS005G019082F04LogDown) / q11EdgeS005G019082F04LogDown)) = N3.frac (-59878219158441808579842271402273520824412725716423945356270611149939076314496324021611560360532020936540654696993336222022625529750278084502361499918169612333257) (258391657416006324493538971828463931638597609979411598586487962864363620364204246406439309989630435374701443829813545503421141068762502412254026347315200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G019082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (258391657416006324493538971828463931638597609979411598586487962864363620364204246406439309989630435374701443829813545503421141068762502412254026347315200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (504671205890637352526443304352468616481635956991038278489234302469460196023836418762576777323496944091213757480104581061369416149926762523933645209600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-59878219158441808579842271402273520824412725716423945356270611149939076314496324021611560360532020936540654696993336222022625529750278084502361499918169612333257 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 258391657416006324493538971828463931638597609979411598586487962864363620364204246406439309989630435374701443829813545503421141068762502412254026347315200000000000) * (504671205890637352526443304352468616481635956991038278489234302469460196023836418762576777323496944091213757480104581061369416149926762523933645209600000000000000000000 : Int) = (1632107470570583061833286406024649467816943249899526924021278393686323871944902954168195918884325540572465338872287543767088006332086254230541505213761227602862134741939 : Int) * 258391657416006324493538971828463931638597609979411598586487962864363620364204246406439309989630435374701443829813545503421141068762502412254026347315200000000000 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082F04LogY) * q11EdgeS005G019082F04LogP6) / ((1 : Rat) - (q11EdgeS005G019082F04LogY ^ 2))))) + ((q11EdgeS005G019082F04LogUp - q11EdgeS005G019082F04LogDown) / q11EdgeS005G019082F04LogDown)) + ((q11EdgeS005G019082F04LogK : Rat) * L2.hi)) = N3.frac (1632107470570583061833286406024649467816943249899526924021278393686323871944902954168195918884325540572465338872287543767088006332086254230541505213761227602862134741939) (504671205890637352526443304352468616481635956991038278489234302469460196023836418762576777323496944091213757480104581061369416149926762523933645209600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (168223735296879117508814434784156205493878652330346092829744767489820065341278806254192259107832314697071252493368193687123138716642254174644548403200000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3555822326941 : Int) * 168223735296879117508814434784156205493878652330346092829744767489820065341278806254192259107832314697071252493368193687123138716642254174644548403200000000000000000000 ≤ (544035823522898209580457076554178987900927070274065881617095296352143684252408729660256332763162178593528827790975450112157699230413745588308313560016060586054417224047 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (544035823522898209580457076554178987900927070274065881617095296352143684252408729660256332763162178593528827790975450112157699230413745588308313560016060586054417224047 : Int) * 1099511627776 < ((3555822326941 : Int)+1) * 168223735296879117508814434784156205493878652330346092829744767489820065341278806254192259107832314697071252493368193687123138716642254174644548403200000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082F04LogY) * q11EdgeS005G019082F04LogP6) / ((1 : Rat) - (q11EdgeS005G019082F04LogY ^ 2))))) + ((q11EdgeS005G019082F04LogK : Rat) * L2.lo))) = N3.frac (3555822326941) 1099511627776 := root129_rdn_cert (3555822326941 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (504671205890637352526443304352468616481635956991038278489234302469460196023836418762576777323496944091213757480104581061369416149926762523933645209600000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3555822326946 : Int)-1) * 504671205890637352526443304352468616481635956991038278489234302469460196023836418762576777323496944091213757480104581061369416149926762523933645209600000000000000000000 < (1632107470570583061833286406024649467816943249899526924021278393686323871944902954168195918884325540572465338872287543767088006332086254230541505213761227602862134741939 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1632107470570583061833286406024649467816943249899526924021278393686323871944902954168195918884325540572465338872287543767088006332086254230541505213761227602862134741939 : Int) * 1099511627776 ≤ (3555822326946 : Int) * 504671205890637352526443304352468616481635956991038278489234302469460196023836418762576777323496944091213757480104581061369416149926762523933645209600000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082F04LogY) * q11EdgeS005G019082F04LogP6) / ((1 : Rat) - (q11EdgeS005G019082F04LogY ^ 2))))) + ((q11EdgeS005G019082F04LogUp - q11EdgeS005G019082F04LogDown) / q11EdgeS005G019082F04LogDown)) + ((q11EdgeS005G019082F04LogK : Rat) * L2.hi))) = N3.frac (3555822326946) 1099511627776 := root129_rup_cert (3555822326946 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G019082F04LogPositive.lo = N3.frac (3555822326941) (1099511627776) := by simp only [q11EdgeS005G019082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G019082F04LogPositive.hi = N3.frac (1777911163473) (549755813888) := by simp only [q11EdgeS005G019082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3555822326941 : Int) * 1099511627776 = (3555822326941 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082F04LogY) * q11EdgeS005G019082F04LogP6) / ((1 : Rat) - (q11EdgeS005G019082F04LogY ^ 2))))) + ((q11EdgeS005G019082F04LogK : Rat) * L2.lo))) = q11EdgeS005G019082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3555822326946 : Int) * 549755813888 = (1777911163473 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G019082F04LogY * q11EdgeS005G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082F04LogY) * q11EdgeS005G019082F04LogP6) / ((1 : Rat) - (q11EdgeS005G019082F04LogY ^ 2))))) + ((q11EdgeS005G019082F04LogUp - q11EdgeS005G019082F04LogDown) / q11EdgeS005G019082F04LogDown)) + ((q11EdgeS005G019082F04LogK : Rat) * L2.hi))) = q11EdgeS005G019082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G019082F04LogValue : QI := ⟨((3555822326941 : Rat) / 1099511627776), ((1777911163473 : Rat) / 549755813888)⟩
theorem q11EdgeS005G019082F04LogValue_exact : logI q11EdgeS005G019082F04LogArgument = q11EdgeS005G019082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G019082F04LogArgument q11EdgeS005G019082F04LogK q11EdgeS005G019082F04LogPositive q11EdgeS005G019082F04LogValue q11EdgeS005G019082F04LogK_exact q11EdgeS005G019082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F04LogArgument = N3.frac (2865752865777933536320569807044018364833641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 112909296235436908513360843341366025000000 < (2865752865777933536320569807044018364833641 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G019082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082F04LogPositive.lo = N3.frac (3555822326941) (1099511627776) := by simp only [q11EdgeS005G019082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G019082F04LogPositive.hi = N3.frac (1777911163473) (549755813888) := by simp only [q11EdgeS005G019082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G019082F04LogValue.lo = N3.frac (3555822326941) (1099511627776) := by simp only [q11EdgeS005G019082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G019082F04LogValue.hi = N3.frac (1777911163473) (549755813888) := by simp only [q11EdgeS005G019082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3555822326941 : Int) * 1099511627776 = (3555822326941 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082F04LogPositive.lo = q11EdgeS005G019082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1777911163473 : Int) * 549755813888 = (1777911163473 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G019082F04LogPositive.hi = q11EdgeS005G019082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G019082F04AtanMagnitude : Rat := ((1661353237890041211629 : Rat) / 325051203243750000000)
def q11EdgeS005G019082F04AtanReduced : Rat := ((325051203243750000000 : Rat) / 1661353237890041211629)
def q11EdgeS005G019082F04AtanRatio : Rat := ((-361148424915041211629 : Rat) / 6970464154803914846516)
def q11EdgeS005G019082F04AtanDown : Rat := ((-28483533071 : Rat) / 549755813888)
def q11EdgeS005G019082F04AtanUp : Rat := ((-56967066141 : Rat) / 1099511627776)
def q11EdgeS005G019082F04AtanIndex : Nat := 1
theorem q11EdgeS005G019082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G019082F04AtanArgument = q11EdgeS005G019082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G019082F04AtanArgument = N3.frac (1661353237890041211629) (325051203243750000000) := by simp only [q11EdgeS005G019082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 325051203243750000000 ≤ (1661353237890041211629 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G019082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082F04AtanMagnitude = N3.frac (1661353237890041211629) (325051203243750000000) := by simp only [q11EdgeS005G019082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1661353237890041211629 : Int) * 325051203243750000000 = (1661353237890041211629 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082F04AtanArgument = q11EdgeS005G019082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G019082F04AtanMagnitude = q11EdgeS005G019082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G019082F04AtanMagnitude = N3.frac (1661353237890041211629) (325051203243750000000) := by simp only [q11EdgeS005G019082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 325051203243750000000 < (1661353237890041211629 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G019082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1661353237890041211629 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1661353237890041211629 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 325051203243750000000 * (1661353237890041211629 : Int) = (325051203243750000000 : Int) * 1 * (1661353237890041211629 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G019082F04AtanMagnitude) = N3.frac (325051203243750000000) (1661353237890041211629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G019082F04AtanReduced = N3.frac (325051203243750000000) (1661353237890041211629) := by simp only [q11EdgeS005G019082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1661353237890041211629 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1661353237890041211629 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (325051203243750000000 : Int) * 1661353237890041211629 = (325051203243750000000 : Int) * 1661353237890041211629 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G019082F04AtanMagnitude) = q11EdgeS005G019082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G019082F04AtanIndex_exact : atIdx q11EdgeS005G019082F04AtanReduced = q11EdgeS005G019082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G019082F04AtanReduced = N3.frac (325051203243750000000) (1661353237890041211629) := by simp only [q11EdgeS005G019082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1661353237890041211629 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1661353237890041211629 ≤ (325051203243750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1661353237890041211629 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (325051203243750000000 : Int) * 8 < (3 : Int) * 1661353237890041211629 := by decide +kernel
  have hBridge25 : q11EdgeS005G019082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G019082F04AtanIndex]
theorem q11EdgeS005G019082F04AtanRatio_exact : (q11EdgeS005G019082F04AtanReduced - (q11EdgeS005G019082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G019082F04AtanReduced * ((q11EdgeS005G019082F04AtanIndex : Rat) / 4)) = q11EdgeS005G019082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G019082F04AtanReduced = N3.frac (325051203243750000000) (1661353237890041211629) := by simp only [q11EdgeS005G019082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G019082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G019082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G019082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G019082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1661353237890041211629 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6645412951560164846516 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((325051203243750000000 : Int) * 4 - (1 : Int) * 1661353237890041211629) * (6645412951560164846516 : Int) = (-361148424915041211629 : Int) * 1661353237890041211629 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G019082F04AtanReduced - ((q11EdgeS005G019082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-361148424915041211629) (6645412951560164846516) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1661353237890041211629 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1661353237890041211629 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (325051203243750000000 : Int) * (1 : Int) * (1661353237890041211629 : Int) = (81262800810937500000 : Int) * 1661353237890041211629 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082F04AtanReduced * ((q11EdgeS005G019082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (81262800810937500000) (1661353237890041211629) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1661353237890041211629 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1661353237890041211629 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1661353237890041211629 + (81262800810937500000 : Int) * 1) * (1661353237890041211629 : Int) = (1742616038700978711629 : Int) * 1 * 1661353237890041211629 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G019082F04AtanReduced * ((q11EdgeS005G019082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1742616038700978711629) (1661353237890041211629) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6645412951560164846516 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1661353237890041211629 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6970464154803914846516 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1742616038700978711629 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-361148424915041211629 : Int) * 1661353237890041211629 * (6970464154803914846516 : Int) = (-361148424915041211629 : Int) * 6645412951560164846516 * (1742616038700978711629 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G019082F04AtanReduced - ((q11EdgeS005G019082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082F04AtanReduced * ((q11EdgeS005G019082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-361148424915041211629) (6970464154803914846516) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G019082F04AtanRatio = N3.frac (-361148424915041211629) (6970464154803914846516) := by simp only [q11EdgeS005G019082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (6970464154803914846516 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6970464154803914846516 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-361148424915041211629 : Int) * 6970464154803914846516 = (-361148424915041211629 : Int) * 6970464154803914846516 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G019082F04AtanReduced - ((q11EdgeS005G019082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082F04AtanReduced * ((q11EdgeS005G019082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G019082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G019082F04AtanDown_exact : rdn q11EdgeS005G019082F04AtanRatio = q11EdgeS005G019082F04AtanDown := by
  have hBridge1 : q11EdgeS005G019082F04AtanRatio = N3.frac (-361148424915041211629) (6970464154803914846516) := by simp only [q11EdgeS005G019082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6970464154803914846516 : Nat) := by decide +kernel
  have hInt3 : (-56967066142 : Int) * 6970464154803914846516 ≤ (-361148424915041211629 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-361148424915041211629 : Int) * 1099511627776 < ((-56967066142 : Int)+1) * 6970464154803914846516 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G019082F04AtanRatio) = N3.frac (-56967066142) 1099511627776 := root129_rdn_cert (-56967066142 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082F04AtanDown = N3.frac (-28483533071) (549755813888) := by simp only [q11EdgeS005G019082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-56967066142 : Int) * 549755813888 = (-28483533071 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G019082F04AtanRatio) = q11EdgeS005G019082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G019082F04AtanUp_exact : rup q11EdgeS005G019082F04AtanRatio = q11EdgeS005G019082F04AtanUp := by
  have hBridge1 : q11EdgeS005G019082F04AtanRatio = N3.frac (-361148424915041211629) (6970464154803914846516) := by simp only [q11EdgeS005G019082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6970464154803914846516 : Nat) := by decide +kernel
  have hInt3 : ((-56967066141 : Int)-1) * 6970464154803914846516 < (-361148424915041211629 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-361148424915041211629 : Int) * 1099511627776 ≤ (-56967066141 : Int) * 6970464154803914846516 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G019082F04AtanRatio) = N3.frac (-56967066141) 1099511627776 := root129_rup_cert (-56967066141 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082F04AtanUp = N3.frac (-56967066141) (1099511627776) := by simp only [q11EdgeS005G019082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-56967066141 : Int) * 1099511627776 = (-56967066141 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G019082F04AtanRatio) = q11EdgeS005G019082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G019082F04AtanH0 : Rat := ((1247140410663012576724277751689531083635613898924580768814114578757124950831538575713990284954948584209330067722407953651 : Rat) / (495 * 2 ^ 390))
def q11EdgeS005G019082F04AtanH1 : Rat := ((1374497248046867041257689184097618107862198829252315269753376921788989908546120261874290444119469 : Rat) / (495 * 2 ^ 312))
def q11EdgeS005G019082F04AtanH2 : Rat := ((2727861953049578696204134979421412124058713944903425801127295795049950131 : Rat) / (495 * 2 ^ 234))
def q11EdgeS005G019082F04AtanH3 : Rat := ((9024202148788836133378453377777961413708441964159 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G019082F04AtanH4 : Rat := ((3317244199034369474222615 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G019082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082F04AtanP1 : Rat := ((811311656206750691041 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G019082F04AtanP2 : Rat := ((658226603496940827097981996037931037663681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G019082F04AtanP3 : Rat := ((534026915842447258501436270595713145278138169250604244897781921 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G019082F04AtanP4 : Rat := ((433262261551118954272380260451240049433260420209978701571090045792795586574866469761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G019082F04AtanP5 : Rat := ((351510722990920719421393432511014769947441815705515280384498005650983599568843105784279419121386880111201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G019082F04AtanP6 : Rat := ((285184746844196246725176452667253593097309351994479645109306444867876697047266168430242856067898888897272753984157825674450241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G019082F04AtanH6_exact : hsum (-q11EdgeS005G019082F04AtanDown ^ 2) 6 0 = q11EdgeS005G019082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G019082F04AtanDown = N3.frac (-28483533071) (549755813888) := by simp only [q11EdgeS005G019082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28483533071 : Int) * (-28483533071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (811311656206750691041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F04AtanDown ^ 2) = (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) := pow_two q11EdgeS005G019082F04AtanDown
  have hBridge8 : (q11EdgeS005G019082F04AtanDown ^ 2) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F04AtanDown ^ 2)) = N3.frac (-811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G019082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G019082F04AtanH5_exact : hsum (-q11EdgeS005G019082F04AtanDown ^ 2) 5 1 = q11EdgeS005G019082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G019082F04AtanDown = N3.frac (-28483533071) (549755813888) := by simp only [q11EdgeS005G019082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28483533071 : Int) * (-28483533071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (811311656206750691041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F04AtanDown ^ 2) = (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) := pow_two q11EdgeS005G019082F04AtanDown
  have hBridge8 : (q11EdgeS005G019082F04AtanDown ^ 2) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F04AtanDown ^ 2)) = N3.frac (-811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-811311656206750691041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F04AtanDown ^ 2)) * q11EdgeS005G019082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082F04AtanDown ^ 2)) * q11EdgeS005G019082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082F04AtanDown ^ 2)) * q11EdgeS005G019082F04AtanH6)) = q11EdgeS005G019082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F04AtanDown ^ 2) 5 0 q11EdgeS005G019082F04AtanH6 q11EdgeS005G019082F04AtanH5 q11EdgeS005G019082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_36b95177b59aaf04 : q11EdgeS005G019082F04AtanH4 = N3.frac (3317244199034369474222615) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G019082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F04AtanH4_exact : hsum (-q11EdgeS005G019082F04AtanDown ^ 2) 4 2 = q11EdgeS005G019082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G019082F04AtanDown = N3.frac (-28483533071) (549755813888) := by simp only [q11EdgeS005G019082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28483533071 : Int) * (-28483533071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (811311656206750691041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F04AtanDown ^ 2) = (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) := pow_two q11EdgeS005G019082F04AtanDown
  have hBridge8 : (q11EdgeS005G019082F04AtanDown ^ 2) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F04AtanDown ^ 2)) = N3.frac (-811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F04AtanH4 = N3.frac (3317244199034369474222615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_36b95177b59aaf04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-811311656206750691041 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-811311656206750691041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F04AtanDown ^ 2)) * q11EdgeS005G019082F04AtanH5) = N3.frac (-811311656206750691041) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-811311656206750691041 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317244199034369474222615 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082F04AtanDown ^ 2)) * q11EdgeS005G019082F04AtanH5)) = N3.frac (3317244199034369474222615) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317244199034369474222615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317244199034369474222615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082F04AtanDown ^ 2)) * q11EdgeS005G019082F04AtanH5)) = q11EdgeS005G019082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F04AtanDown ^ 2) 4 1 q11EdgeS005G019082F04AtanH5 q11EdgeS005G019082F04AtanH4 q11EdgeS005G019082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8fa28718506d79f1 : q11EdgeS005G019082F04AtanH3 = N3.frac (9024202148788836133378453377777961413708441964159) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G019082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F04AtanH3_exact : hsum (-q11EdgeS005G019082F04AtanDown ^ 2) 3 3 = q11EdgeS005G019082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G019082F04AtanDown = N3.frac (-28483533071) (549755813888) := by simp only [q11EdgeS005G019082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28483533071 : Int) * (-28483533071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (811311656206750691041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F04AtanDown ^ 2) = (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) := pow_two q11EdgeS005G019082F04AtanDown
  have hBridge8 : (q11EdgeS005G019082F04AtanDown ^ 2) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F04AtanDown ^ 2)) = N3.frac (-811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F04AtanH3 = N3.frac (9024202148788836133378453377777961413708441964159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8fa28718506d79f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F04AtanH4 = N3.frac (3317244199034369474222615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_36b95177b59aaf04
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-811311656206750691041 : Int) * (3317244199034369474222615 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2691318885160810429549503522005681487520092215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F04AtanDown ^ 2)) * q11EdgeS005G019082F04AtanH4) = N3.frac (-2691318885160810429549503522005681487520092215) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2691318885160810429549503522005681487520092215 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9024202148788836133378453377777961413708441964159 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082F04AtanDown ^ 2)) * q11EdgeS005G019082F04AtanH4)) = N3.frac (9024202148788836133378453377777961413708441964159) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9024202148788836133378453377777961413708441964159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9024202148788836133378453377777961413708441964159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082F04AtanDown ^ 2)) * q11EdgeS005G019082F04AtanH4)) = q11EdgeS005G019082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F04AtanDown ^ 2) 3 2 q11EdgeS005G019082F04AtanH4 q11EdgeS005G019082F04AtanH3 q11EdgeS005G019082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_56101cfd5e3b600d : q11EdgeS005G019082F04AtanH2 = N3.frac (2727861953049578696204134979421412124058713944903425801127295795049950131) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G019082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F04AtanH2_exact : hsum (-q11EdgeS005G019082F04AtanDown ^ 2) 2 4 = q11EdgeS005G019082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G019082F04AtanDown = N3.frac (-28483533071) (549755813888) := by simp only [q11EdgeS005G019082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28483533071 : Int) * (-28483533071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (811311656206750691041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F04AtanDown ^ 2) = (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) := pow_two q11EdgeS005G019082F04AtanDown
  have hBridge8 : (q11EdgeS005G019082F04AtanDown ^ 2) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F04AtanDown ^ 2)) = N3.frac (-811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F04AtanH2 = N3.frac (2727861953049578696204134979421412124058713944903425801127295795049950131) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_56101cfd5e3b600d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F04AtanH3 = N3.frac (9024202148788836133378453377777961413708441964159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8fa28718506d79f1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-811311656206750691041 : Int) * (9024202148788836133378453377777961413708441964159 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-1045920055896912724005668408057991022385041615209454943412759514914217 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F04AtanDown ^ 2)) * q11EdgeS005G019082F04AtanH3) = N3.frac (-1045920055896912724005668408057991022385041615209454943412759514914217) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-1045920055896912724005668408057991022385041615209454943412759514914217 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2727861953049578696204134979421412124058713944903425801127295795049950131 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082F04AtanDown ^ 2)) * q11EdgeS005G019082F04AtanH3)) = N3.frac (2727861953049578696204134979421412124058713944903425801127295795049950131) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2727861953049578696204134979421412124058713944903425801127295795049950131 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2727861953049578696204134979421412124058713944903425801127295795049950131 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082F04AtanDown ^ 2)) * q11EdgeS005G019082F04AtanH3)) = q11EdgeS005G019082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F04AtanDown ^ 2) 2 3 q11EdgeS005G019082F04AtanH3 q11EdgeS005G019082F04AtanH2 q11EdgeS005G019082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_43cdb574efcb0d74 : q11EdgeS005G019082F04AtanH1 = N3.frac (1374497248046867041257689184097618107862198829252315269753376921788989908546120261874290444119469) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G019082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F04AtanH1_exact : hsum (-q11EdgeS005G019082F04AtanDown ^ 2) 1 5 = q11EdgeS005G019082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G019082F04AtanDown = N3.frac (-28483533071) (549755813888) := by simp only [q11EdgeS005G019082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28483533071 : Int) * (-28483533071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (811311656206750691041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F04AtanDown ^ 2) = (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) := pow_two q11EdgeS005G019082F04AtanDown
  have hBridge8 : (q11EdgeS005G019082F04AtanDown ^ 2) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F04AtanDown ^ 2)) = N3.frac (-811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F04AtanH1 = N3.frac (1374497248046867041257689184097618107862198829252315269753376921788989908546120261874290444119469) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_43cdb574efcb0d74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F04AtanH2 = N3.frac (2727861953049578696204134979421412124058713944903425801127295795049950131) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_56101cfd5e3b600d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-811311656206750691041 : Int) * (2727861953049578696204134979421412124058713944903425801127295795049950131 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-2213146199032035285977149956976028502825569922871085876552239502675149085933217632696838476371 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F04AtanDown ^ 2)) * q11EdgeS005G019082F04AtanH2) = N3.frac (-2213146199032035285977149956976028502825569922871085876552239502675149085933217632696838476371) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-2213146199032035285977149956976028502825569922871085876552239502675149085933217632696838476371 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1374497248046867041257689184097618107862198829252315269753376921788989908546120261874290444119469 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082F04AtanDown ^ 2)) * q11EdgeS005G019082F04AtanH2)) = N3.frac (1374497248046867041257689184097618107862198829252315269753376921788989908546120261874290444119469) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1374497248046867041257689184097618107862198829252315269753376921788989908546120261874290444119469 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1374497248046867041257689184097618107862198829252315269753376921788989908546120261874290444119469 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082F04AtanDown ^ 2)) * q11EdgeS005G019082F04AtanH2)) = q11EdgeS005G019082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F04AtanDown ^ 2) 1 4 q11EdgeS005G019082F04AtanH2 q11EdgeS005G019082F04AtanH1 q11EdgeS005G019082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_886fc547607b7e56 : q11EdgeS005G019082F04AtanH0 = N3.frac (1247140410663012576724277751689531083635613898924580768814114578757124950831538575713990284954948584209330067722407953651) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G019082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F04AtanH0_exact : hsum (-q11EdgeS005G019082F04AtanDown ^ 2) 0 6 = q11EdgeS005G019082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G019082F04AtanDown = N3.frac (-28483533071) (549755813888) := by simp only [q11EdgeS005G019082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28483533071 : Int) * (-28483533071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (811311656206750691041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F04AtanDown ^ 2) = (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) := pow_two q11EdgeS005G019082F04AtanDown
  have hBridge8 : (q11EdgeS005G019082F04AtanDown ^ 2) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F04AtanDown ^ 2)) = N3.frac (-811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F04AtanH0 = N3.frac (1247140410663012576724277751689531083635613898924580768814114578757124950831538575713990284954948584209330067722407953651) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_886fc547607b7e56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F04AtanH1 = N3.frac (1374497248046867041257689184097618107862198829252315269753376921788989908546120261874290444119469) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_43cdb574efcb0d74
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-811311656206750691041 : Int) * (1374497248046867041257689184097618107862198829252315269753376921788989908546120261874290444119469 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-1115145638764524720722238683018601709312241163764581626487356289379514889493056455613669999805543291423907010511977229 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F04AtanDown ^ 2)) * q11EdgeS005G019082F04AtanH1) = N3.frac (-1115145638764524720722238683018601709312241163764581626487356289379514889493056455613669999805543291423907010511977229) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-1115145638764524720722238683018601709312241163764581626487356289379514889493056455613669999805543291423907010511977229 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1247140410663012576724277751689531083635613898924580768814114578757124950831538575713990284954948584209330067722407953651 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082F04AtanDown ^ 2)) * q11EdgeS005G019082F04AtanH1)) = N3.frac (1247140410663012576724277751689531083635613898924580768814114578757124950831538575713990284954948584209330067722407953651) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1247140410663012576724277751689531083635613898924580768814114578757124950831538575713990284954948584209330067722407953651 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1247140410663012576724277751689531083635613898924580768814114578757124950831538575713990284954948584209330067722407953651 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082F04AtanDown ^ 2)) * q11EdgeS005G019082F04AtanH1)) = q11EdgeS005G019082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F04AtanDown ^ 2) 0 5 q11EdgeS005G019082F04AtanH1 q11EdgeS005G019082F04AtanH0 q11EdgeS005G019082F04AtanH1_exact hBridge33
theorem q11EdgeS005G019082F04AtanP0_exact : (q11EdgeS005G019082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G019082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G019082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_820d28158cf0b94f : q11EdgeS005G019082F04AtanP1 = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G019082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F04AtanP1_exact : (q11EdgeS005G019082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G019082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G019082F04AtanP1 = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_820d28158cf0b94f
  have hBridge2 : q11EdgeS005G019082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F04AtanDown = N3.frac (-28483533071) (549755813888) := by simp only [q11EdgeS005G019082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28483533071 : Int) * (-28483533071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (811311656206750691041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F04AtanDown ^ 2) = (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) := pow_two q11EdgeS005G019082F04AtanDown
  have hBridge10 : (q11EdgeS005G019082F04AtanDown ^ 2) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (811311656206750691041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (811311656206750691041 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F04AtanP0 * (q11EdgeS005G019082F04AtanDown ^ 2)) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (811311656206750691041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (811311656206750691041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F04AtanP0 * (q11EdgeS005G019082F04AtanDown ^ 2)) = q11EdgeS005G019082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F04AtanDown ^ 2) 0 q11EdgeS005G019082F04AtanP0 q11EdgeS005G019082F04AtanP1 q11EdgeS005G019082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_58773a830ed1cfcf : q11EdgeS005G019082F04AtanP2 = N3.frac (658226603496940827097981996037931037663681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G019082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F04AtanP2_exact : (q11EdgeS005G019082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G019082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G019082F04AtanP2 = N3.frac (658226603496940827097981996037931037663681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_58773a830ed1cfcf
  have hBridge2 : q11EdgeS005G019082F04AtanP1 = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_820d28158cf0b94f
  have hBridge3 : q11EdgeS005G019082F04AtanDown = N3.frac (-28483533071) (549755813888) := by simp only [q11EdgeS005G019082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28483533071 : Int) * (-28483533071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (811311656206750691041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F04AtanDown ^ 2) = (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) := pow_two q11EdgeS005G019082F04AtanDown
  have hBridge10 : (q11EdgeS005G019082F04AtanDown ^ 2) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (811311656206750691041 : Int) * (811311656206750691041 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (658226603496940827097981996037931037663681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F04AtanP1 * (q11EdgeS005G019082F04AtanDown ^ 2)) = N3.frac (658226603496940827097981996037931037663681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (658226603496940827097981996037931037663681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (658226603496940827097981996037931037663681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F04AtanP1 * (q11EdgeS005G019082F04AtanDown ^ 2)) = q11EdgeS005G019082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F04AtanDown ^ 2) 1 q11EdgeS005G019082F04AtanP1 q11EdgeS005G019082F04AtanP2 q11EdgeS005G019082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0d530d034c922e88 : q11EdgeS005G019082F04AtanP3 = N3.frac (534026915842447258501436270595713145278138169250604244897781921) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G019082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F04AtanP3_exact : (q11EdgeS005G019082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G019082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G019082F04AtanP3 = N3.frac (534026915842447258501436270595713145278138169250604244897781921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0d530d034c922e88
  have hBridge2 : q11EdgeS005G019082F04AtanP2 = N3.frac (658226603496940827097981996037931037663681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_58773a830ed1cfcf
  have hBridge3 : q11EdgeS005G019082F04AtanDown = N3.frac (-28483533071) (549755813888) := by simp only [q11EdgeS005G019082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28483533071 : Int) * (-28483533071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (811311656206750691041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F04AtanDown ^ 2) = (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) := pow_two q11EdgeS005G019082F04AtanDown
  have hBridge10 : (q11EdgeS005G019082F04AtanDown ^ 2) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (658226603496940827097981996037931037663681 : Int) * (811311656206750691041 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (534026915842447258501436270595713145278138169250604244897781921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F04AtanP2 * (q11EdgeS005G019082F04AtanDown ^ 2)) = N3.frac (534026915842447258501436270595713145278138169250604244897781921) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (534026915842447258501436270595713145278138169250604244897781921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (534026915842447258501436270595713145278138169250604244897781921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F04AtanP2 * (q11EdgeS005G019082F04AtanDown ^ 2)) = q11EdgeS005G019082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F04AtanDown ^ 2) 2 q11EdgeS005G019082F04AtanP2 q11EdgeS005G019082F04AtanP3 q11EdgeS005G019082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_685b904f347c8848 : q11EdgeS005G019082F04AtanP4 = N3.frac (433262261551118954272380260451240049433260420209978701571090045792795586574866469761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G019082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F04AtanP4_exact : (q11EdgeS005G019082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G019082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G019082F04AtanP4 = N3.frac (433262261551118954272380260451240049433260420209978701571090045792795586574866469761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_685b904f347c8848
  have hBridge2 : q11EdgeS005G019082F04AtanP3 = N3.frac (534026915842447258501436270595713145278138169250604244897781921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0d530d034c922e88
  have hBridge3 : q11EdgeS005G019082F04AtanDown = N3.frac (-28483533071) (549755813888) := by simp only [q11EdgeS005G019082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28483533071 : Int) * (-28483533071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (811311656206750691041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F04AtanDown ^ 2) = (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) := pow_two q11EdgeS005G019082F04AtanDown
  have hBridge10 : (q11EdgeS005G019082F04AtanDown ^ 2) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (534026915842447258501436270595713145278138169250604244897781921 : Int) * (811311656206750691041 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (433262261551118954272380260451240049433260420209978701571090045792795586574866469761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F04AtanP3 * (q11EdgeS005G019082F04AtanDown ^ 2)) = N3.frac (433262261551118954272380260451240049433260420209978701571090045792795586574866469761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (433262261551118954272380260451240049433260420209978701571090045792795586574866469761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (433262261551118954272380260451240049433260420209978701571090045792795586574866469761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F04AtanP3 * (q11EdgeS005G019082F04AtanDown ^ 2)) = q11EdgeS005G019082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F04AtanDown ^ 2) 3 q11EdgeS005G019082F04AtanP3 q11EdgeS005G019082F04AtanP4 q11EdgeS005G019082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_644ad32986ddf8f6 : q11EdgeS005G019082F04AtanP5 = N3.frac (351510722990920719421393432511014769947441815705515280384498005650983599568843105784279419121386880111201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G019082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F04AtanP5_exact : (q11EdgeS005G019082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G019082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G019082F04AtanP5 = N3.frac (351510722990920719421393432511014769947441815705515280384498005650983599568843105784279419121386880111201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_644ad32986ddf8f6
  have hBridge2 : q11EdgeS005G019082F04AtanP4 = N3.frac (433262261551118954272380260451240049433260420209978701571090045792795586574866469761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_685b904f347c8848
  have hBridge3 : q11EdgeS005G019082F04AtanDown = N3.frac (-28483533071) (549755813888) := by simp only [q11EdgeS005G019082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28483533071 : Int) * (-28483533071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (811311656206750691041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F04AtanDown ^ 2) = (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) := pow_two q11EdgeS005G019082F04AtanDown
  have hBridge10 : (q11EdgeS005G019082F04AtanDown ^ 2) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (433262261551118954272380260451240049433260420209978701571090045792795586574866469761 : Int) * (811311656206750691041 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (351510722990920719421393432511014769947441815705515280384498005650983599568843105784279419121386880111201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F04AtanP4 * (q11EdgeS005G019082F04AtanDown ^ 2)) = N3.frac (351510722990920719421393432511014769947441815705515280384498005650983599568843105784279419121386880111201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (351510722990920719421393432511014769947441815705515280384498005650983599568843105784279419121386880111201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (351510722990920719421393432511014769947441815705515280384498005650983599568843105784279419121386880111201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F04AtanP4 * (q11EdgeS005G019082F04AtanDown ^ 2)) = q11EdgeS005G019082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F04AtanDown ^ 2) 4 q11EdgeS005G019082F04AtanP4 q11EdgeS005G019082F04AtanP5 q11EdgeS005G019082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a5de08b89b711873 : q11EdgeS005G019082F04AtanP6 = N3.frac (285184746844196246725176452667253593097309351994479645109306444867876697047266168430242856067898888897272753984157825674450241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G019082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F04AtanP6_exact : (q11EdgeS005G019082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G019082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G019082F04AtanP6 = N3.frac (285184746844196246725176452667253593097309351994479645109306444867876697047266168430242856067898888897272753984157825674450241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a5de08b89b711873
  have hBridge2 : q11EdgeS005G019082F04AtanP5 = N3.frac (351510722990920719421393432511014769947441815705515280384498005650983599568843105784279419121386880111201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_644ad32986ddf8f6
  have hBridge3 : q11EdgeS005G019082F04AtanDown = N3.frac (-28483533071) (549755813888) := by simp only [q11EdgeS005G019082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28483533071 : Int) * (-28483533071 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (811311656206750691041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F04AtanDown ^ 2) = (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanDown) := pow_two q11EdgeS005G019082F04AtanDown
  have hBridge10 : (q11EdgeS005G019082F04AtanDown ^ 2) = N3.frac (811311656206750691041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (351510722990920719421393432511014769947441815705515280384498005650983599568843105784279419121386880111201 : Int) * (811311656206750691041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (285184746844196246725176452667253593097309351994479645109306444867876697047266168430242856067898888897272753984157825674450241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F04AtanP5 * (q11EdgeS005G019082F04AtanDown ^ 2)) = N3.frac (285184746844196246725176452667253593097309351994479645109306444867876697047266168430242856067898888897272753984157825674450241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (285184746844196246725176452667253593097309351994479645109306444867876697047266168430242856067898888897272753984157825674450241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (285184746844196246725176452667253593097309351994479645109306444867876697047266168430242856067898888897272753984157825674450241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F04AtanP5 * (q11EdgeS005G019082F04AtanDown ^ 2)) = q11EdgeS005G019082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F04AtanDown ^ 2) 5 q11EdgeS005G019082F04AtanP5 q11EdgeS005G019082F04AtanP6 q11EdgeS005G019082F04AtanP5_exact hBridge19
def q11EdgeS005G019082F04AtanSeries : QI := ⟨((-139570046643622655637458455827247488718874842207817208804190360349566191571206695754975582739631179182881455559676899976427391010057363346318657453191489857 : Rat) / (6435 * 2 ^ 507)), ((-139570046641170443991947688165778073316745733037603325484493064330748491930624396473706532310853901531931458940903046793629337656197546715856804196323268287 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS005G019082F04AtanShifted : QI := ⟨((49681461945978455935413895424218966283674027572320140620952677212477699684199601922624813929363975698219103308517896079143993423123784943032800552734049424761692962915471 : Rat) / (613689422607421875 * 2 ^ 507)), ((49681461946212317062399752473521372945004635687438148000398030096750008305814582062301470404395111479095501436843153824421602107837548560456773387951682799080801094630257 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS005G019082F04AtanPositive : QI := ⟨((354220829112320344244327518520225112422765886318908227520803531124521914723355019859584096484902589265301067096880567827542495538990926875632508349956641422171377332618383 : Rat) / (613689422607421875 * 2 ^ 507)), ((354220829112554205372599036492489657324668691437144252511608386667869365063739835201512866056849257319167812090691494106222567347017730596629742479478032883911028010417009 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS005G019082F04AtanValue : QI := ⟨((1514668111371 : Rat) / 1099511627776), ((1514668111373 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ad628c2384fc7bed : q11EdgeS005G019082F04AtanSeries.lo = N3.frac (-139570046643622655637458455827247488718874842207817208804190360349566191571206695754975582739631179182881455559676899976427391010057363346318657453191489857) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec2e0189c39a72ce : q11EdgeS005G019082F04AtanSeries.hi = N3.frac (-139570046641170443991947688165778073316745733037603325484493064330748491930624396473706532310853901531931458940903046793629337656197546715856804196323268287) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F04AtanSeries_exact : atser q11EdgeS005G019082F04AtanRatio = q11EdgeS005G019082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G019082F04AtanRatio q11EdgeS005G019082F04AtanDown q11EdgeS005G019082F04AtanUp q11EdgeS005G019082F04AtanH0 q11EdgeS005G019082F04AtanP6 q11EdgeS005G019082F04AtanSeries
    q11EdgeS005G019082F04AtanDown_exact q11EdgeS005G019082F04AtanUp_exact q11EdgeS005G019082F04AtanH0_exact q11EdgeS005G019082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F04AtanDown = N3.frac (-28483533071) (549755813888) := by simp only [q11EdgeS005G019082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082F04AtanUp = N3.frac (-56967066141) (1099511627776) := by simp only [q11EdgeS005G019082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082F04AtanH0 = N3.frac (1247140410663012576724277751689531083635613898924580768814114578757124950831538575713990284954948584209330067722407953651) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_886fc547607b7e56
  have hBridge7 : q11EdgeS005G019082F04AtanP6 = N3.frac (285184746844196246725176452667253593097309351994479645109306444867876697047266168430242856067898888897272753984157825674450241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a5de08b89b711873
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-28483533071 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-28483533071 : Int) * (1247140410663012576724277751689531083635613898924580768814114578757124950831538575713990284954948584209330067722407953651 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-35522965131300439765614890188838284745217475403405547663327438055611802613889377971161679718886991743431081370725876595571693692221 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanH0) = N3.frac (-35522965131300439765614890188838284745217475403405547663327438055611802613889377971161679718886991743431081370725876595571693692221) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G019082F04AtanDown) = N3.frac (28483533071) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-28483533071) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (28483533071 : Int) * (285184746844196246725176452667253593097309351994479645109306444867876697047266168430242856067898888897272753984157825674450241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (8123069168081426678010638937858183877730788248652340780907273532267604125896053958622278547371491023389623209815006437681656319267420111 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G019082F04AtanDown) * q11EdgeS005G019082F04AtanP6) = N3.frac (8123069168081426678010638937858183877730788248652340780907273532267604125896053958622278547371491023389623209815006437681656319267420111) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (8123069168081426678010638937858183877730788248652340780907273532267604125896053958622278547371491023389623209815006437681656319267420111 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (8123069168081426678010638937858183877730788248652340780907273532267604125896053958622278547371491023389623209815006437681656319267420111 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G019082F04AtanDown) * q11EdgeS005G019082F04AtanP6) / (13 : Rat)) = N3.frac (8123069168081426678010638937858183877730788248652340780907273532267604125896053958622278547371491023389623209815006437681656319267420111) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-35522965131300439765614890188838284745217475403405547663327438055611802613889377971161679718886991743431081370725876595571693692221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (8123069168081426678010638937858183877730788248652340780907273532267604125896053958622278547371491023389623209815006437681656319267420111 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-139570046643622655637458455827247488718874842207817208804190360349566191571206695754975582739631179182881455559676899976427391010057363346318657453191489857 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanH0) - (((-q11EdgeS005G019082F04AtanDown) * q11EdgeS005G019082F04AtanP6) / (13 : Rat))) = N3.frac (-139570046643622655637458455827247488718874842207817208804190360349566191571206695754975582739631179182881455559676899976427391010057363346318657453191489857) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-35522965131300439765614890188838284745217475403405547663327438055611802613889377971161679718886991743431081370725876595571693692221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (8123069168081426678010638937858183877730788248652340780907273532267604125896053958622278547371491023389623209815006437681656319267420111 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-139570046643622647595619979426635077488342293728215169850709994183748818473005898810047498102537760146825693661900786820700413293200990041478901378445579967 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanH0) + (((-q11EdgeS005G019082F04AtanDown) * q11EdgeS005G019082F04AtanP6) / (13 : Rat))) = N3.frac (-139570046643622647595619979426635077488342293728215169850709994183748818473005898810047498102537760146825693661900786820700413293200990041478901378445579967) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-56967066141 : Int) * 549755813888 - (-28483533071 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G019082F04AtanUp - q11EdgeS005G019082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-139570046643622647595619979426635077488342293728215169850709994183748818473005898810047498102537760146825693661900786820700413293200990041478901378445579967 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-139570046641170443991947688165778073316745733037603325484493064330748491930624396473706532310853901531931458940903046793629337656197546715856804196323268287 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanH0) + (((-q11EdgeS005G019082F04AtanDown) * q11EdgeS005G019082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G019082F04AtanUp - q11EdgeS005G019082F04AtanDown)) = N3.frac (-139570046641170443991947688165778073316745733037603325484493064330748491930624396473706532310853901531931458940903046793629337656197546715856804196323268287) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G019082F04AtanSeries.lo = N3.frac (-139570046643622655637458455827247488718874842207817208804190360349566191571206695754975582739631179182881455559676899976427391010057363346318657453191489857) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad628c2384fc7bed
  have hBridge53 : q11EdgeS005G019082F04AtanSeries.hi = N3.frac (-139570046641170443991947688165778073316745733037603325484493064330748491930624396473706532310853901531931458940903046793629337656197546715856804196323268287) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec2e0189c39a72ce
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-139570046643622655637458455827247488718874842207817208804190360349566191571206695754975582739631179182881455559676899976427391010057363346318657453191489857 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-139570046643622655637458455827247488718874842207817208804190360349566191571206695754975582739631179182881455559676899976427391010057363346318657453191489857 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanH0) - (((-q11EdgeS005G019082F04AtanDown) * q11EdgeS005G019082F04AtanP6) / (13 : Rat))) = q11EdgeS005G019082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-139570046641170443991947688165778073316745733037603325484493064330748491930624396473706532310853901531931458940903046793629337656197546715856804196323268287 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-139570046641170443991947688165778073316745733037603325484493064330748491930624396473706532310853901531931458940903046793629337656197546715856804196323268287 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G019082F04AtanDown * q11EdgeS005G019082F04AtanH0) + (((-q11EdgeS005G019082F04AtanDown) * q11EdgeS005G019082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G019082F04AtanUp - q11EdgeS005G019082F04AtanDown)) = q11EdgeS005G019082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ee714bfa57cab222 : q11EdgeS005G019082F04AtanShifted.lo = N3.frac (49681461945978455935413895424218966283674027572320140620952677212477699684199601922624813929363975698219103308517896079143993423123784943032800552734049424761692962915471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca2f4f9770bf1aed : q11EdgeS005G019082F04AtanShifted.hi = N3.frac (49681461946212317062399752473521372945004635687438148000398030096750008305814582062301470404395111479095501436843153824421602107837548560456773387951682799080801094630257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F04AtanShifted_exact : atanS q11EdgeS005G019082F04AtanReduced = q11EdgeS005G019082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G019082F04AtanReduced q11EdgeS005G019082F04AtanRatio q11EdgeS005G019082F04AtanIndex q11EdgeS005G019082F04AtanSeries q11EdgeS005G019082F04AtanShifted
    q11EdgeS005G019082F04AtanIndex_exact q11EdgeS005G019082F04AtanRatio_exact q11EdgeS005G019082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082F04AtanSeries.lo = N3.frac (-139570046643622655637458455827247488718874842207817208804190360349566191571206695754975582739631179182881455559676899976427391010057363346318657453191489857) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad628c2384fc7bed
  have hBridge9 : q11EdgeS005G019082F04AtanSeries.hi = N3.frac (-139570046641170443991947688165778073316745733037603325484493064330748491930624396473706532310853901531931458940903046793629337656197546715856804196323268287) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec2e0189c39a72ce
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-139570046643622655637458455827247488718874842207817208804190360349566191571206695754975582739631179182881455559676899976427391010057363346318657453191489857 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (49681461945978455935413895424218966283674027572320140620952677212477699684199601922624813929363975698219103308517896079143993423123784943032800552734049424761692962915471 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G019082F04AtanSeries.lo) = N3.frac (49681461945978455935413895424218966283674027572320140620952677212477699684199601922624813929363975698219103308517896079143993423123784943032800552734049424761692962915471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-139570046641170443991947688165778073316745733037603325484493064330748491930624396473706532310853901531931458940903046793629337656197546715856804196323268287 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (49681461946212317062399752473521372945004635687438148000398030096750008305814582062301470404395111479095501436843153824421602107837548560456773387951682799080801094630257 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G019082F04AtanSeries.hi) = N3.frac (49681461946212317062399752473521372945004635687438148000398030096750008305814582062301470404395111479095501436843153824421602107837548560456773387951682799080801094630257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G019082F04AtanShifted.lo = N3.frac (49681461945978455935413895424218966283674027572320140620952677212477699684199601922624813929363975698219103308517896079143993423123784943032800552734049424761692962915471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee714bfa57cab222
  have hBridge21 : q11EdgeS005G019082F04AtanShifted.hi = N3.frac (49681461946212317062399752473521372945004635687438148000398030096750008305814582062301470404395111479095501436843153824421602107837548560456773387951682799080801094630257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca2f4f9770bf1aed
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (49681461945978455935413895424218966283674027572320140620952677212477699684199601922624813929363975698219103308517896079143993423123784943032800552734049424761692962915471 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (49681461945978455935413895424218966283674027572320140620952677212477699684199601922624813929363975698219103308517896079143993423123784943032800552734049424761692962915471 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G019082F04AtanSeries.lo) = q11EdgeS005G019082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (49681461946212317062399752473521372945004635687438148000398030096750008305814582062301470404395111479095501436843153824421602107837548560456773387951682799080801094630257 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (49681461946212317062399752473521372945004635687438148000398030096750008305814582062301470404395111479095501436843153824421602107837548560456773387951682799080801094630257 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G019082F04AtanSeries.hi) = q11EdgeS005G019082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G019082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5a2826c2ba4e4bca : q11EdgeS005G019082F04AtanPositive.lo = N3.frac (354220829112320344244327518520225112422765886318908227520803531124521914723355019859584096484902589265301067096880567827542495538990926875632508349956641422171377332618383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_255e545be9106dab : q11EdgeS005G019082F04AtanPositive.hi = N3.frac (354220829112554205372599036492489657324668691437144252511608386667869365063739835201512866056849257319167812090691494106222567347017730596629742479478032883911028010417009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F04AtanPositive_exact : atanP q11EdgeS005G019082F04AtanMagnitude = q11EdgeS005G019082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G019082F04AtanMagnitude q11EdgeS005G019082F04AtanReduced q11EdgeS005G019082F04AtanShifted q11EdgeS005G019082F04AtanPositive
    q11EdgeS005G019082F04AtanReduced_exact q11EdgeS005G019082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F04AtanMagnitude = N3.frac (1661353237890041211629) (325051203243750000000) := by simp only [q11EdgeS005G019082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 325051203243750000000 < (1661353237890041211629 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G019082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G019082F04AtanShifted.lo = N3.frac (49681461945978455935413895424218966283674027572320140620952677212477699684199601922624813929363975698219103308517896079143993423123784943032800552734049424761692962915471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee714bfa57cab222
  have hBridge24 : q11EdgeS005G019082F04AtanShifted.hi = N3.frac (49681461946212317062399752473521372945004635687438148000398030096750008305814582062301470404395111479095501436843153824421602107837548560456773387951682799080801094630257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca2f4f9770bf1aed
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (49681461946212317062399752473521372945004635687438148000398030096750008305814582062301470404395111479095501436843153824421602107837548560456773387951682799080801094630257 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (354220829112320344244327518520225112422765886318908227520803531124521914723355019859584096484902589265301067096880567827542495538990926875632508349956641422171377332618383 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G019082F04AtanShifted.hi) = N3.frac (354220829112320344244327518520225112422765886318908227520803531124521914723355019859584096484902589265301067096880567827542495538990926875632508349956641422171377332618383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (49681461945978455935413895424218966283674027572320140620952677212477699684199601922624813929363975698219103308517896079143993423123784943032800552734049424761692962915471 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (354220829112554205372599036492489657324668691437144252511608386667869365063739835201512866056849257319167812090691494106222567347017730596629742479478032883911028010417009 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G019082F04AtanShifted.lo) = N3.frac (354220829112554205372599036492489657324668691437144252511608386667869365063739835201512866056849257319167812090691494106222567347017730596629742479478032883911028010417009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G019082F04AtanPositive.lo = N3.frac (354220829112320344244327518520225112422765886318908227520803531124521914723355019859584096484902589265301067096880567827542495538990926875632508349956641422171377332618383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a2826c2ba4e4bca
  have hBridge46 : q11EdgeS005G019082F04AtanPositive.hi = N3.frac (354220829112554205372599036492489657324668691437144252511608386667869365063739835201512866056849257319167812090691494106222567347017730596629742479478032883911028010417009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_255e545be9106dab
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (354220829112320344244327518520225112422765886318908227520803531124521914723355019859584096484902589265301067096880567827542495538990926875632508349956641422171377332618383 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (354220829112320344244327518520225112422765886318908227520803531124521914723355019859584096484902589265301067096880567827542495538990926875632508349956641422171377332618383 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G019082F04AtanShifted.hi) = q11EdgeS005G019082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (354220829112554205372599036492489657324668691437144252511608386667869365063739835201512866056849257319167812090691494106222567347017730596629742479478032883911028010417009 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (354220829112554205372599036492489657324668691437144252511608386667869365063739835201512866056849257319167812090691494106222567347017730596629742479478032883911028010417009 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G019082F04AtanShifted.lo) = q11EdgeS005G019082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G019082F04AtanValue_exact : atanI q11EdgeS005G019082F04AtanArgument = q11EdgeS005G019082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G019082F04AtanArgument q11EdgeS005G019082F04AtanMagnitude q11EdgeS005G019082F04AtanPositive q11EdgeS005G019082F04AtanValue
    q11EdgeS005G019082F04AtanMagnitude_exact q11EdgeS005G019082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F04AtanArgument = N3.frac (1661353237890041211629) (325051203243750000000) := by simp only [q11EdgeS005G019082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 325051203243750000000 ≤ (1661353237890041211629 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G019082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082F04AtanPositive.lo = N3.frac (354220829112320344244327518520225112422765886318908227520803531124521914723355019859584096484902589265301067096880567827542495538990926875632508349956641422171377332618383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a2826c2ba4e4bca
  have hBridge10 : q11EdgeS005G019082F04AtanPositive.hi = N3.frac (354220829112554205372599036492489657324668691437144252511608386667869365063739835201512866056849257319167812090691494106222567347017730596629742479478032883911028010417009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_255e545be9106dab
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1514668111371 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (354220829112320344244327518520225112422765886318908227520803531124521914723355019859584096484902589265301067096880567827542495538990926875632508349956641422171377332618383 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 139939678979926325660713414025005079626673739902229962187780147471707920654620628604017300681870672793681004785642680255479953333626904450405664444670707423147272551006208 rfl
  have hInt13 : (354220829112320344244327518520225112422765886318908227520803531124521914723355019859584096484902589265301067096880567827542495538990926875632508349956641422171377332618383 : Int) * 1099511627776 < ((1514668111371 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 117192505612501322453725986598598442645226791912798381566186892978714698728485825994052072415263033886811619876965340459172305527124713033702844772097292576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS005G019082F04AtanPositive.lo) = N3.frac (1514668111371) 1099511627776 := root129_rdn_cert (1514668111371 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1514668111373 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (354220829112554205372599036492489657324668691437144252511608386667869365063739835201512866056849257319167812090691494106222567347017730596629742479478032883911028010417009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 139940524206847336529302599384397052646969187490863769264305158717118888108793629501847664551299805252938978368894617916946036384997934710144697137774048891136250147241983 rfl
  have hInt17 : (354220829112554205372599036492489657324668691437144252511608386667869365063739835201512866056849257319167812090691494106222567347017730596629742479478032883911028010417009 : Int) * 1099511627776 ≤ (1514668111373 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 117191660385580311585136801239206469624931344324164574489661881733303731274312825096221708545833901427553646293713402797706222475753682773963812078993951108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS005G019082F04AtanPositive.hi) = N3.frac (1514668111373) 1099511627776 := root129_rup_cert (1514668111373 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G019082F04AtanValue.lo = N3.frac (1514668111371) (1099511627776) := by simp only [q11EdgeS005G019082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G019082F04AtanValue.hi = N3.frac (1514668111373) (1099511627776) := by simp only [q11EdgeS005G019082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1514668111371 : Int) * 1099511627776 = (1514668111371 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G019082F04AtanPositive.lo) = q11EdgeS005G019082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1514668111373 : Int) * 1099511627776 = (1514668111373 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G019082F04AtanPositive.hi) = q11EdgeS005G019082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G019082F04 : EV := ⟨⟨((4819376796523 : Rat) / 1099511627776), ((2409688398269 : Rat) / 549755813888)⟩, ⟨((3555822326941 : Rat) / 2199023255552), ((1777911163473 : Rat) / 1099511627776)⟩, ⟨((1514668111371 : Rat) / 1099511627776), ((1514668111373 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G019082F04AtU_exact : edge q11EdgeS005G019082F04U q11EdgeS005G019082Y = q11EdgeS005G019082F04 := by
  refine q11Edge082_exact q11EdgeS005G019082F04U q11EdgeS005G019082Y q11EdgeS005G019082F04LogArgument q11EdgeS005G019082F04AtanArgument q11EdgeS005G019082F04LogValue q11EdgeS005G019082F04AtanValue q11EdgeS005G019082F04
    q11EdgeS005G019082F04LogArgument_exact q11EdgeS005G019082F04AtanArgument_exact q11EdgeS005G019082F04LogValue_exact q11EdgeS005G019082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F04U = N3.frac (1661353237890041211629) (336019785482100605000) := by simp only [q11EdgeS005G019082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (336019785482100605000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 336019785482100605000 ≤ (1661353237890041211629 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G019082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (67203957096420121 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 67203957096420121 ≤ (65010240648750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G019082F04LogValue.lo = N3.frac (3555822326941) (1099511627776) := by simp only [q11EdgeS005G019082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G019082F04LogValue.hi = N3.frac (1777911163473) (549755813888) := by simp only [q11EdgeS005G019082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3555822326941 : Int) * (2199023255552 : Int) = (3555822326941 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F04LogValue.lo) = N3.frac (3555822326941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1777911163473 : Int) * (1099511627776 : Int) = (1777911163473 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F04LogValue.hi) = N3.frac (1777911163473) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G019082F04AtanValue.lo = N3.frac (1514668111371) (1099511627776) := by simp only [q11EdgeS005G019082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G019082F04AtanValue.hi = N3.frac (1514668111373) (1099511627776) := by simp only [q11EdgeS005G019082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3555822326941 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1356799071389 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F04LogValue.lo) - (1 : Rat)) = N3.frac (1356799071389) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1661353237890041211629 : Int) * (1356799071389 : Int) * (738915322600733538230688808960000 : Int) = (2254122530418316325629167627982681 : Int) * 336019785482100605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F04LogValue.lo) - (1 : Rat))) = N3.frac (2254122530418316325629167627982681) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (65010240648750000 : Int) * (1514668111371 : Int) * (4618220766254584613941805056 : Int) = (6154308651451023518246015625 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G019082Y * q11EdgeS005G019082F04AtanValue.lo) = N3.frac (6154308651451023518246015625) (4618220766254584613941805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2254122530418316325629167627982681 : Int) * 4618220766254584613941805056 + (6154308651451023518246015625 : Int) * 738915322600733538230688808960000) * (738915322600733538230688808960000 : Int) = (3238811914650480088548530127982681 : Int) * 738915322600733538230688808960000 * 4618220766254584613941805056 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F04AtanValue.lo)) = N3.frac (3238811914650480088548530127982681) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1777911163473 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (678399535697 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F04LogValue.hi) - (1 : Rat)) = N3.frac (678399535697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1661353237890041211629 : Int) * (678399535697 : Int) * (369457661300366769115344404480000 : Int) = (1127061265213311545909308917020413 : Int) * 336019785482100605000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F04LogValue.hi) - (1 : Rat))) = N3.frac (1127061265213311545909308917020413) (369457661300366769115344404480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (65010240648750000 : Int) * (1514668111373 : Int) * (4618220766254584613941805056 : Int) = (6154308651459149798327109375 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G019082Y * q11EdgeS005G019082F04AtanValue.hi) = N3.frac (6154308651459149798327109375) (4618220766254584613941805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1127061265213311545909308917020413 : Int) * 4618220766254584613941805056 + (6154308651459149798327109375 : Int) * 369457661300366769115344404480000) * (369457661300366769115344404480000 : Int) = (1619405957330043529775477667020413 : Int) * 369457661300366769115344404480000 * 4618220766254584613941805056 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F04AtanValue.hi)) = N3.frac (1619405957330043529775477667020413) (369457661300366769115344404480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (738915322600733538230688808960000 : Nat) := by decide +kernel
  have hInt79 : (4819376796523 : Int) * 738915322600733538230688808960000 ≤ (3238811914650480088548530127982681 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3238811914650480088548530127982681 : Int) * 1099511627776 < ((4819376796523 : Int)+1) * 738915322600733538230688808960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F04AtanValue.lo))) = N3.frac (4819376796523) 1099511627776 := root129_rdn_cert (4819376796523 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (369457661300366769115344404480000 : Nat) := by decide +kernel
  have hInt83 : ((4819376796538 : Int)-1) * 369457661300366769115344404480000 < (1619405957330043529775477667020413 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1619405957330043529775477667020413 : Int) * 1099511627776 ≤ (4819376796538 : Int) * 369457661300366769115344404480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F04AtanValue.hi))) = N3.frac (4819376796538) 1099511627776 := root129_rup_cert (4819376796538 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G019082F04.g.lo = N3.frac (4819376796523) (1099511627776) := by simp only [q11EdgeS005G019082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4819376796523 : Int) * 1099511627776 = (4819376796523 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F04AtanValue.lo))) = q11EdgeS005G019082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G019082F04.g.hi = N3.frac (2409688398269) (549755813888) := by simp only [q11EdgeS005G019082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4819376796538 : Int) * 549755813888 = (2409688398269 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F04AtanValue.hi))) = q11EdgeS005G019082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G019082F04.l.lo = N3.frac (3555822326941) (2199023255552) := by simp only [q11EdgeS005G019082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3555822326941 : Int) * 2199023255552 = (3555822326941 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F04LogValue.lo) = q11EdgeS005G019082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G019082F04.l.hi = N3.frac (1777911163473) (1099511627776) := by simp only [q11EdgeS005G019082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1777911163473 : Int) * 1099511627776 = (1777911163473 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F04LogValue.hi) = q11EdgeS005G019082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G019082F04.a.lo = N3.frac (1514668111371) (1099511627776) := by simp only [q11EdgeS005G019082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1514668111371 : Int) * 1099511627776 = (1514668111371 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G019082F04AtanValue.lo = q11EdgeS005G019082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G019082F04.a.hi = N3.frac (1514668111373) (1099511627776) := by simp only [q11EdgeS005G019082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1514668111373 : Int) * 1099511627776 = (1514668111373 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G019082F04AtanValue.hi = q11EdgeS005G019082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G019082F04_exact : edge (q11EdgeS005G019082X + frequencyEdge 4) q11EdgeS005G019082Y = q11EdgeS005G019082F04 := by
  rw [q11EdgeS005G019082F04U_exact]
  exact q11EdgeS005G019082F04AtU_exact

end Li2Lean.P0.Q11Data
end
