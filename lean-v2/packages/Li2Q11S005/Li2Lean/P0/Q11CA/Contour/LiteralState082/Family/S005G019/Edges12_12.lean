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

def q11EdgeS005G019082F03U : Rat := ((1325333452407940606629 : Rat) / 336019785482100605000)
def q11EdgeS005G019082F03LogArgument : Rat := ((1862167044801760639477502907652836518743641 : Rat) / 112909296235436908513360843341366025000000)
def q11EdgeS005G019082F03AtanArgument : Rat := ((441777817469313535543 : Rat) / 108350401081250000000)
theorem q11EdgeS005G019082F03U_exact : q11EdgeS005G019082X + frequencyEdge 3 = q11EdgeS005G019082F03U := by
  have hBridge1 : q11EdgeS005G019082X = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((149264203220588489129 : Int) * 2 + (7 : Int) * 336019785482100605000) * (336019785482100605000 : Int) = (1325333452407940606629 : Int) * 336019785482100605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082X + frequencyEdge 3) = N3.frac (1325333452407940606629) (336019785482100605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G019082F03U = N3.frac (1325333452407940606629) (336019785482100605000) := by simp only [q11EdgeS005G019082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1325333452407940606629 : Int) * 336019785482100605000 = (1325333452407940606629 : Int) * 336019785482100605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G019082X + frequencyEdge 3) = q11EdgeS005G019082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G019082F03LogArgument_exact : q11EdgeS005G019082F03U ^ 2 + q11EdgeS005G019082Y ^ 2 = q11EdgeS005G019082F03LogArgument := by
  have hBridge1 : q11EdgeS005G019082F03U = N3.frac (1325333452407940606629) (336019785482100605000) := by simp only [q11EdgeS005G019082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1325333452407940606629 : Int) * (1325333452407940606629 : Int) * (112909296235436908513360843341366025000000 : Int) = (1756508760071550968955588845152836518743641 : Int) * 336019785482100605000 * 336019785482100605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F03U * q11EdgeS005G019082F03U) = N3.frac (1756508760071550968955588845152836518743641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F03U ^ 2) = (q11EdgeS005G019082F03U * q11EdgeS005G019082F03U) := pow_two q11EdgeS005G019082F03U
  have hBridge8 : (q11EdgeS005G019082F03U ^ 2) = N3.frac (1756508760071550968955588845152836518743641) (112909296235436908513360843341366025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1756508760071550968955588845152836518743641 : Int) * 4516371849417476340534433733654641 + (4226331389208386820876562500000000 : Int) * 112909296235436908513360843341366025000000) * (112909296235436908513360843341366025000000 : Int) = (1862167044801760639477502907652836518743641 : Int) * 112909296235436908513360843341366025000000 * 4516371849417476340534433733654641 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G019082F03U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = N3.frac (1862167044801760639477502907652836518743641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082F03LogArgument = N3.frac (1862167044801760639477502907652836518743641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1862167044801760639477502907652836518743641 : Int) * 112909296235436908513360843341366025000000 = (1862167044801760639477502907652836518743641 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G019082F03U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = q11EdgeS005G019082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G019082F03AtanArgument_exact : q11EdgeS005G019082F03U / q11EdgeS005G019082Y = q11EdgeS005G019082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G019082F03U = N3.frac (1325333452407940606629) (336019785482100605000) := by simp only [q11EdgeS005G019082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65010240648750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1325333452407940606629 : Int) * 67203957096420121 * (108350401081250000000 : Int) = (441777817469313535543 : Int) * 336019785482100605000 * (65010240648750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F03U / q11EdgeS005G019082Y) = N3.frac (441777817469313535543) (108350401081250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G019082F03AtanArgument = N3.frac (441777817469313535543) (108350401081250000000) := by simp only [q11EdgeS005G019082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (441777817469313535543 : Int) * 108350401081250000000 = (441777817469313535543 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082F03U / q11EdgeS005G019082Y) = q11EdgeS005G019082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G019082F03LogK : Int := 4
def q11EdgeS005G019082F03LogDown : Rat := ((566681173209 : Rat) / 549755813888)
def q11EdgeS005G019082F03LogUp : Rat := ((1133362346419 : Rat) / 1099511627776)
def q11EdgeS005G019082F03LogY : Rat := ((16925359321 : Rat) / 1116436987097)
theorem q11EdgeS005G019082F03LogK_exact : logRed q11EdgeS005G019082F03LogArgument = q11EdgeS005G019082F03LogK := by
  have hBridge1 : q11EdgeS005G019082F03LogArgument = N3.frac (1862167044801760639477502907652836518743641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (112909296235436908513360843341366025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-28205064356916243173951636211267015078039 : Int) * 1862167044801760639477502907652836518743641 + (465174641000710096944615885355674064888954 : Int) * 112909296235436908513360843341366025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G019082F03LogArgument.num = (1862167044801760639477502907652836518743641 : Int) ∧ q11EdgeS005G019082F03LogArgument.den = (112909296235436908513360843341366025000000 : Nat) := N3.canonical hInt2 (-28205064356916243173951636211267015078039) (465174641000710096944615885355674064888954) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1862167044801760639477502907652836518743641 := by decide +kernel
  have hInt6 : (1862167044801760639477502907652836518743641 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1862167044801760639477502907652836518743641 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 112909296235436908513360843341366025000000 := by decide +kernel
  have hInt9 : (112909296235436908513360843341366025000000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 112909296235436908513360843341366025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1806548739766990536213773493461856400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1862167044801760639477502907652836518743641 : Int) * 1 * (1806548739766990536213773493461856400000000 : Int) = (1862167044801760639477502907652836518743641 : Int) * 112909296235436908513360843341366025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082F03LogArgument / pow2z (4 : Int)) = N3.frac (1862167044801760639477502907652836518743641) (1806548739766990536213773493461856400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1806548739766990536213773493461856400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1862167044801760639477502907652836518743641 : Int) * 3 ≤ (4 : Int) * 1806548739766990536213773493461856400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G019082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1806548739766990536213773493461856400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1806548739766990536213773493461856400000000 ≤ (1862167044801760639477502907652836518743641 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G019082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G019082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G019082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1862167044801760639477502907652836518743641 : Int) - (Nat.log2 112909296235436908513360843341366025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G019082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G019082F03LogDown_exact : rdn (q11EdgeS005G019082F03LogArgument / pow2z q11EdgeS005G019082F03LogK) = q11EdgeS005G019082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G019082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G019082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F03LogArgument = N3.frac (1862167044801760639477502907652836518743641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1806548739766990536213773493461856400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1862167044801760639477502907652836518743641 : Int) * 1 * (1806548739766990536213773493461856400000000 : Int) = (1862167044801760639477502907652836518743641 : Int) * 112909296235436908513360843341366025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F03LogArgument / pow2z q11EdgeS005G019082F03LogK) = N3.frac (1862167044801760639477502907652836518743641) (1806548739766990536213773493461856400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1806548739766990536213773493461856400000000 : Nat) := by decide +kernel
  have hInt17 : (1133362346418 : Int) * 1806548739766990536213773493461856400000000 ≤ (1862167044801760639477502907652836518743641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1862167044801760639477502907652836518743641 : Int) * 1099511627776 < ((1133362346418 : Int)+1) * 1806548739766990536213773493461856400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G019082F03LogArgument / pow2z q11EdgeS005G019082F03LogK)) = N3.frac (1133362346418) 1099511627776 := root129_rdn_cert (1133362346418 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082F03LogDown = N3.frac (566681173209) (549755813888) := by simp only [q11EdgeS005G019082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1133362346418 : Int) * 549755813888 = (566681173209 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G019082F03LogArgument / pow2z q11EdgeS005G019082F03LogK)) = q11EdgeS005G019082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082F03LogUp_exact : rup (q11EdgeS005G019082F03LogArgument / pow2z q11EdgeS005G019082F03LogK) = q11EdgeS005G019082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G019082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G019082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F03LogArgument = N3.frac (1862167044801760639477502907652836518743641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1806548739766990536213773493461856400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1862167044801760639477502907652836518743641 : Int) * 1 * (1806548739766990536213773493461856400000000 : Int) = (1862167044801760639477502907652836518743641 : Int) * 112909296235436908513360843341366025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F03LogArgument / pow2z q11EdgeS005G019082F03LogK) = N3.frac (1862167044801760639477502907652836518743641) (1806548739766990536213773493461856400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1806548739766990536213773493461856400000000 : Nat) := by decide +kernel
  have hInt17 : ((1133362346419 : Int)-1) * 1806548739766990536213773493461856400000000 < (1862167044801760639477502907652836518743641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1862167044801760639477502907652836518743641 : Int) * 1099511627776 ≤ (1133362346419 : Int) * 1806548739766990536213773493461856400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G019082F03LogArgument / pow2z q11EdgeS005G019082F03LogK)) = N3.frac (1133362346419) 1099511627776 := root129_rup_cert (1133362346419 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082F03LogUp = N3.frac (1133362346419) (1099511627776) := by simp only [q11EdgeS005G019082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1133362346419 : Int) * 1099511627776 = (1133362346419 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G019082F03LogArgument / pow2z q11EdgeS005G019082F03LogK)) = q11EdgeS005G019082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082F03LogY_exact : logCoordinate q11EdgeS005G019082F03LogDown = q11EdgeS005G019082F03LogY := by
  have hBridge1 : q11EdgeS005G019082F03LogDown = N3.frac (566681173209) (549755813888) := by simp only [q11EdgeS005G019082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((566681173209 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (16925359321 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082F03LogDown - (1 : Rat)) = N3.frac (16925359321) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((566681173209 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116436987097 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082F03LogDown + (1 : Rat)) = N3.frac (1116436987097) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16925359321 : Int) * 549755813888 * (1116436987097 : Int) = (16925359321 : Int) * 549755813888 * (1116436987097 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G019082F03LogDown - (1 : Rat)) / (q11EdgeS005G019082F03LogDown + (1 : Rat))) = N3.frac (16925359321) (1116436987097) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G019082F03LogDown = ((q11EdgeS005G019082F03LogDown - (1 : Rat)) / (q11EdgeS005G019082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G019082F03LogDown = N3.frac (16925359321) (1116436987097) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G019082F03LogY = N3.frac (16925359321) (1116436987097) := by simp only [q11EdgeS005G019082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16925359321 : Int) * 1116436987097 = (16925359321 : Int) * 1116436987097 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G019082F03LogDown = q11EdgeS005G019082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G019082F03LogH0 : Rat := ((10425062663470633153305401120456058197740701112081795098254408662037251761635399657182495907124796972220548074517031160979372 : Rat) / 10424263949278048182607097741233863684612864251707318854497792411480379705168846772529976405630204923968313122971238819609785)
def q11EdgeS005G019082F03LogH1 : Rat := ((2788146610678602920078760998394893073510830513621217086804652681460192219355340014347388769330390307 : Rat) / 8363286360496808972702672830175586054596144845483958473344721570636217062643021885587840030055489865)
def q11EdgeS005G019082F03LogH2 : Rat := ((1342177127451987933238577834134486051971374075218990679661246127800569349472 : Rat) / 6709783931796556409527675901231868894234730329584432620546341926346622688985)
def q11EdgeS005G019082F03LogH3 : Rat := ((153833067308183291990755894753704378187938800529935 : Rat) / 1076638978286063040685657950893921579268295356563733)
def q11EdgeS005G019082F03LogH4 : Rat := ((13713325217833801043590868 : Rat) / 123396723069664467504253491)
def q11EdgeS005G019082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082F03LogP1 : Rat := ((286467788144961581041 : Rat) / 1246431546158226944487409)
def q11EdgeS005G019082F03LogP2 : Rat := ((82063793644666590952609874593906410643681 : Rat) / 1553591599258388226097630520770449609333759533281)
def q11EdgeS005G019082F03LogP3 : Rat := ((23508633452172193580648200383675721462516363358921388256051921 : Rat) / 1936445579162065341855029120124637487513630686748754003043677323620958929)
def q11EdgeS005G019082F03LogP4 : Rat := ((6734466227354420763496312607320209305900202915487169010443257216048644204745229761 : Rat) / 2413646857286236355758347137135811271167718570125240540647827293112905357184133300313950946624961)
def q11EdgeS005G019082F03LogP5 : Rat := ((1929207644487164879924575215312716782088965009085094873195566518699527211988628655869789288757366561201 : Rat) / 3008445584207228912729321137441230500609773232815965037373100263053500636412365590917742108406985548042803210092709616049)
def q11EdgeS005G019082F03LogP6 : Rat := ((552655846788589507844521537395773048877558243326677270530776713744626931606557288069506133244739427818211836335282247790241 : Rat) / 3749821481056306670514854772193815836913809161278388507248080763598769624284985677321032277965801783343628274165137202173375550808924125504827041)
theorem q11EdgeS005G019082F03LogH6_exact : hsum (q11EdgeS005G019082F03LogY ^ 2) 6 0 = q11EdgeS005G019082F03LogH6 := by
  have hBridge1 : q11EdgeS005G019082F03LogY = N3.frac (16925359321) (1116436987097) := by simp only [q11EdgeS005G019082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16925359321 : Int) * (16925359321 : Int) * (1246431546158226944487409 : Int) = (286467788144961581041 : Int) * 1116436987097 * 1116436987097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) = N3.frac (286467788144961581041) (1246431546158226944487409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F03LogY ^ 2) = (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) := pow_two q11EdgeS005G019082F03LogY
  have hBridge8 : (q11EdgeS005G019082F03LogY ^ 2) = N3.frac (286467788144961581041) (1246431546158226944487409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G019082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G019082F03LogH5_exact : hsum (q11EdgeS005G019082F03LogY ^ 2) 5 1 = q11EdgeS005G019082F03LogH5 := by
  have hBridge1 : q11EdgeS005G019082F03LogY = N3.frac (16925359321) (1116436987097) := by simp only [q11EdgeS005G019082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16925359321 : Int) * (16925359321 : Int) * (1246431546158226944487409 : Int) = (286467788144961581041 : Int) * 1116436987097 * 1116436987097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) = N3.frac (286467788144961581041) (1246431546158226944487409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F03LogY ^ 2) = (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) := pow_two q11EdgeS005G019082F03LogY
  have hBridge8 : (q11EdgeS005G019082F03LogY ^ 2) = N3.frac (286467788144961581041) (1246431546158226944487409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (286467788144961581041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1246431546158226944487409 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F03LogY ^ 2) * q11EdgeS005G019082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082F03LogY ^ 2) * q11EdgeS005G019082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082F03LogY ^ 2) * q11EdgeS005G019082F03LogH6)) = q11EdgeS005G019082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F03LogY ^ 2) 5 0 q11EdgeS005G019082F03LogH6 q11EdgeS005G019082F03LogH5 q11EdgeS005G019082F03LogH6_exact hBridge32
theorem q11EdgeS005G019082F03LogH4_exact : hsum (q11EdgeS005G019082F03LogY ^ 2) 4 2 = q11EdgeS005G019082F03LogH4 := by
  have hBridge1 : q11EdgeS005G019082F03LogY = N3.frac (16925359321) (1116436987097) := by simp only [q11EdgeS005G019082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16925359321 : Int) * (16925359321 : Int) * (1246431546158226944487409 : Int) = (286467788144961581041 : Int) * 1116436987097 * 1116436987097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) = N3.frac (286467788144961581041) (1246431546158226944487409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F03LogY ^ 2) = (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) := pow_two q11EdgeS005G019082F03LogY
  have hBridge8 : (q11EdgeS005G019082F03LogY ^ 2) = N3.frac (286467788144961581041) (1246431546158226944487409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F03LogH4 = N3.frac (13713325217833801043590868) (123396723069664467504253491) := by simp only [q11EdgeS005G019082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13710747007740496389361499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (286467788144961581041 : Int) * (1 : Int) * (13710747007740496389361499 : Int) = (286467788144961581041 : Int) * 1246431546158226944487409 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F03LogY ^ 2) * q11EdgeS005G019082F03LogH5) = N3.frac (286467788144961581041) (13710747007740496389361499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13710747007740496389361499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (123396723069664467504253491 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13710747007740496389361499 + (286467788144961581041 : Int) * 9) * (123396723069664467504253491 : Int) = (13713325217833801043590868 : Int) * 9 * 13710747007740496389361499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082F03LogY ^ 2) * q11EdgeS005G019082F03LogH5)) = N3.frac (13713325217833801043590868) (123396723069664467504253491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123396723069664467504253491 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (123396723069664467504253491 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13713325217833801043590868 : Int) * 123396723069664467504253491 = (13713325217833801043590868 : Int) * 123396723069664467504253491 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082F03LogY ^ 2) * q11EdgeS005G019082F03LogH5)) = q11EdgeS005G019082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F03LogY ^ 2) 4 1 q11EdgeS005G019082F03LogH5 q11EdgeS005G019082F03LogH4 q11EdgeS005G019082F03LogH5_exact hBridge32
theorem q11EdgeS005G019082F03LogH3_exact : hsum (q11EdgeS005G019082F03LogY ^ 2) 3 3 = q11EdgeS005G019082F03LogH3 := by
  have hBridge1 : q11EdgeS005G019082F03LogY = N3.frac (16925359321) (1116436987097) := by simp only [q11EdgeS005G019082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16925359321 : Int) * (16925359321 : Int) * (1246431546158226944487409 : Int) = (286467788144961581041 : Int) * 1116436987097 * 1116436987097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) = N3.frac (286467788144961581041) (1246431546158226944487409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F03LogY ^ 2) = (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) := pow_two q11EdgeS005G019082F03LogY
  have hBridge8 : (q11EdgeS005G019082F03LogY ^ 2) = N3.frac (286467788144961581041) (1246431546158226944487409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F03LogH3 = N3.frac (153833067308183291990755894753704378187938800529935) (1076638978286063040685657950893921579268295356563733) := by simp only [q11EdgeS005G019082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F03LogH4 = N3.frac (13713325217833801043590868) (123396723069664467504253491) := by simp only [q11EdgeS005G019082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (123396723069664467504253491 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (153805568326580434383665421556274511324042193794819 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (286467788144961581041 : Int) * (13713325217833801043590868 : Int) * (153805568326580434383665421556274511324042193794819 : Int) = (3928425943265372441496171061409551985229533588 : Int) * 1246431546158226944487409 * 123396723069664467504253491 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F03LogY ^ 2) * q11EdgeS005G019082F03LogH4) = N3.frac (3928425943265372441496171061409551985229533588) (153805568326580434383665421556274511324042193794819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (153805568326580434383665421556274511324042193794819 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1076638978286063040685657950893921579268295356563733 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 153805568326580434383665421556274511324042193794819 + (3928425943265372441496171061409551985229533588 : Int) * 7) * (1076638978286063040685657950893921579268295356563733 : Int) = (153833067308183291990755894753704378187938800529935 : Int) * 7 * 153805568326580434383665421556274511324042193794819 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082F03LogY ^ 2) * q11EdgeS005G019082F03LogH4)) = N3.frac (153833067308183291990755894753704378187938800529935) (1076638978286063040685657950893921579268295356563733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1076638978286063040685657950893921579268295356563733 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1076638978286063040685657950893921579268295356563733 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (153833067308183291990755894753704378187938800529935 : Int) * 1076638978286063040685657950893921579268295356563733 = (153833067308183291990755894753704378187938800529935 : Int) * 1076638978286063040685657950893921579268295356563733 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082F03LogY ^ 2) * q11EdgeS005G019082F03LogH4)) = q11EdgeS005G019082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F03LogY ^ 2) 3 2 q11EdgeS005G019082F03LogH4 q11EdgeS005G019082F03LogH3 q11EdgeS005G019082F03LogH4_exact hBridge32
theorem q11EdgeS005G019082F03LogH2_exact : hsum (q11EdgeS005G019082F03LogY ^ 2) 2 4 = q11EdgeS005G019082F03LogH2 := by
  have hBridge1 : q11EdgeS005G019082F03LogY = N3.frac (16925359321) (1116436987097) := by simp only [q11EdgeS005G019082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16925359321 : Int) * (16925359321 : Int) * (1246431546158226944487409 : Int) = (286467788144961581041 : Int) * 1116436987097 * 1116436987097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) = N3.frac (286467788144961581041) (1246431546158226944487409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F03LogY ^ 2) = (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) := pow_two q11EdgeS005G019082F03LogY
  have hBridge8 : (q11EdgeS005G019082F03LogY ^ 2) = N3.frac (286467788144961581041) (1246431546158226944487409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F03LogH2 = N3.frac (1342177127451987933238577834134486051971374075218990679661246127800569349472) (6709783931796556409527675901231868894234730329584432620546341926346622688985) := by simp only [q11EdgeS005G019082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F03LogH3 = N3.frac (153833067308183291990755894753704378187938800529935) (1076638978286063040685657950893921579268295356563733) := by simp only [q11EdgeS005G019082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1076638978286063040685657950893921579268295356563733 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1341956786359311281905535180246373778846946065916886524109268385269324537797 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (286467788144961581041 : Int) * (153833067308183291990755894753704378187938800529935 : Int) * (1341956786359311281905535180246373778846946065916886524109268385269324537797 : Int) = (44068218535330266608530777622454624885601860420831110395548506248962335 : Int) * 1246431546158226944487409 * 1076638978286063040685657950893921579268295356563733 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F03LogY ^ 2) * q11EdgeS005G019082F03LogH3) = N3.frac (44068218535330266608530777622454624885601860420831110395548506248962335) (1341956786359311281905535180246373778846946065916886524109268385269324537797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1341956786359311281905535180246373778846946065916886524109268385269324537797 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6709783931796556409527675901231868894234730329584432620546341926346622688985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1341956786359311281905535180246373778846946065916886524109268385269324537797 + (44068218535330266608530777622454624885601860420831110395548506248962335 : Int) * 5) * (6709783931796556409527675901231868894234730329584432620546341926346622688985 : Int) = (1342177127451987933238577834134486051971374075218990679661246127800569349472 : Int) * 5 * 1341956786359311281905535180246373778846946065916886524109268385269324537797 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082F03LogY ^ 2) * q11EdgeS005G019082F03LogH3)) = N3.frac (1342177127451987933238577834134486051971374075218990679661246127800569349472) (6709783931796556409527675901231868894234730329584432620546341926346622688985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6709783931796556409527675901231868894234730329584432620546341926346622688985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6709783931796556409527675901231868894234730329584432620546341926346622688985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1342177127451987933238577834134486051971374075218990679661246127800569349472 : Int) * 6709783931796556409527675901231868894234730329584432620546341926346622688985 = (1342177127451987933238577834134486051971374075218990679661246127800569349472 : Int) * 6709783931796556409527675901231868894234730329584432620546341926346622688985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082F03LogY ^ 2) * q11EdgeS005G019082F03LogH3)) = q11EdgeS005G019082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F03LogY ^ 2) 2 3 q11EdgeS005G019082F03LogH3 q11EdgeS005G019082F03LogH2 q11EdgeS005G019082F03LogH3_exact hBridge32
theorem q11EdgeS005G019082F03LogH1_exact : hsum (q11EdgeS005G019082F03LogY ^ 2) 1 5 = q11EdgeS005G019082F03LogH1 := by
  have hBridge1 : q11EdgeS005G019082F03LogY = N3.frac (16925359321) (1116436987097) := by simp only [q11EdgeS005G019082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16925359321 : Int) * (16925359321 : Int) * (1246431546158226944487409 : Int) = (286467788144961581041 : Int) * 1116436987097 * 1116436987097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) = N3.frac (286467788144961581041) (1246431546158226944487409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F03LogY ^ 2) = (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) := pow_two q11EdgeS005G019082F03LogY
  have hBridge8 : (q11EdgeS005G019082F03LogY ^ 2) = N3.frac (286467788144961581041) (1246431546158226944487409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F03LogH1 = N3.frac (2788146610678602920078760998394893073510830513621217086804652681460192219355340014347388769330390307) (8363286360496808972702672830175586054596144845483958473344721570636217062643021885587840030055489865) := by simp only [q11EdgeS005G019082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F03LogH2 = N3.frac (1342177127451987933238577834134486051971374075218990679661246127800569349472) (6709783931796556409527675901231868894234730329584432620546341926346622688985) := by simp only [q11EdgeS005G019082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6709783931796556409527675901231868894234730329584432620546341926346622688985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8363286360496808972702672830175586054596144845483958473344721570636217062643021885587840030055489865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (286467788144961581041 : Int) * (1342177127451987933238577834134486051971374075218990679661246127800569349472 : Int) * (8363286360496808972702672830175586054596144845483958473344721570636217062643021885587840030055489865 : Int) = (384490512999929177870055003031055312115565126564262356412157914786531807666052484775425978560352 : Int) * 1246431546158226944487409 * 6709783931796556409527675901231868894234730329584432620546341926346622688985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F03LogY ^ 2) * q11EdgeS005G019082F03LogH2) = N3.frac (384490512999929177870055003031055312115565126564262356412157914786531807666052484775425978560352) (8363286360496808972702672830175586054596144845483958473344721570636217062643021885587840030055489865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8363286360496808972702672830175586054596144845483958473344721570636217062643021885587840030055489865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8363286360496808972702672830175586054596144845483958473344721570636217062643021885587840030055489865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8363286360496808972702672830175586054596144845483958473344721570636217062643021885587840030055489865 + (384490512999929177870055003031055312115565126564262356412157914786531807666052484775425978560352 : Int) * 3) * (8363286360496808972702672830175586054596144845483958473344721570636217062643021885587840030055489865 : Int) = (2788146610678602920078760998394893073510830513621217086804652681460192219355340014347388769330390307 : Int) * 3 * 8363286360496808972702672830175586054596144845483958473344721570636217062643021885587840030055489865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082F03LogY ^ 2) * q11EdgeS005G019082F03LogH2)) = N3.frac (2788146610678602920078760998394893073510830513621217086804652681460192219355340014347388769330390307) (8363286360496808972702672830175586054596144845483958473344721570636217062643021885587840030055489865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8363286360496808972702672830175586054596144845483958473344721570636217062643021885587840030055489865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8363286360496808972702672830175586054596144845483958473344721570636217062643021885587840030055489865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2788146610678602920078760998394893073510830513621217086804652681460192219355340014347388769330390307 : Int) * 8363286360496808972702672830175586054596144845483958473344721570636217062643021885587840030055489865 = (2788146610678602920078760998394893073510830513621217086804652681460192219355340014347388769330390307 : Int) * 8363286360496808972702672830175586054596144845483958473344721570636217062643021885587840030055489865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082F03LogY ^ 2) * q11EdgeS005G019082F03LogH2)) = q11EdgeS005G019082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F03LogY ^ 2) 1 4 q11EdgeS005G019082F03LogH2 q11EdgeS005G019082F03LogH1 q11EdgeS005G019082F03LogH2_exact hBridge32
theorem q11EdgeS005G019082F03LogH0_exact : hsum (q11EdgeS005G019082F03LogY ^ 2) 0 6 = q11EdgeS005G019082F03LogH0 := by
  have hBridge1 : q11EdgeS005G019082F03LogY = N3.frac (16925359321) (1116436987097) := by simp only [q11EdgeS005G019082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16925359321 : Int) * (16925359321 : Int) * (1246431546158226944487409 : Int) = (286467788144961581041 : Int) * 1116436987097 * 1116436987097 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) = N3.frac (286467788144961581041) (1246431546158226944487409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F03LogY ^ 2) = (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) := pow_two q11EdgeS005G019082F03LogY
  have hBridge8 : (q11EdgeS005G019082F03LogY ^ 2) = N3.frac (286467788144961581041) (1246431546158226944487409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F03LogH0 = N3.frac (10425062663470633153305401120456058197740701112081795098254408662037251761635399657182495907124796972220548074517031160979372) (10424263949278048182607097741233863684612864251707318854497792411480379705168846772529976405630204923968313122971238819609785) := by simp only [q11EdgeS005G019082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F03LogH1 = N3.frac (2788146610678602920078760998394893073510830513621217086804652681460192219355340014347388769330390307) (8363286360496808972702672830175586054596144845483958473344721570636217062643021885587840030055489865) := by simp only [q11EdgeS005G019082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8363286360496808972702672830175586054596144845483958473344721570636217062643021885587840030055489865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10424263949278048182607097741233863684612864251707318854497792411480379705168846772529976405630204923968313122971238819609785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (286467788144961581041 : Int) * (2788146610678602920078760998394893073510830513621217086804652681460192219355340014347388769330390307 : Int) * (10424263949278048182607097741233863684612864251707318854497792411480379705168846772529976405630204923968313122971238819609785 : Int) = (798714192584970698303379222194513127836860374476243756616250556872056466552884652519501494592048252234951545792341369587 : Int) * 1246431546158226944487409 * 8363286360496808972702672830175586054596144845483958473344721570636217062643021885587840030055489865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F03LogY ^ 2) * q11EdgeS005G019082F03LogH1) = N3.frac (798714192584970698303379222194513127836860374476243756616250556872056466552884652519501494592048252234951545792341369587) (10424263949278048182607097741233863684612864251707318854497792411480379705168846772529976405630204923968313122971238819609785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10424263949278048182607097741233863684612864251707318854497792411480379705168846772529976405630204923968313122971238819609785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10424263949278048182607097741233863684612864251707318854497792411480379705168846772529976405630204923968313122971238819609785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10424263949278048182607097741233863684612864251707318854497792411480379705168846772529976405630204923968313122971238819609785 + (798714192584970698303379222194513127836860374476243756616250556872056466552884652519501494592048252234951545792341369587 : Int) * 1) * (10424263949278048182607097741233863684612864251707318854497792411480379705168846772529976405630204923968313122971238819609785 : Int) = (10425062663470633153305401120456058197740701112081795098254408662037251761635399657182495907124796972220548074517031160979372 : Int) * 1 * 10424263949278048182607097741233863684612864251707318854497792411480379705168846772529976405630204923968313122971238819609785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082F03LogY ^ 2) * q11EdgeS005G019082F03LogH1)) = N3.frac (10425062663470633153305401120456058197740701112081795098254408662037251761635399657182495907124796972220548074517031160979372) (10424263949278048182607097741233863684612864251707318854497792411480379705168846772529976405630204923968313122971238819609785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10424263949278048182607097741233863684612864251707318854497792411480379705168846772529976405630204923968313122971238819609785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10424263949278048182607097741233863684612864251707318854497792411480379705168846772529976405630204923968313122971238819609785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10425062663470633153305401120456058197740701112081795098254408662037251761635399657182495907124796972220548074517031160979372 : Int) * 10424263949278048182607097741233863684612864251707318854497792411480379705168846772529976405630204923968313122971238819609785 = (10425062663470633153305401120456058197740701112081795098254408662037251761635399657182495907124796972220548074517031160979372 : Int) * 10424263949278048182607097741233863684612864251707318854497792411480379705168846772529976405630204923968313122971238819609785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082F03LogY ^ 2) * q11EdgeS005G019082F03LogH1)) = q11EdgeS005G019082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F03LogY ^ 2) 0 5 q11EdgeS005G019082F03LogH1 q11EdgeS005G019082F03LogH0 q11EdgeS005G019082F03LogH1_exact hBridge32
theorem q11EdgeS005G019082F03LogP0_exact : (q11EdgeS005G019082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G019082F03LogP0 := by
  have hBridge1 : q11EdgeS005G019082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G019082F03LogP1_exact : (q11EdgeS005G019082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G019082F03LogP1 := by
  have hBridge1 : q11EdgeS005G019082F03LogP1 = N3.frac (286467788144961581041) (1246431546158226944487409) := by simp only [q11EdgeS005G019082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F03LogY = N3.frac (16925359321) (1116436987097) := by simp only [q11EdgeS005G019082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16925359321 : Int) * (16925359321 : Int) * (1246431546158226944487409 : Int) = (286467788144961581041 : Int) * 1116436987097 * 1116436987097 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) = N3.frac (286467788144961581041) (1246431546158226944487409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F03LogY ^ 2) = (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) := pow_two q11EdgeS005G019082F03LogY
  have hBridge10 : (q11EdgeS005G019082F03LogY ^ 2) = N3.frac (286467788144961581041) (1246431546158226944487409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (286467788144961581041 : Int) * (1246431546158226944487409 : Int) = (286467788144961581041 : Int) * 1 * 1246431546158226944487409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F03LogP0 * (q11EdgeS005G019082F03LogY ^ 2)) = N3.frac (286467788144961581041) (1246431546158226944487409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (286467788144961581041 : Int) * 1246431546158226944487409 = (286467788144961581041 : Int) * 1246431546158226944487409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F03LogP0 * (q11EdgeS005G019082F03LogY ^ 2)) = q11EdgeS005G019082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F03LogY ^ 2) 0 q11EdgeS005G019082F03LogP0 q11EdgeS005G019082F03LogP1 q11EdgeS005G019082F03LogP0_exact hBridge19
theorem q11EdgeS005G019082F03LogP2_exact : (q11EdgeS005G019082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G019082F03LogP2 := by
  have hBridge1 : q11EdgeS005G019082F03LogP2 = N3.frac (82063793644666590952609874593906410643681) (1553591599258388226097630520770449609333759533281) := by simp only [q11EdgeS005G019082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F03LogP1 = N3.frac (286467788144961581041) (1246431546158226944487409) := by simp only [q11EdgeS005G019082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F03LogY = N3.frac (16925359321) (1116436987097) := by simp only [q11EdgeS005G019082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16925359321 : Int) * (16925359321 : Int) * (1246431546158226944487409 : Int) = (286467788144961581041 : Int) * 1116436987097 * 1116436987097 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) = N3.frac (286467788144961581041) (1246431546158226944487409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F03LogY ^ 2) = (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) := pow_two q11EdgeS005G019082F03LogY
  have hBridge10 : (q11EdgeS005G019082F03LogY ^ 2) = N3.frac (286467788144961581041) (1246431546158226944487409) := hBridge9.trans hBridge8
  have hInt11 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1553591599258388226097630520770449609333759533281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (286467788144961581041 : Int) * (286467788144961581041 : Int) * (1553591599258388226097630520770449609333759533281 : Int) = (82063793644666590952609874593906410643681 : Int) * 1246431546158226944487409 * 1246431546158226944487409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F03LogP1 * (q11EdgeS005G019082F03LogY ^ 2)) = N3.frac (82063793644666590952609874593906410643681) (1553591599258388226097630520770449609333759533281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1553591599258388226097630520770449609333759533281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1553591599258388226097630520770449609333759533281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (82063793644666590952609874593906410643681 : Int) * 1553591599258388226097630520770449609333759533281 = (82063793644666590952609874593906410643681 : Int) * 1553591599258388226097630520770449609333759533281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F03LogP1 * (q11EdgeS005G019082F03LogY ^ 2)) = q11EdgeS005G019082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F03LogY ^ 2) 1 q11EdgeS005G019082F03LogP1 q11EdgeS005G019082F03LogP2 q11EdgeS005G019082F03LogP1_exact hBridge19
theorem q11EdgeS005G019082F03LogP3_exact : (q11EdgeS005G019082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G019082F03LogP3 := by
  have hBridge1 : q11EdgeS005G019082F03LogP3 = N3.frac (23508633452172193580648200383675721462516363358921388256051921) (1936445579162065341855029120124637487513630686748754003043677323620958929) := by simp only [q11EdgeS005G019082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F03LogP2 = N3.frac (82063793644666590952609874593906410643681) (1553591599258388226097630520770449609333759533281) := by simp only [q11EdgeS005G019082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F03LogY = N3.frac (16925359321) (1116436987097) := by simp only [q11EdgeS005G019082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16925359321 : Int) * (16925359321 : Int) * (1246431546158226944487409 : Int) = (286467788144961581041 : Int) * 1116436987097 * 1116436987097 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) = N3.frac (286467788144961581041) (1246431546158226944487409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F03LogY ^ 2) = (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) := pow_two q11EdgeS005G019082F03LogY
  have hBridge10 : (q11EdgeS005G019082F03LogY ^ 2) = N3.frac (286467788144961581041) (1246431546158226944487409) := hBridge9.trans hBridge8
  have hInt11 : (1553591599258388226097630520770449609333759533281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1936445579162065341855029120124637487513630686748754003043677323620958929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (82063793644666590952609874593906410643681 : Int) * (286467788144961581041 : Int) * (1936445579162065341855029120124637487513630686748754003043677323620958929 : Int) = (23508633452172193580648200383675721462516363358921388256051921 : Int) * 1553591599258388226097630520770449609333759533281 * 1246431546158226944487409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F03LogP2 * (q11EdgeS005G019082F03LogY ^ 2)) = N3.frac (23508633452172193580648200383675721462516363358921388256051921) (1936445579162065341855029120124637487513630686748754003043677323620958929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1936445579162065341855029120124637487513630686748754003043677323620958929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1936445579162065341855029120124637487513630686748754003043677323620958929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23508633452172193580648200383675721462516363358921388256051921 : Int) * 1936445579162065341855029120124637487513630686748754003043677323620958929 = (23508633452172193580648200383675721462516363358921388256051921 : Int) * 1936445579162065341855029120124637487513630686748754003043677323620958929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F03LogP2 * (q11EdgeS005G019082F03LogY ^ 2)) = q11EdgeS005G019082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F03LogY ^ 2) 2 q11EdgeS005G019082F03LogP2 q11EdgeS005G019082F03LogP3 q11EdgeS005G019082F03LogP2_exact hBridge19
theorem q11EdgeS005G019082F03LogP4_exact : (q11EdgeS005G019082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G019082F03LogP4 := by
  have hBridge1 : q11EdgeS005G019082F03LogP4 = N3.frac (6734466227354420763496312607320209305900202915487169010443257216048644204745229761) (2413646857286236355758347137135811271167718570125240540647827293112905357184133300313950946624961) := by simp only [q11EdgeS005G019082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F03LogP3 = N3.frac (23508633452172193580648200383675721462516363358921388256051921) (1936445579162065341855029120124637487513630686748754003043677323620958929) := by simp only [q11EdgeS005G019082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F03LogY = N3.frac (16925359321) (1116436987097) := by simp only [q11EdgeS005G019082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16925359321 : Int) * (16925359321 : Int) * (1246431546158226944487409 : Int) = (286467788144961581041 : Int) * 1116436987097 * 1116436987097 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) = N3.frac (286467788144961581041) (1246431546158226944487409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F03LogY ^ 2) = (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) := pow_two q11EdgeS005G019082F03LogY
  have hBridge10 : (q11EdgeS005G019082F03LogY ^ 2) = N3.frac (286467788144961581041) (1246431546158226944487409) := hBridge9.trans hBridge8
  have hInt11 : (1936445579162065341855029120124637487513630686748754003043677323620958929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2413646857286236355758347137135811271167718570125240540647827293112905357184133300313950946624961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23508633452172193580648200383675721462516363358921388256051921 : Int) * (286467788144961581041 : Int) * (2413646857286236355758347137135811271167718570125240540647827293112905357184133300313950946624961 : Int) = (6734466227354420763496312607320209305900202915487169010443257216048644204745229761 : Int) * 1936445579162065341855029120124637487513630686748754003043677323620958929 * 1246431546158226944487409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F03LogP3 * (q11EdgeS005G019082F03LogY ^ 2)) = N3.frac (6734466227354420763496312607320209305900202915487169010443257216048644204745229761) (2413646857286236355758347137135811271167718570125240540647827293112905357184133300313950946624961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2413646857286236355758347137135811271167718570125240540647827293112905357184133300313950946624961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2413646857286236355758347137135811271167718570125240540647827293112905357184133300313950946624961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6734466227354420763496312607320209305900202915487169010443257216048644204745229761 : Int) * 2413646857286236355758347137135811271167718570125240540647827293112905357184133300313950946624961 = (6734466227354420763496312607320209305900202915487169010443257216048644204745229761 : Int) * 2413646857286236355758347137135811271167718570125240540647827293112905357184133300313950946624961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F03LogP3 * (q11EdgeS005G019082F03LogY ^ 2)) = q11EdgeS005G019082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F03LogY ^ 2) 3 q11EdgeS005G019082F03LogP3 q11EdgeS005G019082F03LogP4 q11EdgeS005G019082F03LogP3_exact hBridge19
theorem q11EdgeS005G019082F03LogP5_exact : (q11EdgeS005G019082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G019082F03LogP5 := by
  have hBridge1 : q11EdgeS005G019082F03LogP5 = N3.frac (1929207644487164879924575215312716782088965009085094873195566518699527211988628655869789288757366561201) (3008445584207228912729321137441230500609773232815965037373100263053500636412365590917742108406985548042803210092709616049) := by simp only [q11EdgeS005G019082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F03LogP4 = N3.frac (6734466227354420763496312607320209305900202915487169010443257216048644204745229761) (2413646857286236355758347137135811271167718570125240540647827293112905357184133300313950946624961) := by simp only [q11EdgeS005G019082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F03LogY = N3.frac (16925359321) (1116436987097) := by simp only [q11EdgeS005G019082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16925359321 : Int) * (16925359321 : Int) * (1246431546158226944487409 : Int) = (286467788144961581041 : Int) * 1116436987097 * 1116436987097 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) = N3.frac (286467788144961581041) (1246431546158226944487409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F03LogY ^ 2) = (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) := pow_two q11EdgeS005G019082F03LogY
  have hBridge10 : (q11EdgeS005G019082F03LogY ^ 2) = N3.frac (286467788144961581041) (1246431546158226944487409) := hBridge9.trans hBridge8
  have hInt11 : (2413646857286236355758347137135811271167718570125240540647827293112905357184133300313950946624961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3008445584207228912729321137441230500609773232815965037373100263053500636412365590917742108406985548042803210092709616049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6734466227354420763496312607320209305900202915487169010443257216048644204745229761 : Int) * (286467788144961581041 : Int) * (3008445584207228912729321137441230500609773232815965037373100263053500636412365590917742108406985548042803210092709616049 : Int) = (1929207644487164879924575215312716782088965009085094873195566518699527211988628655869789288757366561201 : Int) * 2413646857286236355758347137135811271167718570125240540647827293112905357184133300313950946624961 * 1246431546158226944487409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F03LogP4 * (q11EdgeS005G019082F03LogY ^ 2)) = N3.frac (1929207644487164879924575215312716782088965009085094873195566518699527211988628655869789288757366561201) (3008445584207228912729321137441230500609773232815965037373100263053500636412365590917742108406985548042803210092709616049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3008445584207228912729321137441230500609773232815965037373100263053500636412365590917742108406985548042803210092709616049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3008445584207228912729321137441230500609773232815965037373100263053500636412365590917742108406985548042803210092709616049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1929207644487164879924575215312716782088965009085094873195566518699527211988628655869789288757366561201 : Int) * 3008445584207228912729321137441230500609773232815965037373100263053500636412365590917742108406985548042803210092709616049 = (1929207644487164879924575215312716782088965009085094873195566518699527211988628655869789288757366561201 : Int) * 3008445584207228912729321137441230500609773232815965037373100263053500636412365590917742108406985548042803210092709616049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F03LogP4 * (q11EdgeS005G019082F03LogY ^ 2)) = q11EdgeS005G019082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F03LogY ^ 2) 4 q11EdgeS005G019082F03LogP4 q11EdgeS005G019082F03LogP5 q11EdgeS005G019082F03LogP4_exact hBridge19
theorem q11EdgeS005G019082F03LogP6_exact : (q11EdgeS005G019082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G019082F03LogP6 := by
  have hBridge1 : q11EdgeS005G019082F03LogP6 = N3.frac (552655846788589507844521537395773048877558243326677270530776713744626931606557288069506133244739427818211836335282247790241) (3749821481056306670514854772193815836913809161278388507248080763598769624284985677321032277965801783343628274165137202173375550808924125504827041) := by simp only [q11EdgeS005G019082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F03LogP5 = N3.frac (1929207644487164879924575215312716782088965009085094873195566518699527211988628655869789288757366561201) (3008445584207228912729321137441230500609773232815965037373100263053500636412365590917742108406985548042803210092709616049) := by simp only [q11EdgeS005G019082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F03LogY = N3.frac (16925359321) (1116436987097) := by simp only [q11EdgeS005G019082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16925359321 : Int) * (16925359321 : Int) * (1246431546158226944487409 : Int) = (286467788144961581041 : Int) * 1116436987097 * 1116436987097 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) = N3.frac (286467788144961581041) (1246431546158226944487409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F03LogY ^ 2) = (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) := pow_two q11EdgeS005G019082F03LogY
  have hBridge10 : (q11EdgeS005G019082F03LogY ^ 2) = N3.frac (286467788144961581041) (1246431546158226944487409) := hBridge9.trans hBridge8
  have hInt11 : (3008445584207228912729321137441230500609773232815965037373100263053500636412365590917742108406985548042803210092709616049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3749821481056306670514854772193815836913809161278388507248080763598769624284985677321032277965801783343628274165137202173375550808924125504827041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1929207644487164879924575215312716782088965009085094873195566518699527211988628655869789288757366561201 : Int) * (286467788144961581041 : Int) * (3749821481056306670514854772193815836913809161278388507248080763598769624284985677321032277965801783343628274165137202173375550808924125504827041 : Int) = (552655846788589507844521537395773048877558243326677270530776713744626931606557288069506133244739427818211836335282247790241 : Int) * 3008445584207228912729321137441230500609773232815965037373100263053500636412365590917742108406985548042803210092709616049 * 1246431546158226944487409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F03LogP5 * (q11EdgeS005G019082F03LogY ^ 2)) = N3.frac (552655846788589507844521537395773048877558243326677270530776713744626931606557288069506133244739427818211836335282247790241) (3749821481056306670514854772193815836913809161278388507248080763598769624284985677321032277965801783343628274165137202173375550808924125504827041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3749821481056306670514854772193815836913809161278388507248080763598769624284985677321032277965801783343628274165137202173375550808924125504827041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3749821481056306670514854772193815836913809161278388507248080763598769624284985677321032277965801783343628274165137202173375550808924125504827041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (552655846788589507844521537395773048877558243326677270530776713744626931606557288069506133244739427818211836335282247790241 : Int) * 3749821481056306670514854772193815836913809161278388507248080763598769624284985677321032277965801783343628274165137202173375550808924125504827041 = (552655846788589507844521537395773048877558243326677270530776713744626931606557288069506133244739427818211836335282247790241 : Int) * 3749821481056306670514854772193815836913809161278388507248080763598769624284985677321032277965801783343628274165137202173375550808924125504827041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F03LogP5 * (q11EdgeS005G019082F03LogY ^ 2)) = q11EdgeS005G019082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F03LogY ^ 2) 5 q11EdgeS005G019082F03LogP5 q11EdgeS005G019082F03LogP6 q11EdgeS005G019082F03LogP5_exact hBridge19
def q11EdgeS005G019082F03LogPositive : QI := ⟨((3081833629941 : Rat) / 1099511627776), ((3081833629943 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G019082F03LogPositive_exact : logPos q11EdgeS005G019082F03LogArgument q11EdgeS005G019082F03LogK = q11EdgeS005G019082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G019082F03LogArgument q11EdgeS005G019082F03LogK q11EdgeS005G019082F03LogDown q11EdgeS005G019082F03LogUp q11EdgeS005G019082F03LogY q11EdgeS005G019082F03LogH0 q11EdgeS005G019082F03LogP6 q11EdgeS005G019082F03LogPositive
    q11EdgeS005G019082F03LogDown_exact q11EdgeS005G019082F03LogUp_exact q11EdgeS005G019082F03LogY_exact q11EdgeS005G019082F03LogH0_exact q11EdgeS005G019082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F03LogDown = N3.frac (566681173209) (549755813888) := by simp only [q11EdgeS005G019082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082F03LogUp = N3.frac (1133362346419) (1099511627776) := by simp only [q11EdgeS005G019082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082F03LogY = N3.frac (16925359321) (1116436987097) := by simp only [q11EdgeS005G019082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G019082F03LogH0 = N3.frac (10425062663470633153305401120456058197740701112081795098254408662037251761635399657182495907124796972220548074517031160979372) (10424263949278048182607097741233863684612864251707318854497792411480379705168846772529976405630204923968313122971238819609785) := by simp only [q11EdgeS005G019082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082F03LogP6 = N3.frac (552655846788589507844521537395773048877558243326677270530776713744626931606557288069506133244739427818211836335282247790241) (3749821481056306670514854772193815836913809161278388507248080763598769624284985677321032277965801783343628274165137202173375550808924125504827041) := by simp only [q11EdgeS005G019082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (566681173209 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G019082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1116436987097 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1116436987097 ≤ (16925359321 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G019082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10424263949278048182607097741233863684612864251707318854497792411480379705168846772529976405630204923968313122971238819609785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11638033836235858541310664680750528915317589204023576500179416686910905191568252448389419362418283532853877464107496728350795046619944145 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16925359321 : Int) * (10425062663470633153305401120456058197740701112081795098254408662037251761635399657182495907124796972220548074517031160979372 : Int) * (11638033836235858541310664680750528915317589204023576500179416686910905191568252448389419362418283532853877464107496728350795046619944145 : Int) = (176447931523181767051069192813754788388049036708448676380652366477355337953019381791253961699699032744005631420755435933729665368926412 : Int) * 1116436987097 * 10424263949278048182607097741233863684612864251707318854497792411480379705168846772529976405630204923968313122971238819609785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogH0) = N3.frac (176447931523181767051069192813754788388049036708448676380652366477355337953019381791253961699699032744005631420755435933729665368926412) (11638033836235858541310664680750528915317589204023576500179416686910905191568252448389419362418283532853877464107496728350795046619944145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (11638033836235858541310664680750528915317589204023576500179416686910905191568252448389419362418283532853877464107496728350795046619944145 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11638033836235858541310664680750528915317589204023576500179416686910905191568252448389419362418283532853877464107496728350795046619944145 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (176447931523181767051069192813754788388049036708448676380652366477355337953019381791253961699699032744005631420755435933729665368926412 : Int) * (11638033836235858541310664680750528915317589204023576500179416686910905191568252448389419362418283532853877464107496728350795046619944145 : Int) = (352895863046363534102138385627509576776098073416897352761304732954710675906038763582507923399398065488011262841510871867459330737852824 : Int) * 1 * 11638033836235858541310664680750528915317589204023576500179416686910905191568252448389419362418283532853877464107496728350795046619944145 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogH0)) = N3.frac (352895863046363534102138385627509576776098073416897352761304732954710675906038763582507923399398065488011262841510871867459330737852824) (11638033836235858541310664680750528915317589204023576500179416686910905191568252448389419362418283532853877464107496728350795046619944145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3749821481056306670514854772193815836913809161278388507248080763598769624284985677321032277965801783343628274165137202173375550808924125504827041 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4186439396462113280240067947650576045899736614891280621891478634447933470312932092482091118842026362998069909041267661030071560175398091818684595784133689977 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16925359321 : Int) * (552655846788589507844521537395773048877558243326677270530776713744626931606557288069506133244739427818211836335282247790241 : Int) * (4186439396462113280240067947650576045899736614891280621891478634447933470312932092482091118842026362998069909041267661030071560175398091818684595784133689977 : Int) = (9353898787748401343039075221746797438820369001409563188736920269347370250534673900347697728180518448839178397669895873802387162186361 : Int) * 1116436987097 * 3749821481056306670514854772193815836913809161278388507248080763598769624284985677321032277965801783343628274165137202173375550808924125504827041 := by decide +kernel
  have hBridge31 : (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogP6) = N3.frac (9353898787748401343039075221746797438820369001409563188736920269347370250534673900347697728180518448839178397669895873802387162186361) (4186439396462113280240067947650576045899736614891280621891478634447933470312932092482091118842026362998069909041267661030071560175398091818684595784133689977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1116436987097 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (16925359321 : Int) * (16925359321 : Int) * (1246431546158226944487409 : Int) = (286467788144961581041 : Int) * 1116436987097 * 1116436987097 := by decide +kernel
  have hBridge36 : (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) = N3.frac (286467788144961581041) (1246431546158226944487409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G019082F03LogY ^ 2) = (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogY) := pow_two q11EdgeS005G019082F03LogY
  have hBridge38 : (q11EdgeS005G019082F03LogY ^ 2) = N3.frac (286467788144961581041) (1246431546158226944487409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1246431546158226944487409 - (286467788144961581041 : Int) * 1) * (1246431546158226944487409 : Int) = (1246145078370081982906368 : Int) * 1 * 1246431546158226944487409 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G019082F03LogY ^ 2)) = N3.frac (1246145078370081982906368) (1246431546158226944487409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4186439396462113280240067947650576045899736614891280621891478634447933470312932092482091118842026362998069909041267661030071560175398091818684595784133689977 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1246431546158226944487409 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4185477225665165889640437478022226623630565687535773915053525679334070533162454165660506735008105357081981710437384879752723164331020302954520359228202287104 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1246145078370081982906368 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (9353898787748401343039075221746797438820369001409563188736920269347370250534673900347697728180518448839178397669895873802387162186361 : Int) * 1246431546158226944487409 * (4185477225665165889640437478022226623630565687535773915053525679334070533162454165660506735008105357081981710437384879752723164331020302954520359228202287104 : Int) = (9353898787748401343039075221746797438820369001409563188736920269347370250534673900347697728180518448839178397669895873802387162186361 : Int) * 4186439396462113280240067947650576045899736614891280621891478634447933470312932092482091118842026362998069909041267661030071560175398091818684595784133689977 * (1246145078370081982906368 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogP6) / ((1 : Rat) - (q11EdgeS005G019082F03LogY ^ 2))) = N3.frac (9353898787748401343039075221746797438820369001409563188736920269347370250534673900347697728180518448839178397669895873802387162186361) (4185477225665165889640437478022226623630565687535773915053525679334070533162454165660506735008105357081981710437384879752723164331020302954520359228202287104) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4185477225665165889640437478022226623630565687535773915053525679334070533162454165660506735008105357081981710437384879752723164331020302954520359228202287104 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2092738612832582944820218739011113311815282843767886957526762839667035266581227082830253367504052678540990855218692439876361582165510151477260179614101143552 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (9353898787748401343039075221746797438820369001409563188736920269347370250534673900347697728180518448839178397669895873802387162186361 : Int) * (2092738612832582944820218739011113311815282843767886957526762839667035266581227082830253367504052678540990855218692439876361582165510151477260179614101143552 : Int) = (9353898787748401343039075221746797438820369001409563188736920269347370250534673900347697728180518448839178397669895873802387162186361 : Int) * 1 * 4185477225665165889640437478022226623630565687535773915053525679334070533162454165660506735008105357081981710437384879752723164331020302954520359228202287104 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogP6) / ((1 : Rat) - (q11EdgeS005G019082F03LogY ^ 2)))) = N3.frac (9353898787748401343039075221746797438820369001409563188736920269347370250534673900347697728180518448839178397669895873802387162186361) (2092738612832582944820218739011113311815282843767886957526762839667035266581227082830253367504052678540990855218692439876361582165510151477260179614101143552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G019082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G019082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G019082F03LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G019082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1133362346419 : Int) * 549755813888 - (566681173209 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G019082F03LogUp - q11EdgeS005G019082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1133362346418 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (566681173209 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1133362346418 : Int) = (1 : Int) * 1099511627776 * (566681173209 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G019082F03LogUp - q11EdgeS005G019082F03LogDown) / q11EdgeS005G019082F03LogDown) = N3.frac (1) (1133362346418) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11638033836235858541310664680750528915317589204023576500179416686910905191568252448389419362418283532853877464107496728350795046619944145 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2092738612832582944820218739011113311815282843767886957526762839667035266581227082830253367504052678540990855218692439876361582165510151477260179614101143552 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (805704365940544433755784214519278625048883894850636478647803693271808577633772426889647546489060281238281479259196589352399209133721408318745169151428940267520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((352895863046363534102138385627509576776098073416897352761304732954710675906038763582507923399398065488011262841510871867459330737852824 : Int) * 2092738612832582944820218739011113311815282843767886957526762839667035266581227082830253367504052678540990855218692439876361582165510151477260179614101143552 - (9353898787748401343039075221746797438820369001409563188736920269347370250534673900347697728180518448839178397669895873802387162186361 : Int) * 11638033836235858541310664680750528915317589204023576500179416686910905191568252448389419362418283532853877464107496728350795046619944145) * (805704365940544433755784214519278625048883894850636478647803693271808577633772426889647546489060281238281479259196589352399209133721408318745169151428940267520 : Int) = (24431080161799355809758464899813238441360360202454262121576884437756699207049096679591277536631845392976747158427300404401096970680303826345460870521633605639 : Int) * 11638033836235858541310664680750528915317589204023576500179416686910905191568252448389419362418283532853877464107496728350795046619944145 * 2092738612832582944820218739011113311815282843767886957526762839667035266581227082830253367504052678540990855218692439876361582165510151477260179614101143552 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogP6) / ((1 : Rat) - (q11EdgeS005G019082F03LogY ^ 2))))) = N3.frac (24431080161799355809758464899813238441360360202454262121576884437756699207049096679591277536631845392976747158427300404401096970680303826345460870521633605639) (805704365940544433755784214519278625048883894850636478647803693271808577633772426889647546489060281238281479259196589352399209133721408318745169151428940267520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G019082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (805704365940544433755784214519278625048883894850636478647803693271808577633772426889647546489060281238281479259196589352399209133721408318745169151428940267520 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (76837956041387980819300099803855764870537175641120574822216386153393609774949305237736467980295208095386646200103434500923081315395489532351033129828352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((24431080161799355809758464899813238441360360202454262121576884437756699207049096679591277536631845392976747158427300404401096970680303826345460870521633605639 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 805704365940544433755784214519278625048883894850636478647803693271808577633772426889647546489060281238281479259196589352399209133721408318745169151428940267520) * (76837956041387980819300099803855764870537175641120574822216386153393609774949305237736467980295208095386646200103434500923081315395489532351033129828352000000000000000000000 : Int) = (215369979727545410675111466366701505893605460177757408585699958927234656023018234144802305111181527126868306491043851045785947592048483218399370904267552497825838042978247511 : Int) * 805704365940544433755784214519278625048883894850636478647803693271808577633772426889647546489060281238281479259196589352399209133721408318745169151428940267520 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogP6) / ((1 : Rat) - (q11EdgeS005G019082F03LogY ^ 2))))) + ((q11EdgeS005G019082F03LogK : Rat) * L2.lo)) = N3.frac (215369979727545410675111466366701505893605460177757408585699958927234656023018234144802305111181527126868306491043851045785947592048483218399370904267552497825838042978247511) (76837956041387980819300099803855764870537175641120574822216386153393609774949305237736467980295208095386646200103434500923081315395489532351033129828352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11638033836235858541310664680750528915317589204023576500179416686910905191568252448389419362418283532853877464107496728350795046619944145 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (2092738612832582944820218739011113311815282843767886957526762839667035266581227082830253367504052678540990855218692439876361582165510151477260179614101143552 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (268568121980181477918594738173092875016294631616878826215934564423936192544590808963215848829686760412760493086398863117466403044573802772915056383809646755840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((352895863046363534102138385627509576776098073416897352761304732954710675906038763582507923399398065488011262841510871867459330737852824 : Int) * 2092738612832582944820218739011113311815282843767886957526762839667035266581227082830253367504052678540990855218692439876361582165510151477260179614101143552 + (9353898787748401343039075221746797438820369001409563188736920269347370250534673900347697728180518448839178397669895873802387162186361 : Int) * 11638033836235858541310664680750528915317589204023576500179416686910905191568252448389419362418283532853877464107496728350795046619944145) * (268568121980181477918594738173092875016294631616878826215934564423936192544590808963215848829686760412760493086398863117466403044573802772915056383809646755840 : Int) = (8143693387266451936588555800626601570131500096791669051868258707295928190234808036066225003908252363960004961892666467868901046015503215389429569545505701203 : Int) * 11638033836235858541310664680750528915317589204023576500179416686910905191568252448389419362418283532853877464107496728350795046619944145 * 2092738612832582944820218739011113311815282843767886957526762839667035266581227082830253367504052678540990855218692439876361582165510151477260179614101143552 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogP6) / ((1 : Rat) - (q11EdgeS005G019082F03LogY ^ 2))))) = N3.frac (8143693387266451936588555800626601570131500096791669051868258707295928190234808036066225003908252363960004961892666467868901046015503215389429569545505701203) (268568121980181477918594738173092875016294631616878826215934564423936192544590808963215848829686760412760493086398863117466403044573802772915056383809646755840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (268568121980181477918594738173092875016294631616878826215934564423936192544590808963215848829686760412760493086398863117466403044573802772915056383809646755840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1133362346418 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (805704365940544433755784214519278625048883894850636478647803693271808577633772426889647546489060281238281479259196589352399209133721408318745169151428940267520 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((8143693387266451936588555800626601570131500096791669051868258707295928190234808036066225003908252363960004961892666467868901046015503215389429569545505701203 : Int) * 1133362346418 + (1 : Int) * 268568121980181477918594738173092875016294631616878826215934564423936192544590808963215848829686760412760493086398863117466403044573802772915056383809646755840) * (805704365940544433755784214519278625048883894850636478647803693271808577633772426889647546489060281238281479259196589352399209133721408318745169151428940267520 : Int) = (24431080162510253227954103770625213702818973924877995942589223164465202992786401125991276031709887531474904830510891780568596290426152821149002741619581024249 : Int) * 268568121980181477918594738173092875016294631616878826215934564423936192544590808963215848829686760412760493086398863117466403044573802772915056383809646755840 * 1133362346418 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogP6) / ((1 : Rat) - (q11EdgeS005G019082F03LogY ^ 2))))) + ((q11EdgeS005G019082F03LogUp - q11EdgeS005G019082F03LogDown) / q11EdgeS005G019082F03LogDown)) = N3.frac (24431080162510253227954103770625213702818973924877995942589223164465202992786401125991276031709887531474904830510891780568596290426152821149002741619581024249) (805704365940544433755784214519278625048883894850636478647803693271808577633772426889647546489060281238281479259196589352399209133721408318745169151428940267520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G019082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (805704365940544433755784214519278625048883894850636478647803693271808577633772426889647546489060281238281479259196589352399209133721408318745169151428940267520 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (76837956041387980819300099803855764870537175641120574822216386153393609774949305237736467980295208095386646200103434500923081315395489532351033129828352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((24431080162510253227954103770625213702818973924877995942589223164465202992786401125991276031709887531474904830510891780568596290426152821149002741619581024249 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 805704365940544433755784214519278625048883894850636478647803693271808577633772426889647546489060281238281479259196589352399209133721408318745169151428940267520) * (76837956041387980819300099803855764870537175641120574822216386153393609774949305237736467980295208095386646200103434500923081315395489532351033129828352000000000000000000000 : Int) = (215369979727613207136352087583911717933217443532373654649047572672553168911004276093071885266135782406986938603359966663644893938024610399663593879772697861813282031454592169 : Int) * 805704365940544433755784214519278625048883894850636478647803693271808577633772426889647546489060281238281479259196589352399209133721408318745169151428940267520 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogP6) / ((1 : Rat) - (q11EdgeS005G019082F03LogY ^ 2))))) + ((q11EdgeS005G019082F03LogUp - q11EdgeS005G019082F03LogDown) / q11EdgeS005G019082F03LogDown)) + ((q11EdgeS005G019082F03LogK : Rat) * L2.hi)) = N3.frac (215369979727613207136352087583911717933217443532373654649047572672553168911004276093071885266135782406986938603359966663644893938024610399663593879772697861813282031454592169) (76837956041387980819300099803855764870537175641120574822216386153393609774949305237736467980295208095386646200103434500923081315395489532351033129828352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (76837956041387980819300099803855764870537175641120574822216386153393609774949305237736467980295208095386646200103434500923081315395489532351033129828352000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3081833629941 : Int) * 76837956041387980819300099803855764870537175641120574822216386153393609774949305237736467980295208095386646200103434500923081315395489532351033129828352000000000000000000000 ≤ (215369979727545410675111466366701505893605460177757408585699958927234656023018234144802305111181527126868306491043851045785947592048483218399370904267552497825838042978247511 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (215369979727545410675111466366701505893605460177757408585699958927234656023018234144802305111181527126868306491043851045785947592048483218399370904267552497825838042978247511 : Int) * 1099511627776 < ((3081833629941 : Int)+1) * 76837956041387980819300099803855764870537175641120574822216386153393609774949305237736467980295208095386646200103434500923081315395489532351033129828352000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogP6) / ((1 : Rat) - (q11EdgeS005G019082F03LogY ^ 2))))) + ((q11EdgeS005G019082F03LogK : Rat) * L2.lo))) = N3.frac (3081833629941) 1099511627776 := root129_rdn_cert (3081833629941 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (76837956041387980819300099803855764870537175641120574822216386153393609774949305237736467980295208095386646200103434500923081315395489532351033129828352000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3081833629943 : Int)-1) * 76837956041387980819300099803855764870537175641120574822216386153393609774949305237736467980295208095386646200103434500923081315395489532351033129828352000000000000000000000 < (215369979727613207136352087583911717933217443532373654649047572672553168911004276093071885266135782406986938603359966663644893938024610399663593879772697861813282031454592169 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (215369979727613207136352087583911717933217443532373654649047572672553168911004276093071885266135782406986938603359966663644893938024610399663593879772697861813282031454592169 : Int) * 1099511627776 ≤ (3081833629943 : Int) * 76837956041387980819300099803855764870537175641120574822216386153393609774949305237736467980295208095386646200103434500923081315395489532351033129828352000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogP6) / ((1 : Rat) - (q11EdgeS005G019082F03LogY ^ 2))))) + ((q11EdgeS005G019082F03LogUp - q11EdgeS005G019082F03LogDown) / q11EdgeS005G019082F03LogDown)) + ((q11EdgeS005G019082F03LogK : Rat) * L2.hi))) = N3.frac (3081833629943) 1099511627776 := root129_rup_cert (3081833629943 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G019082F03LogPositive.lo = N3.frac (3081833629941) (1099511627776) := by simp only [q11EdgeS005G019082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G019082F03LogPositive.hi = N3.frac (3081833629943) (1099511627776) := by simp only [q11EdgeS005G019082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3081833629941 : Int) * 1099511627776 = (3081833629941 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogP6) / ((1 : Rat) - (q11EdgeS005G019082F03LogY ^ 2))))) + ((q11EdgeS005G019082F03LogK : Rat) * L2.lo))) = q11EdgeS005G019082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3081833629943 : Int) * 1099511627776 = (3081833629943 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082F03LogY * q11EdgeS005G019082F03LogP6) / ((1 : Rat) - (q11EdgeS005G019082F03LogY ^ 2))))) + ((q11EdgeS005G019082F03LogUp - q11EdgeS005G019082F03LogDown) / q11EdgeS005G019082F03LogDown)) + ((q11EdgeS005G019082F03LogK : Rat) * L2.hi))) = q11EdgeS005G019082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G019082F03LogValue : QI := ⟨((3081833629941 : Rat) / 1099511627776), ((3081833629943 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G019082F03LogValue_exact : logI q11EdgeS005G019082F03LogArgument = q11EdgeS005G019082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G019082F03LogArgument q11EdgeS005G019082F03LogK q11EdgeS005G019082F03LogPositive q11EdgeS005G019082F03LogValue q11EdgeS005G019082F03LogK_exact q11EdgeS005G019082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F03LogArgument = N3.frac (1862167044801760639477502907652836518743641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 112909296235436908513360843341366025000000 < (1862167044801760639477502907652836518743641 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G019082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082F03LogPositive.lo = N3.frac (3081833629941) (1099511627776) := by simp only [q11EdgeS005G019082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G019082F03LogPositive.hi = N3.frac (3081833629943) (1099511627776) := by simp only [q11EdgeS005G019082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G019082F03LogValue.lo = N3.frac (3081833629941) (1099511627776) := by simp only [q11EdgeS005G019082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G019082F03LogValue.hi = N3.frac (3081833629943) (1099511627776) := by simp only [q11EdgeS005G019082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3081833629941 : Int) * 1099511627776 = (3081833629941 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082F03LogPositive.lo = q11EdgeS005G019082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3081833629943 : Int) * 1099511627776 = (3081833629943 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G019082F03LogPositive.hi = q11EdgeS005G019082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G019082F03AtanMagnitude : Rat := ((441777817469313535543 : Rat) / 108350401081250000000)
def q11EdgeS005G019082F03AtanReduced : Rat := ((108350401081250000000 : Rat) / 441777817469313535543)
def q11EdgeS005G019082F03AtanRatio : Rat := ((-8376213144313535543 : Rat) / 1875461670958504142172)
def q11EdgeS005G019082F03AtanDown : Rat := ((-2455327105 : Rat) / 549755813888)
def q11EdgeS005G019082F03AtanUp : Rat := ((-4910654209 : Rat) / 1099511627776)
def q11EdgeS005G019082F03AtanIndex : Nat := 1
theorem q11EdgeS005G019082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G019082F03AtanArgument = q11EdgeS005G019082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G019082F03AtanArgument = N3.frac (441777817469313535543) (108350401081250000000) := by simp only [q11EdgeS005G019082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 108350401081250000000 ≤ (441777817469313535543 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G019082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082F03AtanMagnitude = N3.frac (441777817469313535543) (108350401081250000000) := by simp only [q11EdgeS005G019082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (441777817469313535543 : Int) * 108350401081250000000 = (441777817469313535543 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082F03AtanArgument = q11EdgeS005G019082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G019082F03AtanMagnitude = q11EdgeS005G019082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G019082F03AtanMagnitude = N3.frac (441777817469313535543) (108350401081250000000) := by simp only [q11EdgeS005G019082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 108350401081250000000 < (441777817469313535543 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G019082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (441777817469313535543 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (441777817469313535543 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 108350401081250000000 * (441777817469313535543 : Int) = (108350401081250000000 : Int) * 1 * (441777817469313535543 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G019082F03AtanMagnitude) = N3.frac (108350401081250000000) (441777817469313535543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G019082F03AtanReduced = N3.frac (108350401081250000000) (441777817469313535543) := by simp only [q11EdgeS005G019082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (441777817469313535543 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (441777817469313535543 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (108350401081250000000 : Int) * 441777817469313535543 = (108350401081250000000 : Int) * 441777817469313535543 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G019082F03AtanMagnitude) = q11EdgeS005G019082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G019082F03AtanIndex_exact : atIdx q11EdgeS005G019082F03AtanReduced = q11EdgeS005G019082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G019082F03AtanReduced = N3.frac (108350401081250000000) (441777817469313535543) := by simp only [q11EdgeS005G019082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (441777817469313535543 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 441777817469313535543 ≤ (108350401081250000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (441777817469313535543 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (108350401081250000000 : Int) * 8 < (3 : Int) * 441777817469313535543 := by decide +kernel
  have hBridge25 : q11EdgeS005G019082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G019082F03AtanIndex]
theorem q11EdgeS005G019082F03AtanRatio_exact : (q11EdgeS005G019082F03AtanReduced - (q11EdgeS005G019082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G019082F03AtanReduced * ((q11EdgeS005G019082F03AtanIndex : Rat) / 4)) = q11EdgeS005G019082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G019082F03AtanReduced = N3.frac (108350401081250000000) (441777817469313535543) := by simp only [q11EdgeS005G019082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G019082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G019082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G019082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G019082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (441777817469313535543 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1767111269877254142172 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((108350401081250000000 : Int) * 4 - (1 : Int) * 441777817469313535543) * (1767111269877254142172 : Int) = (-8376213144313535543 : Int) * 441777817469313535543 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G019082F03AtanReduced - ((q11EdgeS005G019082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-8376213144313535543) (1767111269877254142172) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (441777817469313535543 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (441777817469313535543 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (108350401081250000000 : Int) * (1 : Int) * (441777817469313535543 : Int) = (27087600270312500000 : Int) * 441777817469313535543 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082F03AtanReduced * ((q11EdgeS005G019082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (27087600270312500000) (441777817469313535543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (441777817469313535543 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (441777817469313535543 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 441777817469313535543 + (27087600270312500000 : Int) * 1) * (441777817469313535543 : Int) = (468865417739626035543 : Int) * 1 * 441777817469313535543 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G019082F03AtanReduced * ((q11EdgeS005G019082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (468865417739626035543) (441777817469313535543) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1767111269877254142172 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (441777817469313535543 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1875461670958504142172 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (468865417739626035543 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-8376213144313535543 : Int) * 441777817469313535543 * (1875461670958504142172 : Int) = (-8376213144313535543 : Int) * 1767111269877254142172 * (468865417739626035543 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G019082F03AtanReduced - ((q11EdgeS005G019082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082F03AtanReduced * ((q11EdgeS005G019082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-8376213144313535543) (1875461670958504142172) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G019082F03AtanRatio = N3.frac (-8376213144313535543) (1875461670958504142172) := by simp only [q11EdgeS005G019082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1875461670958504142172 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1875461670958504142172 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-8376213144313535543 : Int) * 1875461670958504142172 = (-8376213144313535543 : Int) * 1875461670958504142172 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G019082F03AtanReduced - ((q11EdgeS005G019082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082F03AtanReduced * ((q11EdgeS005G019082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G019082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G019082F03AtanDown_exact : rdn q11EdgeS005G019082F03AtanRatio = q11EdgeS005G019082F03AtanDown := by
  have hBridge1 : q11EdgeS005G019082F03AtanRatio = N3.frac (-8376213144313535543) (1875461670958504142172) := by simp only [q11EdgeS005G019082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1875461670958504142172 : Nat) := by decide +kernel
  have hInt3 : (-4910654210 : Int) * 1875461670958504142172 ≤ (-8376213144313535543 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-8376213144313535543 : Int) * 1099511627776 < ((-4910654210 : Int)+1) * 1875461670958504142172 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G019082F03AtanRatio) = N3.frac (-4910654210) 1099511627776 := root129_rdn_cert (-4910654210 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082F03AtanDown = N3.frac (-2455327105) (549755813888) := by simp only [q11EdgeS005G019082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-4910654210 : Int) * 549755813888 = (-2455327105 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G019082F03AtanRatio) = q11EdgeS005G019082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G019082F03AtanUp_exact : rup q11EdgeS005G019082F03AtanRatio = q11EdgeS005G019082F03AtanUp := by
  have hBridge1 : q11EdgeS005G019082F03AtanRatio = N3.frac (-8376213144313535543) (1875461670958504142172) := by simp only [q11EdgeS005G019082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1875461670958504142172 : Nat) := by decide +kernel
  have hInt3 : ((-4910654209 : Int)-1) * 1875461670958504142172 < (-8376213144313535543 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-8376213144313535543 : Int) * 1099511627776 ≤ (-4910654209 : Int) * 1875461670958504142172 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G019082F03AtanRatio) = N3.frac (-4910654209) 1099511627776 := root129_rup_cert (-4910654209 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082F03AtanUp = N3.frac (-4910654209) (1099511627776) := by simp only [q11EdgeS005G019082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-4910654209 : Int) * 1099511627776 = (-4910654209 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G019082F03AtanRatio) = q11EdgeS005G019082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G019082F03AtanH0 : Rat := ((22695404667670588857238368827781747308243382076435232817475008276724311949928725544471756592014145184268036777083535941 : Rat) / (9 * 2 ^ 390))
def q11EdgeS005G019082F03AtanH1 : Rat := ((25030798503266633560793274888620657547040212159477924503463934581795646510909821275253428202683 : Rat) / (9 * 2 ^ 312))
def q11EdgeS005G019082F03AtanH2 : Rat := ((248459328463969488622301226982918086475067823390749225041851729825576281 : Rat) / (45 * 2 ^ 234))
def q11EdgeS005G019082F03AtanH3 : Rat := ((822081916912952339561333726990184596280474520349 : Rat) / (63 * 2 ^ 156))
def q11EdgeS005G019082F03AtanH4 : Rat := ((302226522387227027392069 : Rat) / (9 * 2 ^ 78))
def q11EdgeS005G019082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082F03AtanP1 : Rat := ((6028631192547681025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G019082F03AtanP2 : Rat := ((36344394055758874685463018105145050625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G019082F03AtanP3 : Rat := ((219106947678792474149063467551719126237713494099976890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G019082F03AtanP4 : Rat := ((1320914979280281024239240111074218880358444948860403969406054170933812890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G019082F03AtanP5 : Rat := ((7963309246792575963044469077642977438418479406783741720679890516411660549456115226095712890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G019082F03AtanP6 : Rat := ((48007854521117102775514661530388480570026214568471028916211251033301550835883112458864935489444566159043212890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G019082F03AtanH6_exact : hsum (-q11EdgeS005G019082F03AtanDown ^ 2) 6 0 = q11EdgeS005G019082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G019082F03AtanDown = N3.frac (-2455327105) (549755813888) := by simp only [q11EdgeS005G019082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2455327105 : Int) * (-2455327105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6028631192547681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F03AtanDown ^ 2) = (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) := pow_two q11EdgeS005G019082F03AtanDown
  have hBridge8 : (q11EdgeS005G019082F03AtanDown ^ 2) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F03AtanDown ^ 2)) = N3.frac (-6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G019082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G019082F03AtanH5_exact : hsum (-q11EdgeS005G019082F03AtanDown ^ 2) 5 1 = q11EdgeS005G019082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G019082F03AtanDown = N3.frac (-2455327105) (549755813888) := by simp only [q11EdgeS005G019082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2455327105 : Int) * (-2455327105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6028631192547681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F03AtanDown ^ 2) = (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) := pow_two q11EdgeS005G019082F03AtanDown
  have hBridge8 : (q11EdgeS005G019082F03AtanDown ^ 2) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F03AtanDown ^ 2)) = N3.frac (-6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6028631192547681025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F03AtanDown ^ 2)) * q11EdgeS005G019082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082F03AtanDown ^ 2)) * q11EdgeS005G019082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082F03AtanDown ^ 2)) * q11EdgeS005G019082F03AtanH6)) = q11EdgeS005G019082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F03AtanDown ^ 2) 5 0 q11EdgeS005G019082F03AtanH6 q11EdgeS005G019082F03AtanH5 q11EdgeS005G019082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f0f9f48a743b09ee : q11EdgeS005G019082F03AtanH4 = N3.frac (302226522387227027392069) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G019082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F03AtanH4_exact : hsum (-q11EdgeS005G019082F03AtanDown ^ 2) 4 2 = q11EdgeS005G019082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G019082F03AtanDown = N3.frac (-2455327105) (549755813888) := by simp only [q11EdgeS005G019082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2455327105 : Int) * (-2455327105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6028631192547681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F03AtanDown ^ 2) = (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) := pow_two q11EdgeS005G019082F03AtanDown
  have hBridge8 : (q11EdgeS005G019082F03AtanDown ^ 2) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F03AtanDown ^ 2)) = N3.frac (-6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F03AtanH4 = N3.frac (302226522387227027392069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f0f9f48a743b09ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-6028631192547681025 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-548057381140698275 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F03AtanDown ^ 2)) * q11EdgeS005G019082F03AtanH5) = N3.frac (-548057381140698275) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-548057381140698275 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302226522387227027392069 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082F03AtanDown ^ 2)) * q11EdgeS005G019082F03AtanH5)) = N3.frac (302226522387227027392069) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302226522387227027392069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302226522387227027392069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082F03AtanDown ^ 2)) * q11EdgeS005G019082F03AtanH5)) = q11EdgeS005G019082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F03AtanDown ^ 2) 4 1 q11EdgeS005G019082F03AtanH5 q11EdgeS005G019082F03AtanH4 q11EdgeS005G019082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6bd2e4c64bfea2ee : q11EdgeS005G019082F03AtanH3 = N3.frac (822081916912952339561333726990184596280474520349) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G019082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F03AtanH3_exact : hsum (-q11EdgeS005G019082F03AtanDown ^ 2) 3 3 = q11EdgeS005G019082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G019082F03AtanDown = N3.frac (-2455327105) (549755813888) := by simp only [q11EdgeS005G019082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2455327105 : Int) * (-2455327105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6028631192547681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F03AtanDown ^ 2) = (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) := pow_two q11EdgeS005G019082F03AtanDown
  have hBridge8 : (q11EdgeS005G019082F03AtanDown ^ 2) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F03AtanDown ^ 2)) = N3.frac (-6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F03AtanH3 = N3.frac (822081916912952339561333726990184596280474520349) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6bd2e4c64bfea2ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F03AtanH4 = N3.frac (302226522387227027392069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f0f9f48a743b09ee
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-6028631192547681025 : Int) * (302226522387227027392069 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-1822012240078846891284487532086039426790725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F03AtanDown ^ 2)) * q11EdgeS005G019082F03AtanH4) = N3.frac (-1822012240078846891284487532086039426790725) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-1822012240078846891284487532086039426790725 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (822081916912952339561333726990184596280474520349 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082F03AtanDown ^ 2)) * q11EdgeS005G019082F03AtanH4)) = N3.frac (822081916912952339561333726990184596280474520349) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (822081916912952339561333726990184596280474520349 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (822081916912952339561333726990184596280474520349 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082F03AtanDown ^ 2)) * q11EdgeS005G019082F03AtanH4)) = q11EdgeS005G019082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F03AtanDown ^ 2) 3 2 q11EdgeS005G019082F03AtanH4 q11EdgeS005G019082F03AtanH3 q11EdgeS005G019082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8eceeb758050eda1 : q11EdgeS005G019082F03AtanH2 = N3.frac (248459328463969488622301226982918086475067823390749225041851729825576281) (((45 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G019082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F03AtanH2_exact : hsum (-q11EdgeS005G019082F03AtanDown ^ 2) 2 4 = q11EdgeS005G019082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G019082F03AtanDown = N3.frac (-2455327105) (549755813888) := by simp only [q11EdgeS005G019082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2455327105 : Int) * (-2455327105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6028631192547681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F03AtanDown ^ 2) = (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) := pow_two q11EdgeS005G019082F03AtanDown
  have hBridge8 : (q11EdgeS005G019082F03AtanDown ^ 2) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F03AtanDown ^ 2)) = N3.frac (-6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F03AtanH2 = N3.frac (248459328463969488622301226982918086475067823390749225041851729825576281) (((45 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8eceeb758050eda1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F03AtanH3 = N3.frac (822081916912952339561333726990184596280474520349) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6bd2e4c64bfea2ee
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-6028631192547681025 : Int) * (822081916912952339561333726990184596280474520349 : Int) * (((9 * 2 ^ 234 : Nat) : Int) : Int) = (-708004098161545069996811810965962634419921476938188799828446239675 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F03AtanDown ^ 2)) * q11EdgeS005G019082F03AtanH3) = N3.frac (-708004098161545069996811810965962634419921476938188799828446239675) (((9 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 234 : Nat) : Int) + (-708004098161545069996811810965962634419921476938188799828446239675 : Int) * 5) * (((45 * 2 ^ 234 : Nat) : Int) : Int) = (248459328463969488622301226982918086475067823390749225041851729825576281 : Int) * 5 * ((9 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082F03AtanDown ^ 2)) * q11EdgeS005G019082F03AtanH3)) = N3.frac (248459328463969488622301226982918086475067823390749225041851729825576281) (((45 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (248459328463969488622301226982918086475067823390749225041851729825576281 : Int) * ((45 * 2 ^ 234 : Nat) : Int) = (248459328463969488622301226982918086475067823390749225041851729825576281 : Int) * ((45 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082F03AtanDown ^ 2)) * q11EdgeS005G019082F03AtanH3)) = q11EdgeS005G019082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F03AtanDown ^ 2) 2 3 q11EdgeS005G019082F03AtanH3 q11EdgeS005G019082F03AtanH2 q11EdgeS005G019082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e289c37cee6d88f4 : q11EdgeS005G019082F03AtanH1 = N3.frac (25030798503266633560793274888620657547040212159477924503463934581795646510909821275253428202683) (((9 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G019082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F03AtanH1_exact : hsum (-q11EdgeS005G019082F03AtanDown ^ 2) 1 5 = q11EdgeS005G019082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G019082F03AtanDown = N3.frac (-2455327105) (549755813888) := by simp only [q11EdgeS005G019082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2455327105 : Int) * (-2455327105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6028631192547681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F03AtanDown ^ 2) = (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) := pow_two q11EdgeS005G019082F03AtanDown
  have hBridge8 : (q11EdgeS005G019082F03AtanDown ^ 2) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F03AtanDown ^ 2)) = N3.frac (-6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F03AtanH1 = N3.frac (25030798503266633560793274888620657547040212159477924503463934581795646510909821275253428202683) (((9 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e289c37cee6d88f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F03AtanH2 = N3.frac (248459328463969488622301226982918086475067823390749225041851729825576281) (((45 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8eceeb758050eda1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((9 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-6028631192547681025 : Int) * (248459328463969488622301226982918086475067823390749225041851729825576281 : Int) * (((9 * 2 ^ 312 : Nat) : Int) : Int) = (-299573931531467273385730553781295960231461889100144352959259870990900582060170328158753605 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((45 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F03AtanDown ^ 2)) * q11EdgeS005G019082F03AtanH2) = N3.frac (-299573931531467273385730553781295960231461889100144352959259870990900582060170328158753605) (((9 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((9 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 312 : Nat) : Int) + (-299573931531467273385730553781295960231461889100144352959259870990900582060170328158753605 : Int) * 3) * (((9 * 2 ^ 312 : Nat) : Int) : Int) = (25030798503266633560793274888620657547040212159477924503463934581795646510909821275253428202683 : Int) * 3 * ((9 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082F03AtanDown ^ 2)) * q11EdgeS005G019082F03AtanH2)) = N3.frac (25030798503266633560793274888620657547040212159477924503463934581795646510909821275253428202683) (((9 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (25030798503266633560793274888620657547040212159477924503463934581795646510909821275253428202683 : Int) * ((9 * 2 ^ 312 : Nat) : Int) = (25030798503266633560793274888620657547040212159477924503463934581795646510909821275253428202683 : Int) * ((9 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082F03AtanDown ^ 2)) * q11EdgeS005G019082F03AtanH2)) = q11EdgeS005G019082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F03AtanDown ^ 2) 1 4 q11EdgeS005G019082F03AtanH2 q11EdgeS005G019082F03AtanH1 q11EdgeS005G019082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2581ec4d1f6ddcb1 : q11EdgeS005G019082F03AtanH0 = N3.frac (22695404667670588857238368827781747308243382076435232817475008276724311949928725544471756592014145184268036777083535941) (((9 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G019082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F03AtanH0_exact : hsum (-q11EdgeS005G019082F03AtanDown ^ 2) 0 6 = q11EdgeS005G019082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G019082F03AtanDown = N3.frac (-2455327105) (549755813888) := by simp only [q11EdgeS005G019082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2455327105 : Int) * (-2455327105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6028631192547681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F03AtanDown ^ 2) = (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) := pow_two q11EdgeS005G019082F03AtanDown
  have hBridge8 : (q11EdgeS005G019082F03AtanDown ^ 2) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F03AtanDown ^ 2)) = N3.frac (-6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F03AtanH0 = N3.frac (22695404667670588857238368827781747308243382076435232817475008276724311949928725544471756592014145184268036777083535941) (((9 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2581ec4d1f6ddcb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F03AtanH1 = N3.frac (25030798503266633560793274888620657547040212159477924503463934581795646510909821275253428202683) (((9 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e289c37cee6d88f4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-6028631192547681025 : Int) * (25030798503266633560793274888620657547040212159477924503463934581795646510909821275253428202683 : Int) * (((9 * 2 ^ 390 : Nat) : Int) : Int) = (-150901452631169034358269900974243482547743352864463263208724121223790453667767702860770799566224836580945333190075 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F03AtanDown ^ 2)) * q11EdgeS005G019082F03AtanH1) = N3.frac (-150901452631169034358269900974243482547743352864463263208724121223790453667767702860770799566224836580945333190075) (((9 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((9 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 390 : Nat) : Int) + (-150901452631169034358269900974243482547743352864463263208724121223790453667767702860770799566224836580945333190075 : Int) * 1) * (((9 * 2 ^ 390 : Nat) : Int) : Int) = (22695404667670588857238368827781747308243382076435232817475008276724311949928725544471756592014145184268036777083535941 : Int) * 1 * ((9 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082F03AtanDown ^ 2)) * q11EdgeS005G019082F03AtanH1)) = N3.frac (22695404667670588857238368827781747308243382076435232817475008276724311949928725544471756592014145184268036777083535941) (((9 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (22695404667670588857238368827781747308243382076435232817475008276724311949928725544471756592014145184268036777083535941 : Int) * ((9 * 2 ^ 390 : Nat) : Int) = (22695404667670588857238368827781747308243382076435232817475008276724311949928725544471756592014145184268036777083535941 : Int) * ((9 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082F03AtanDown ^ 2)) * q11EdgeS005G019082F03AtanH1)) = q11EdgeS005G019082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F03AtanDown ^ 2) 0 5 q11EdgeS005G019082F03AtanH1 q11EdgeS005G019082F03AtanH0 q11EdgeS005G019082F03AtanH1_exact hBridge33
theorem q11EdgeS005G019082F03AtanP0_exact : (q11EdgeS005G019082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G019082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G019082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4f4b203d366d8325 : q11EdgeS005G019082F03AtanP1 = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G019082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F03AtanP1_exact : (q11EdgeS005G019082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G019082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G019082F03AtanP1 = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4f4b203d366d8325
  have hBridge2 : q11EdgeS005G019082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F03AtanDown = N3.frac (-2455327105) (549755813888) := by simp only [q11EdgeS005G019082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2455327105 : Int) * (-2455327105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6028631192547681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F03AtanDown ^ 2) = (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) := pow_two q11EdgeS005G019082F03AtanDown
  have hBridge10 : (q11EdgeS005G019082F03AtanDown ^ 2) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6028631192547681025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6028631192547681025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F03AtanP0 * (q11EdgeS005G019082F03AtanDown ^ 2)) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6028631192547681025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (6028631192547681025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F03AtanP0 * (q11EdgeS005G019082F03AtanDown ^ 2)) = q11EdgeS005G019082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F03AtanDown ^ 2) 0 q11EdgeS005G019082F03AtanP0 q11EdgeS005G019082F03AtanP1 q11EdgeS005G019082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_65e479d81cf3f87a : q11EdgeS005G019082F03AtanP2 = N3.frac (36344394055758874685463018105145050625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G019082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F03AtanP2_exact : (q11EdgeS005G019082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G019082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G019082F03AtanP2 = N3.frac (36344394055758874685463018105145050625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_65e479d81cf3f87a
  have hBridge2 : q11EdgeS005G019082F03AtanP1 = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4f4b203d366d8325
  have hBridge3 : q11EdgeS005G019082F03AtanDown = N3.frac (-2455327105) (549755813888) := by simp only [q11EdgeS005G019082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2455327105 : Int) * (-2455327105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6028631192547681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F03AtanDown ^ 2) = (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) := pow_two q11EdgeS005G019082F03AtanDown
  have hBridge10 : (q11EdgeS005G019082F03AtanDown ^ 2) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6028631192547681025 : Int) * (6028631192547681025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (36344394055758874685463018105145050625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F03AtanP1 * (q11EdgeS005G019082F03AtanDown ^ 2)) = N3.frac (36344394055758874685463018105145050625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36344394055758874685463018105145050625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (36344394055758874685463018105145050625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F03AtanP1 * (q11EdgeS005G019082F03AtanDown ^ 2)) = q11EdgeS005G019082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F03AtanDown ^ 2) 1 q11EdgeS005G019082F03AtanP1 q11EdgeS005G019082F03AtanP2 q11EdgeS005G019082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3dd62952560362aa : q11EdgeS005G019082F03AtanP3 = N3.frac (219106947678792474149063467551719126237713494099976890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G019082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F03AtanP3_exact : (q11EdgeS005G019082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G019082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G019082F03AtanP3 = N3.frac (219106947678792474149063467551719126237713494099976890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3dd62952560362aa
  have hBridge2 : q11EdgeS005G019082F03AtanP2 = N3.frac (36344394055758874685463018105145050625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_65e479d81cf3f87a
  have hBridge3 : q11EdgeS005G019082F03AtanDown = N3.frac (-2455327105) (549755813888) := by simp only [q11EdgeS005G019082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2455327105 : Int) * (-2455327105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6028631192547681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F03AtanDown ^ 2) = (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) := pow_two q11EdgeS005G019082F03AtanDown
  have hBridge10 : (q11EdgeS005G019082F03AtanDown ^ 2) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36344394055758874685463018105145050625 : Int) * (6028631192547681025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (219106947678792474149063467551719126237713494099976890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F03AtanP2 * (q11EdgeS005G019082F03AtanDown ^ 2)) = N3.frac (219106947678792474149063467551719126237713494099976890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219106947678792474149063467551719126237713494099976890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (219106947678792474149063467551719126237713494099976890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F03AtanP2 * (q11EdgeS005G019082F03AtanDown ^ 2)) = q11EdgeS005G019082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F03AtanDown ^ 2) 2 q11EdgeS005G019082F03AtanP2 q11EdgeS005G019082F03AtanP3 q11EdgeS005G019082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d11aeec85e898aa8 : q11EdgeS005G019082F03AtanP4 = N3.frac (1320914979280281024239240111074218880358444948860403969406054170933812890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G019082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F03AtanP4_exact : (q11EdgeS005G019082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G019082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G019082F03AtanP4 = N3.frac (1320914979280281024239240111074218880358444948860403969406054170933812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d11aeec85e898aa8
  have hBridge2 : q11EdgeS005G019082F03AtanP3 = N3.frac (219106947678792474149063467551719126237713494099976890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3dd62952560362aa
  have hBridge3 : q11EdgeS005G019082F03AtanDown = N3.frac (-2455327105) (549755813888) := by simp only [q11EdgeS005G019082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2455327105 : Int) * (-2455327105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6028631192547681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F03AtanDown ^ 2) = (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) := pow_two q11EdgeS005G019082F03AtanDown
  have hBridge10 : (q11EdgeS005G019082F03AtanDown ^ 2) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (219106947678792474149063467551719126237713494099976890625 : Int) * (6028631192547681025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1320914979280281024239240111074218880358444948860403969406054170933812890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F03AtanP3 * (q11EdgeS005G019082F03AtanDown ^ 2)) = N3.frac (1320914979280281024239240111074218880358444948860403969406054170933812890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1320914979280281024239240111074218880358444948860403969406054170933812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1320914979280281024239240111074218880358444948860403969406054170933812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F03AtanP3 * (q11EdgeS005G019082F03AtanDown ^ 2)) = q11EdgeS005G019082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F03AtanDown ^ 2) 3 q11EdgeS005G019082F03AtanP3 q11EdgeS005G019082F03AtanP4 q11EdgeS005G019082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d5e7f6bcb9d10d21 : q11EdgeS005G019082F03AtanP5 = N3.frac (7963309246792575963044469077642977438418479406783741720679890516411660549456115226095712890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G019082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F03AtanP5_exact : (q11EdgeS005G019082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G019082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G019082F03AtanP5 = N3.frac (7963309246792575963044469077642977438418479406783741720679890516411660549456115226095712890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d5e7f6bcb9d10d21
  have hBridge2 : q11EdgeS005G019082F03AtanP4 = N3.frac (1320914979280281024239240111074218880358444948860403969406054170933812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d11aeec85e898aa8
  have hBridge3 : q11EdgeS005G019082F03AtanDown = N3.frac (-2455327105) (549755813888) := by simp only [q11EdgeS005G019082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2455327105 : Int) * (-2455327105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6028631192547681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F03AtanDown ^ 2) = (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) := pow_two q11EdgeS005G019082F03AtanDown
  have hBridge10 : (q11EdgeS005G019082F03AtanDown ^ 2) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1320914979280281024239240111074218880358444948860403969406054170933812890625 : Int) * (6028631192547681025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (7963309246792575963044469077642977438418479406783741720679890516411660549456115226095712890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F03AtanP4 * (q11EdgeS005G019082F03AtanDown ^ 2)) = N3.frac (7963309246792575963044469077642977438418479406783741720679890516411660549456115226095712890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7963309246792575963044469077642977438418479406783741720679890516411660549456115226095712890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (7963309246792575963044469077642977438418479406783741720679890516411660549456115226095712890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F03AtanP4 * (q11EdgeS005G019082F03AtanDown ^ 2)) = q11EdgeS005G019082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F03AtanDown ^ 2) 4 q11EdgeS005G019082F03AtanP4 q11EdgeS005G019082F03AtanP5 q11EdgeS005G019082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_75e3b287a7f8640e : q11EdgeS005G019082F03AtanP6 = N3.frac (48007854521117102775514661530388480570026214568471028916211251033301550835883112458864935489444566159043212890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G019082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F03AtanP6_exact : (q11EdgeS005G019082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G019082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G019082F03AtanP6 = N3.frac (48007854521117102775514661530388480570026214568471028916211251033301550835883112458864935489444566159043212890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_75e3b287a7f8640e
  have hBridge2 : q11EdgeS005G019082F03AtanP5 = N3.frac (7963309246792575963044469077642977438418479406783741720679890516411660549456115226095712890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d5e7f6bcb9d10d21
  have hBridge3 : q11EdgeS005G019082F03AtanDown = N3.frac (-2455327105) (549755813888) := by simp only [q11EdgeS005G019082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2455327105 : Int) * (-2455327105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6028631192547681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F03AtanDown ^ 2) = (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanDown) := pow_two q11EdgeS005G019082F03AtanDown
  have hBridge10 : (q11EdgeS005G019082F03AtanDown ^ 2) = N3.frac (6028631192547681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7963309246792575963044469077642977438418479406783741720679890516411660549456115226095712890625 : Int) * (6028631192547681025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (48007854521117102775514661530388480570026214568471028916211251033301550835883112458864935489444566159043212890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F03AtanP5 * (q11EdgeS005G019082F03AtanDown ^ 2)) = N3.frac (48007854521117102775514661530388480570026214568471028916211251033301550835883112458864935489444566159043212890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48007854521117102775514661530388480570026214568471028916211251033301550835883112458864935489444566159043212890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (48007854521117102775514661530388480570026214568471028916211251033301550835883112458864935489444566159043212890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F03AtanP5 * (q11EdgeS005G019082F03AtanDown ^ 2)) = q11EdgeS005G019082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F03AtanDown ^ 2) 5 q11EdgeS005G019082F03AtanP5 q11EdgeS005G019082F03AtanP6 q11EdgeS005G019082F03AtanP5_exact hBridge19
def q11EdgeS005G019082F03AtanSeries : QI := ⟨((-218942616074290671004942066022662324061391094726048839763179072840763116264377188861691571600679153835061302929408836564996636534078645172829712977608585 : Rat) / (117 * 2 ^ 507)), ((-218942616029705150938173134004958680276107997421277961104822912216245948165829734241889282006748191566951209447528215510888050627863095687666662516080759 : Rat) / (117 * 2 ^ 507))⟩
def q11EdgeS005G019082F03AtanShifted : QI := ⟨((5622136282263666697775340082684077599215040235992918537614789927663234228803970755002844682256190798840184893234287851127256016099561319057019337422280777828816237040611 : Rat) / (55789947509765625 * 2 ^ 507)), ((5622136282284926730507737890523189349377125843094431030970325922759249703444412171589252195428265962937004675151490849464568687698569988305615111943913060702319586372637 : Rat) / (55789947509765625 * 2 ^ 507))⟩
def q11EdgeS005G019082F03AtanPositive : QI := ⟨((31096253813945315206467468563453763865874739793846148561866179642810925117389188003127617521780615922917228827914302027986712916558564142247955955138661868502423907013603 : Rat) / (55789947509765625 * 2 ^ 507)), ((31096253813966575239316744637016706365179752401231117201708943152368317111917796256282398952854103111831352870330202165724249508458758275457757301869726704777794760535069 : Rat) / (55789947509765625 * 2 ^ 507))⟩
def q11EdgeS005G019082F03AtanValue : QI := ⟨((45708204971 : Rat) / 34359738368), ((731331279537 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5e54b393d1206e2a : q11EdgeS005G019082F03AtanSeries.lo = N3.frac (-218942616074290671004942066022662324061391094726048839763179072840763116264377188861691571600679153835061302929408836564996636534078645172829712977608585) (((117 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a983819d60a87fca : q11EdgeS005G019082F03AtanSeries.hi = N3.frac (-218942616029705150938173134004958680276107997421277961104822912216245948165829734241889282006748191566951209447528215510888050627863095687666662516080759) (((117 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F03AtanSeries_exact : atser q11EdgeS005G019082F03AtanRatio = q11EdgeS005G019082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G019082F03AtanRatio q11EdgeS005G019082F03AtanDown q11EdgeS005G019082F03AtanUp q11EdgeS005G019082F03AtanH0 q11EdgeS005G019082F03AtanP6 q11EdgeS005G019082F03AtanSeries
    q11EdgeS005G019082F03AtanDown_exact q11EdgeS005G019082F03AtanUp_exact q11EdgeS005G019082F03AtanH0_exact q11EdgeS005G019082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F03AtanDown = N3.frac (-2455327105) (549755813888) := by simp only [q11EdgeS005G019082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082F03AtanUp = N3.frac (-4910654209) (1099511627776) := by simp only [q11EdgeS005G019082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082F03AtanH0 = N3.frac (22695404667670588857238368827781747308243382076435232817475008276724311949928725544471756592014145184268036777083535941) (((9 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2581ec4d1f6ddcb1
  have hBridge7 : q11EdgeS005G019082F03AtanP6 = N3.frac (48007854521117102775514661530388480570026214568471028916211251033301550835883112458864935489444566159043212890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_75e3b287a7f8640e
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-2455327105 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((9 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt14 : (((9 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt15 : (-2455327105 : Int) * (22695404667670588857238368827781747308243382076435232817475008276724311949928725544471756592014145184268036777083535941 : Int) * (((9 * 2 ^ 429 : Nat) : Int) : Int) = (-55724642239475114032488342428839601190190765949142608913731905481940543743135402647447386867334757214338530283910048645178980805 : Int) * 549755813888 * ((9 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanH0) = N3.frac (-55724642239475114032488342428839601190190765949142608913731905481940543743135402647447386867334757214338530283910048645178980805) (((9 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G019082F03AtanDown) = N3.frac (2455327105) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2455327105) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2455327105 : Int) * (48007854521117102775514661530388480570026214568471028916211251033301550835883112458864935489444566159043212890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (117874986458595617323791878780463617523351215190512795705212258568024555405879212632014273641309684685264541476636962890625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G019082F03AtanDown) * q11EdgeS005G019082F03AtanP6) = N3.frac (117874986458595617323791878780463617523351215190512795705212258568024555405879212632014273641309684685264541476636962890625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (117874986458595617323791878780463617523351215190512795705212258568024555405879212632014273641309684685264541476636962890625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (117874986458595617323791878780463617523351215190512795705212258568024555405879212632014273641309684685264541476636962890625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G019082F03AtanDown) * q11EdgeS005G019082F03AtanP6) / (13 : Rat)) = N3.frac (117874986458595617323791878780463617523351215190512795705212258568024555405879212632014273641309684685264541476636962890625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((9 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt33 : ((-55724642239475114032488342428839601190190765949142608913731905481940543743135402647447386867334757214338530283910048645178980805 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (117874986458595617323791878780463617523351215190512795705212258568024555405879212632014273641309684685264541476636962890625 : Int) * ((9 * 2 ^ 429 : Nat) : Int)) * (((117 * 2 ^ 507 : Nat) : Int) : Int) = (-218942616074290671004942066022662324061391094726048839763179072840763116264377188861691571600679153835061302929408836564996636534078645172829712977608585 : Int) * ((9 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanH0) - (((-q11EdgeS005G019082F03AtanDown) * q11EdgeS005G019082F03AtanP6) / (13 : Rat))) = N3.frac (-218942616074290671004942066022662324061391094726048839763179072840763116264377188861691571600679153835061302929408836564996636534078645172829712977608585) (((117 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((9 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt38 : ((-55724642239475114032488342428839601190190765949142608913731905481940543743135402647447386867334757214338530283910048645178980805 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (117874986458595617323791878780463617523351215190512795705212258568024555405879212632014273641309684685264541476636962890625 : Int) * ((9 * 2 ^ 429 : Nat) : Int)) * (((117 * 2 ^ 507 : Nat) : Int) : Int) = (-218942616074290671004942066020540574305136373614220585945130727725342794390947958538997750946454711837755477102032579639453062209743883426250247645577335 : Int) * ((9 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanH0) + (((-q11EdgeS005G019082F03AtanDown) * q11EdgeS005G019082F03AtanP6) / (13 : Rat))) = N3.frac (-218942616074290671004942066020540574305136373614220585945130727725342794390947958538997750946454711837755477102032579639453062209743883426250247645577335) (((117 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-4910654209 : Int) * 549755813888 - (-2455327105 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G019082F03AtanUp - q11EdgeS005G019082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt48 : ((-218942616074290671004942066020540574305136373614220585945130727725342794390947958538997750946454711837755477102032579639453062209743883426250247645577335 : Int) * 1099511627776 + (1 : Int) * ((117 * 2 ^ 507 : Nat) : Int)) * (((117 * 2 ^ 507 : Nat) : Int) : Int) = (-218942616029705150938173134004958680276107997421277961104822912216245948165829734241889282006748191566951209447528215510888050627863095687666662516080759 : Int) * ((117 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanH0) + (((-q11EdgeS005G019082F03AtanDown) * q11EdgeS005G019082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G019082F03AtanUp - q11EdgeS005G019082F03AtanDown)) = N3.frac (-218942616029705150938173134004958680276107997421277961104822912216245948165829734241889282006748191566951209447528215510888050627863095687666662516080759) (((117 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G019082F03AtanSeries.lo = N3.frac (-218942616074290671004942066022662324061391094726048839763179072840763116264377188861691571600679153835061302929408836564996636534078645172829712977608585) (((117 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e54b393d1206e2a
  have hBridge53 : q11EdgeS005G019082F03AtanSeries.hi = N3.frac (-218942616029705150938173134004958680276107997421277961104822912216245948165829734241889282006748191566951209447528215510888050627863095687666662516080759) (((117 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a983819d60a87fca
  have hInt54 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt55 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt56 : (-218942616074290671004942066022662324061391094726048839763179072840763116264377188861691571600679153835061302929408836564996636534078645172829712977608585 : Int) * ((117 * 2 ^ 507 : Nat) : Int) = (-218942616074290671004942066022662324061391094726048839763179072840763116264377188861691571600679153835061302929408836564996636534078645172829712977608585 : Int) * ((117 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanH0) - (((-q11EdgeS005G019082F03AtanDown) * q11EdgeS005G019082F03AtanP6) / (13 : Rat))) = q11EdgeS005G019082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt59 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt60 : (-218942616029705150938173134004958680276107997421277961104822912216245948165829734241889282006748191566951209447528215510888050627863095687666662516080759 : Int) * ((117 * 2 ^ 507 : Nat) : Int) = (-218942616029705150938173134004958680276107997421277961104822912216245948165829734241889282006748191566951209447528215510888050627863095687666662516080759 : Int) * ((117 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G019082F03AtanDown * q11EdgeS005G019082F03AtanH0) + (((-q11EdgeS005G019082F03AtanDown) * q11EdgeS005G019082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G019082F03AtanUp - q11EdgeS005G019082F03AtanDown)) = q11EdgeS005G019082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_77d1cbcbae1736ce : q11EdgeS005G019082F03AtanShifted.lo = N3.frac (5622136282263666697775340082684077599215040235992918537614789927663234228803970755002844682256190798840184893234287851127256016099561319057019337422280777828816237040611) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b0177da18dc0635 : q11EdgeS005G019082F03AtanShifted.hi = N3.frac (5622136282284926730507737890523189349377125843094431030970325922759249703444412171589252195428265962937004675151490849464568687698569988305615111943913060702319586372637) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F03AtanShifted_exact : atanS q11EdgeS005G019082F03AtanReduced = q11EdgeS005G019082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G019082F03AtanReduced q11EdgeS005G019082F03AtanRatio q11EdgeS005G019082F03AtanIndex q11EdgeS005G019082F03AtanSeries q11EdgeS005G019082F03AtanShifted
    q11EdgeS005G019082F03AtanIndex_exact q11EdgeS005G019082F03AtanRatio_exact q11EdgeS005G019082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082F03AtanSeries.lo = N3.frac (-218942616074290671004942066022662324061391094726048839763179072840763116264377188861691571600679153835061302929408836564996636534078645172829712977608585) (((117 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e54b393d1206e2a
  have hBridge9 : q11EdgeS005G019082F03AtanSeries.hi = N3.frac (-218942616029705150938173134004958680276107997421277961104822912216245948165829734241889282006748191566951209447528215510888050627863095687666662516080759) (((117 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a983819d60a87fca
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt12 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt13 : ((244978663126864154172 : Int) * ((117 * 2 ^ 507 : Nat) : Int) + (-218942616074290671004942066022662324061391094726048839763179072840763116264377188861691571600679153835061302929408836564996636534078645172829712977608585 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (5622136282263666697775340082684077599215040235992918537614789927663234228803970755002844682256190798840184893234287851127256016099561319057019337422280777828816237040611 : Int) * 1000000000000000000000 * ((117 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G019082F03AtanSeries.lo) = N3.frac (5622136282263666697775340082684077599215040235992918537614789927663234228803970755002844682256190798840184893234287851127256016099561319057019337422280777828816237040611) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt17 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt18 : ((244978663126864154174 : Int) * ((117 * 2 ^ 507 : Nat) : Int) + (-218942616029705150938173134004958680276107997421277961104822912216245948165829734241889282006748191566951209447528215510888050627863095687666662516080759 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (5622136282284926730507737890523189349377125843094431030970325922759249703444412171589252195428265962937004675151490849464568687698569988305615111943913060702319586372637 : Int) * 1000000000000000000000 * ((117 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G019082F03AtanSeries.hi) = N3.frac (5622136282284926730507737890523189349377125843094431030970325922759249703444412171589252195428265962937004675151490849464568687698569988305615111943913060702319586372637) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G019082F03AtanShifted.lo = N3.frac (5622136282263666697775340082684077599215040235992918537614789927663234228803970755002844682256190798840184893234287851127256016099561319057019337422280777828816237040611) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_77d1cbcbae1736ce
  have hBridge21 : q11EdgeS005G019082F03AtanShifted.hi = N3.frac (5622136282284926730507737890523189349377125843094431030970325922759249703444412171589252195428265962937004675151490849464568687698569988305615111943913060702319586372637) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b0177da18dc0635
  have hInt22 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt23 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt24 : (5622136282263666697775340082684077599215040235992918537614789927663234228803970755002844682256190798840184893234287851127256016099561319057019337422280777828816237040611 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (5622136282263666697775340082684077599215040235992918537614789927663234228803970755002844682256190798840184893234287851127256016099561319057019337422280777828816237040611 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G019082F03AtanSeries.lo) = q11EdgeS005G019082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt27 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt28 : (5622136282284926730507737890523189349377125843094431030970325922759249703444412171589252195428265962937004675151490849464568687698569988305615111943913060702319586372637 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (5622136282284926730507737890523189349377125843094431030970325922759249703444412171589252195428265962937004675151490849464568687698569988305615111943913060702319586372637 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G019082F03AtanSeries.hi) = q11EdgeS005G019082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G019082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_03aae1a4032b5c7c : q11EdgeS005G019082F03AtanPositive.lo = N3.frac (31096253813945315206467468563453763865874739793846148561866179642810925117389188003127617521780615922917228827914302027986712916558564142247955955138661868502423907013603) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_64753127ca6bab52 : q11EdgeS005G019082F03AtanPositive.hi = N3.frac (31096253813966575239316744637016706365179752401231117201708943152368317111917796256282398952854103111831352870330202165724249508458758275457757301869726704777794760535069) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G019082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F03AtanPositive_exact : atanP q11EdgeS005G019082F03AtanMagnitude = q11EdgeS005G019082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G019082F03AtanMagnitude q11EdgeS005G019082F03AtanReduced q11EdgeS005G019082F03AtanShifted q11EdgeS005G019082F03AtanPositive
    q11EdgeS005G019082F03AtanReduced_exact q11EdgeS005G019082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F03AtanMagnitude = N3.frac (441777817469313535543) (108350401081250000000) := by simp only [q11EdgeS005G019082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 108350401081250000000 < (441777817469313535543 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G019082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G019082F03AtanShifted.lo = N3.frac (5622136282263666697775340082684077599215040235992918537614789927663234228803970755002844682256190798840184893234287851127256016099561319057019337422280777828816237040611) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_77d1cbcbae1736ce
  have hBridge24 : q11EdgeS005G019082F03AtanShifted.hi = N3.frac (5622136282284926730507737890523189349377125843094431030970325922759249703444412171589252195428265962937004675151490849464568687698569988305615111943913060702319586372637) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b0177da18dc0635
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt32 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt33 : ((157079632679489661923 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) - (5622136282284926730507737890523189349377125843094431030970325922759249703444412171589252195428265962937004675151490849464568687698569988305615111943913060702319586372637 : Int) * 100000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (31096253813945315206467468563453763865874739793846148561866179642810925117389188003127617521780615922917228827914302027986712916558564142247955955138661868502423907013603 : Int) * 100000000000000000000 * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G019082F03AtanShifted.hi) = N3.frac (31096253813945315206467468563453763865874739793846148561866179642810925117389188003127617521780615922917228827914302027986712916558564142247955955138661868502423907013603) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt42 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt43 : ((314159265358979323847 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) - (5622136282263666697775340082684077599215040235992918537614789927663234228803970755002844682256190798840184893234287851127256016099561319057019337422280777828816237040611 : Int) * 200000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (31096253813966575239316744637016706365179752401231117201708943152368317111917796256282398952854103111831352870330202165724249508458758275457757301869726704777794760535069 : Int) * 200000000000000000000 * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G019082F03AtanShifted.lo) = N3.frac (31096253813966575239316744637016706365179752401231117201708943152368317111917796256282398952854103111831352870330202165724249508458758275457757301869726704777794760535069) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G019082F03AtanPositive.lo = N3.frac (31096253813945315206467468563453763865874739793846148561866179642810925117389188003127617521780615922917228827914302027986712916558564142247955955138661868502423907013603) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_03aae1a4032b5c7c
  have hBridge46 : q11EdgeS005G019082F03AtanPositive.hi = N3.frac (31096253813966575239316744637016706365179752401231117201708943152368317111917796256282398952854103111831352870330202165724249508458758275457757301869726704777794760535069) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64753127ca6bab52
  have hInt47 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt48 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt49 : (31096253813945315206467468563453763865874739793846148561866179642810925117389188003127617521780615922917228827914302027986712916558564142247955955138661868502423907013603 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (31096253813945315206467468563453763865874739793846148561866179642810925117389188003127617521780615922917228827914302027986712916558564142247955955138661868502423907013603 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G019082F03AtanShifted.hi) = q11EdgeS005G019082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt52 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt53 : (31096253813966575239316744637016706365179752401231117201708943152368317111917796256282398952854103111831352870330202165724249508458758275457757301869726704777794760535069 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (31096253813966575239316744637016706365179752401231117201708943152368317111917796256282398952854103111831352870330202165724249508458758275457757301869726704777794760535069 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G019082F03AtanShifted.lo) = q11EdgeS005G019082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G019082F03AtanValue_exact : atanI q11EdgeS005G019082F03AtanArgument = q11EdgeS005G019082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G019082F03AtanArgument q11EdgeS005G019082F03AtanMagnitude q11EdgeS005G019082F03AtanPositive q11EdgeS005G019082F03AtanValue
    q11EdgeS005G019082F03AtanMagnitude_exact q11EdgeS005G019082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F03AtanArgument = N3.frac (441777817469313535543) (108350401081250000000) := by simp only [q11EdgeS005G019082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 108350401081250000000 ≤ (441777817469313535543 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G019082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082F03AtanPositive.lo = N3.frac (31096253813945315206467468563453763865874739793846148561866179642810925117389188003127617521780615922917228827914302027986712916558564142247955955138661868502423907013603) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_03aae1a4032b5c7c
  have hBridge10 : q11EdgeS005G019082F03AtanPositive.hi = N3.frac (31096253813966575239316744637016706365179752401231117201708943152368317111917796256282398952854103111831352870330202165724249508458758275457757301869726704777794760535069) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64753127ca6bab52
  have hInt11 : 0 < ((55789947509765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt12 : (1462662559072 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) ≤ (31096253813945315206467468563453763865874739793846148561866179642810925117389188003127617521780615922917228827914302027986712916558564142247955955138661868502423907013603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3560580033156498376268931542685755978847816293882934153357440125401180311453134539167979967099115583106067265654151361970584924590683722464647107625773402104297504636928 rfl
  have hInt13 : (31096253813945315206467468563453763865874739793846148561866179642810925117389188003127617521780615922917228827914302027986712916558564142247955955138661868502423907013603 : Int) * 1099511627776 < ((1462662559072 : Int)+1) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19815073111609651452316468514005473318597686598392369824275927188273603268829270424292872132640312296938716794582941430270529517295826957908853730262226597895702495363071 rfl
  have hBridge14 : (rdn q11EdgeS005G019082F03AtanPositive.lo) = N3.frac (1462662559072) 1099511627776 := root129_rdn_cert (1462662559072 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((55789947509765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt16 : ((1462662559074 : Int)-1) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) < (31096253813966575239316744637016706365179752401231117201708943152368317111917796256282398952854103111831352870330202165724249508458758275457757301869726704777794760535069 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3560580213069115454084358889138687343451181269837225263386678009187742957212348132815774027010635456944911233478522586275338818618231503961220908665713535557840922476543 rfl
  have hInt17 : (31096253813966575239316744637016706365179752401231117201708943152368317111917796256282398952854103111831352870330202165724249508458758275457757301869726704777794760535069 : Int) * 1099511627776 ≤ (1462662559074 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19815072931697034374501041167552541953994321622438078714246689304487040623070056830645078072728792423099872826758570205965775623268279176412279929222286464442159077523456 rfl
  have hBridge18 : (rup q11EdgeS005G019082F03AtanPositive.hi) = N3.frac (1462662559074) 1099511627776 := root129_rup_cert (1462662559074 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G019082F03AtanValue.lo = N3.frac (45708204971) (34359738368) := by simp only [q11EdgeS005G019082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G019082F03AtanValue.hi = N3.frac (731331279537) (549755813888) := by simp only [q11EdgeS005G019082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1462662559072 : Int) * 34359738368 = (45708204971 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G019082F03AtanPositive.lo) = q11EdgeS005G019082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1462662559074 : Int) * 549755813888 = (731331279537 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G019082F03AtanPositive.hi) = q11EdgeS005G019082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G019082F03 : EV := ⟨⟨((98622288333 : Rat) / 34359738368), ((3155913226663 : Rat) / 1099511627776)⟩, ⟨((3081833629941 : Rat) / 2199023255552), ((3081833629943 : Rat) / 2199023255552)⟩, ⟨((45708204971 : Rat) / 34359738368), ((731331279537 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G019082F03AtU_exact : edge q11EdgeS005G019082F03U q11EdgeS005G019082Y = q11EdgeS005G019082F03 := by
  refine q11Edge082_exact q11EdgeS005G019082F03U q11EdgeS005G019082Y q11EdgeS005G019082F03LogArgument q11EdgeS005G019082F03AtanArgument q11EdgeS005G019082F03LogValue q11EdgeS005G019082F03AtanValue q11EdgeS005G019082F03
    q11EdgeS005G019082F03LogArgument_exact q11EdgeS005G019082F03AtanArgument_exact q11EdgeS005G019082F03LogValue_exact q11EdgeS005G019082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F03U = N3.frac (1325333452407940606629) (336019785482100605000) := by simp only [q11EdgeS005G019082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 336019785482100605000 ≤ (1325333452407940606629 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G019082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (67203957096420121 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 67203957096420121 ≤ (65010240648750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G019082F03LogValue.lo = N3.frac (3081833629941) (1099511627776) := by simp only [q11EdgeS005G019082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G019082F03LogValue.hi = N3.frac (3081833629943) (1099511627776) := by simp only [q11EdgeS005G019082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3081833629941 : Int) * (2199023255552 : Int) = (3081833629941 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F03LogValue.lo) = N3.frac (3081833629941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3081833629943 : Int) * (2199023255552 : Int) = (3081833629943 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F03LogValue.hi) = N3.frac (3081833629943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G019082F03AtanValue.lo = N3.frac (45708204971) (34359738368) := by simp only [q11EdgeS005G019082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G019082F03AtanValue.hi = N3.frac (731331279537) (549755813888) := by simp only [q11EdgeS005G019082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3081833629941 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (882810374389 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F03LogValue.lo) - (1 : Rat)) = N3.frac (882810374389) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1325333452407940606629 : Int) * (882810374389 : Int) * (738915322600733538230688808960000 : Int) = (1170018121310519960494623265224681 : Int) * 336019785482100605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F03LogValue.lo) - (1 : Rat))) = N3.frac (1170018121310519960494623265224681) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (144319398945455769185681408 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (65010240648750000 : Int) * (45708204971 : Int) * (144319398945455769185681408 : Int) = (185718837799193813433515625 : Int) * 67203957096420121 * 34359738368 := by decide +kernel
  have hBridge52 : (q11EdgeS005G019082Y * q11EdgeS005G019082F03AtanValue.lo) = N3.frac (185718837799193813433515625) (144319398945455769185681408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (144319398945455769185681408 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1170018121310519960494623265224681 : Int) * 144319398945455769185681408 + (185718837799193813433515625 : Int) * 738915322600733538230688808960000) * (738915322600733538230688808960000 : Int) = (2120898570842392285274223265224681 : Int) * 738915322600733538230688808960000 * 144319398945455769185681408 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F03AtanValue.lo)) = N3.frac (2120898570842392285274223265224681) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3081833629943 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (882810374391 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F03LogValue.hi) - (1 : Rat)) = N3.frac (882810374391) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1325333452407940606629 : Int) * (882810374391 : Int) * (738915322600733538230688808960000 : Int) = (1170018121313170627399439146437939 : Int) * 336019785482100605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F03LogValue.hi) - (1 : Rat))) = N3.frac (1170018121313170627399439146437939) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (65010240648750000 : Int) * (731331279537 : Int) * (2309110383127292306970902528 : Int) = (2971501404791164154976796875 : Int) * 67203957096420121 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G019082Y * q11EdgeS005G019082F03AtanValue.hi) = N3.frac (2971501404791164154976796875) (2309110383127292306970902528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1170018121313170627399439146437939 : Int) * 2309110383127292306970902528 + (2971501404791164154976796875 : Int) * 738915322600733538230688808960000) * (738915322600733538230688808960000 : Int) = (2120898570846343156992014146437939 : Int) * 738915322600733538230688808960000 * 2309110383127292306970902528 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F03AtanValue.hi)) = N3.frac (2120898570846343156992014146437939) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (738915322600733538230688808960000 : Nat) := by decide +kernel
  have hInt79 : (3155913226656 : Int) * 738915322600733538230688808960000 ≤ (2120898570842392285274223265224681 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2120898570842392285274223265224681 : Int) * 1099511627776 < ((3155913226656 : Int)+1) * 738915322600733538230688808960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F03AtanValue.lo))) = N3.frac (3155913226656) 1099511627776 := root129_rdn_cert (3155913226656 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (738915322600733538230688808960000 : Nat) := by decide +kernel
  have hInt83 : ((3155913226663 : Int)-1) * 738915322600733538230688808960000 < (2120898570846343156992014146437939 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2120898570846343156992014146437939 : Int) * 1099511627776 ≤ (3155913226663 : Int) * 738915322600733538230688808960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F03AtanValue.hi))) = N3.frac (3155913226663) 1099511627776 := root129_rup_cert (3155913226663 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G019082F03.g.lo = N3.frac (98622288333) (34359738368) := by simp only [q11EdgeS005G019082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3155913226656 : Int) * 34359738368 = (98622288333 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F03AtanValue.lo))) = q11EdgeS005G019082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G019082F03.g.hi = N3.frac (3155913226663) (1099511627776) := by simp only [q11EdgeS005G019082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3155913226663 : Int) * 1099511627776 = (3155913226663 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F03AtanValue.hi))) = q11EdgeS005G019082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G019082F03.l.lo = N3.frac (3081833629941) (2199023255552) := by simp only [q11EdgeS005G019082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3081833629941 : Int) * 2199023255552 = (3081833629941 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F03LogValue.lo) = q11EdgeS005G019082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G019082F03.l.hi = N3.frac (3081833629943) (2199023255552) := by simp only [q11EdgeS005G019082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3081833629943 : Int) * 2199023255552 = (3081833629943 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F03LogValue.hi) = q11EdgeS005G019082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G019082F03.a.lo = N3.frac (45708204971) (34359738368) := by simp only [q11EdgeS005G019082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (45708204971 : Int) * 34359738368 = (45708204971 : Int) * 34359738368 := by decide +kernel
  have hBridge110 : q11EdgeS005G019082F03AtanValue.lo = q11EdgeS005G019082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G019082F03.a.hi = N3.frac (731331279537) (549755813888) := by simp only [q11EdgeS005G019082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (731331279537 : Int) * 549755813888 = (731331279537 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G019082F03AtanValue.hi = q11EdgeS005G019082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G019082F03_exact : edge (q11EdgeS005G019082X + frequencyEdge 3) q11EdgeS005G019082Y = q11EdgeS005G019082F03 := by
  rw [q11EdgeS005G019082F03U_exact]
  exact q11EdgeS005G019082F03AtU_exact

end Li2Lean.P0.Q11Data
end
