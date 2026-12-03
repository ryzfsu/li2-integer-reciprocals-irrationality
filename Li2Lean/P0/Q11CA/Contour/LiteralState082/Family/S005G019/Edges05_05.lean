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

def q11EdgeS005G019082P05U : Rat := ((-72376554538124770123 : Rat) / 168009892741050302500)
def q11EdgeS005G019082P05LogArgument : Rat := ((31652936829362566887146576128931593435129 : Rat) / 28227324058859227128340210835341506250000)
def q11EdgeS005G019082P05AtanArgument : Rat := ((-72376554538124770123 : Rat) / 162525601621875000000)
theorem q11EdgeS005G019082P05U_exact : q11EdgeS005G019082X - pinnedEdge 5 = q11EdgeS005G019082P05U := by
  have hBridge1 : q11EdgeS005G019082X = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168009892741050302500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((149264203220588489129 : Int) * 32 - (28 : Int) * 336019785482100605000) * (168009892741050302500 : Int) = (-72376554538124770123 : Int) * 336019785482100605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082X - pinnedEdge 5) = N3.frac (-72376554538124770123) (168009892741050302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G019082P05U = N3.frac (-72376554538124770123) (168009892741050302500) := by simp only [q11EdgeS005G019082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168009892741050302500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168009892741050302500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-72376554538124770123 : Int) * 168009892741050302500 = (-72376554538124770123 : Int) * 168009892741050302500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G019082X - pinnedEdge 5) = q11EdgeS005G019082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G019082P05LogArgument_exact : q11EdgeS005G019082P05U ^ 2 + q11EdgeS005G019082Y ^ 2 = q11EdgeS005G019082P05LogArgument := by
  have hBridge1 : q11EdgeS005G019082P05U = N3.frac (-72376554538124770123) (168009892741050302500) := by simp only [q11EdgeS005G019082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168009892741050302500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168009892741050302500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28227324058859227128340210835341506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72376554538124770123 : Int) * (-72376554538124770123 : Int) * (28227324058859227128340210835341506250000 : Int) = (5238365646810149256668060503931593435129 : Int) * 168009892741050302500 * 168009892741050302500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P05U * q11EdgeS005G019082P05U) = N3.frac (5238365646810149256668060503931593435129) (28227324058859227128340210835341506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P05U ^ 2) = (q11EdgeS005G019082P05U * q11EdgeS005G019082P05U) := pow_two q11EdgeS005G019082P05U
  have hBridge8 : (q11EdgeS005G019082P05U ^ 2) = N3.frac (5238365646810149256668060503931593435129) (28227324058859227128340210835341506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4516371849417476340534433733654641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (65010240648750000 : Int) * (65010240648750000 : Int) * (4516371849417476340534433733654641 : Int) = (4226331389208386820876562500000000 : Int) * 67203957096420121 * 67203957096420121 := by decide +kernel
  have hBridge14 : (q11EdgeS005G019082Y * q11EdgeS005G019082Y) = N3.frac (4226331389208386820876562500000000) (4516371849417476340534433733654641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G019082Y ^ 2) = (q11EdgeS005G019082Y * q11EdgeS005G019082Y) := pow_two q11EdgeS005G019082Y
  have hBridge16 : (q11EdgeS005G019082Y ^ 2) = N3.frac (4226331389208386820876562500000000) (4516371849417476340534433733654641) := hBridge15.trans hBridge14
  have hInt17 : (28227324058859227128340210835341506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4516371849417476340534433733654641 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28227324058859227128340210835341506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((5238365646810149256668060503931593435129 : Int) * 4516371849417476340534433733654641 + (4226331389208386820876562500000000 : Int) * 28227324058859227128340210835341506250000) * (28227324058859227128340210835341506250000 : Int) = (31652936829362566887146576128931593435129 : Int) * 28227324058859227128340210835341506250000 * 4516371849417476340534433733654641 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G019082P05U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = N3.frac (31652936829362566887146576128931593435129) (28227324058859227128340210835341506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082P05LogArgument = N3.frac (31652936829362566887146576128931593435129) (28227324058859227128340210835341506250000) := by simp only [q11EdgeS005G019082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28227324058859227128340210835341506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28227324058859227128340210835341506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31652936829362566887146576128931593435129 : Int) * 28227324058859227128340210835341506250000 = (31652936829362566887146576128931593435129 : Int) * 28227324058859227128340210835341506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G019082P05U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = q11EdgeS005G019082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G019082P05AtanArgument_exact : q11EdgeS005G019082P05U / q11EdgeS005G019082Y = q11EdgeS005G019082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G019082P05U = N3.frac (-72376554538124770123) (168009892741050302500) := by simp only [q11EdgeS005G019082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168009892741050302500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65010240648750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72376554538124770123 : Int) * 67203957096420121 * (162525601621875000000 : Int) = (-72376554538124770123 : Int) * 168009892741050302500 * (65010240648750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P05U / q11EdgeS005G019082Y) = N3.frac (-72376554538124770123) (162525601621875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G019082P05AtanArgument = N3.frac (-72376554538124770123) (162525601621875000000) := by simp only [q11EdgeS005G019082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-72376554538124770123 : Int) * 162525601621875000000 = (-72376554538124770123 : Int) * 162525601621875000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082P05U / q11EdgeS005G019082Y) = q11EdgeS005G019082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G019082P05LogK : Int := 0
def q11EdgeS005G019082P05LogDown : Rat := ((19264784465 : Rat) / 17179869184)
def q11EdgeS005G019082P05LogUp : Rat := ((1232946205761 : Rat) / 1099511627776)
def q11EdgeS005G019082P05LogY : Rat := ((2084915281 : Rat) / 36444653649)
theorem q11EdgeS005G019082P05LogK_exact : logRed q11EdgeS005G019082P05LogArgument = q11EdgeS005G019082P05LogK := by
  have hBridge1 : q11EdgeS005G019082P05LogArgument = N3.frac (31652936829362566887146576128931593435129) (28227324058859227128340210835341506250000) := by simp only [q11EdgeS005G019082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28227324058859227128340210835341506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (8630413562219875289183281825195976590969 : Int) * 31652936829362566887146576128931593435129 + (-9677783651280327164104247671850576163387 : Int) * 28227324058859227128340210835341506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G019082P05LogArgument.num = (31652936829362566887146576128931593435129 : Int) ∧ q11EdgeS005G019082P05LogArgument.den = (28227324058859227128340210835341506250000 : Nat) := N3.canonical hInt2 (8630413562219875289183281825195976590969) (-9677783651280327164104247671850576163387) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 31652936829362566887146576128931593435129 := by decide +kernel
  have hInt6 : (31652936829362566887146576128931593435129 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 31652936829362566887146576128931593435129 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28227324058859227128340210835341506250000 := by decide +kernel
  have hInt9 : (28227324058859227128340210835341506250000 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 28227324058859227128340210835341506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (28227324058859227128340210835341506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28227324058859227128340210835341506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (31652936829362566887146576128931593435129 : Int) * 1 * (28227324058859227128340210835341506250000 : Int) = (31652936829362566887146576128931593435129 : Int) * 28227324058859227128340210835341506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P05LogArgument / pow2z (0 : Int)) = N3.frac (31652936829362566887146576128931593435129) (28227324058859227128340210835341506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (28227324058859227128340210835341506250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (31652936829362566887146576128931593435129 : Int) * 3 ≤ (4 : Int) * 28227324058859227128340210835341506250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G019082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (28227324058859227128340210835341506250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 28227324058859227128340210835341506250000 ≤ (31652936829362566887146576128931593435129 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G019082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 134 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G019082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G019082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 31652936829362566887146576128931593435129 : Int) - (Nat.log2 28227324058859227128340210835341506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G019082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G019082P05LogDown_exact : rdn (q11EdgeS005G019082P05LogArgument / pow2z q11EdgeS005G019082P05LogK) = q11EdgeS005G019082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G019082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G019082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P05LogArgument = N3.frac (31652936829362566887146576128931593435129) (28227324058859227128340210835341506250000) := by simp only [q11EdgeS005G019082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28227324058859227128340210835341506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28227324058859227128340210835341506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31652936829362566887146576128931593435129 : Int) * 1 * (28227324058859227128340210835341506250000 : Int) = (31652936829362566887146576128931593435129 : Int) * 28227324058859227128340210835341506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P05LogArgument / pow2z q11EdgeS005G019082P05LogK) = N3.frac (31652936829362566887146576128931593435129) (28227324058859227128340210835341506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28227324058859227128340210835341506250000 : Nat) := by decide +kernel
  have hInt17 : (1232946205760 : Int) * 28227324058859227128340210835341506250000 ≤ (31652936829362566887146576128931593435129 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (31652936829362566887146576128931593435129 : Int) * 1099511627776 < ((1232946205760 : Int)+1) * 28227324058859227128340210835341506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G019082P05LogArgument / pow2z q11EdgeS005G019082P05LogK)) = N3.frac (1232946205760) 1099511627776 := root129_rdn_cert (1232946205760 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082P05LogDown = N3.frac (19264784465) (17179869184) := by simp only [q11EdgeS005G019082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1232946205760 : Int) * 17179869184 = (19264784465 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G019082P05LogArgument / pow2z q11EdgeS005G019082P05LogK)) = q11EdgeS005G019082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082P05LogUp_exact : rup (q11EdgeS005G019082P05LogArgument / pow2z q11EdgeS005G019082P05LogK) = q11EdgeS005G019082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G019082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G019082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P05LogArgument = N3.frac (31652936829362566887146576128931593435129) (28227324058859227128340210835341506250000) := by simp only [q11EdgeS005G019082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28227324058859227128340210835341506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28227324058859227128340210835341506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31652936829362566887146576128931593435129 : Int) * 1 * (28227324058859227128340210835341506250000 : Int) = (31652936829362566887146576128931593435129 : Int) * 28227324058859227128340210835341506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P05LogArgument / pow2z q11EdgeS005G019082P05LogK) = N3.frac (31652936829362566887146576128931593435129) (28227324058859227128340210835341506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28227324058859227128340210835341506250000 : Nat) := by decide +kernel
  have hInt17 : ((1232946205761 : Int)-1) * 28227324058859227128340210835341506250000 < (31652936829362566887146576128931593435129 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (31652936829362566887146576128931593435129 : Int) * 1099511627776 ≤ (1232946205761 : Int) * 28227324058859227128340210835341506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G019082P05LogArgument / pow2z q11EdgeS005G019082P05LogK)) = N3.frac (1232946205761) 1099511627776 := root129_rup_cert (1232946205761 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082P05LogUp = N3.frac (1232946205761) (1099511627776) := by simp only [q11EdgeS005G019082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1232946205761 : Int) * 1099511627776 = (1232946205761 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G019082P05LogArgument / pow2z q11EdgeS005G019082P05LogK)) = q11EdgeS005G019082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082P05LogY_exact : logCoordinate q11EdgeS005G019082P05LogDown = q11EdgeS005G019082P05LogY := by
  have hBridge1 : q11EdgeS005G019082P05LogDown = N3.frac (19264784465) (17179869184) := by simp only [q11EdgeS005G019082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((19264784465 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (2084915281 : Int) * 17179869184 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082P05LogDown - (1 : Rat)) = N3.frac (2084915281) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((19264784465 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (36444653649 : Int) * 17179869184 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082P05LogDown + (1 : Rat)) = N3.frac (36444653649) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2084915281 : Int) * 17179869184 * (36444653649 : Int) = (2084915281 : Int) * 17179869184 * (36444653649 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G019082P05LogDown - (1 : Rat)) / (q11EdgeS005G019082P05LogDown + (1 : Rat))) = N3.frac (2084915281) (36444653649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G019082P05LogDown = ((q11EdgeS005G019082P05LogDown - (1 : Rat)) / (q11EdgeS005G019082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G019082P05LogDown = N3.frac (2084915281) (36444653649) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G019082P05LogY = N3.frac (2084915281) (36444653649) := by simp only [q11EdgeS005G019082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2084915281 : Int) * 36444653649 = (2084915281 : Int) * 36444653649 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G019082P05LogDown = q11EdgeS005G019082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G019082P05LogH0 : Rat := ((1593211566286224205974121898912813637879525215703951516268588621748343611630360188335077656282145556658279052 : Rat) / 1591472000443243943730462043355996571277222502411112706575346530039472947422727050529871697035041860658260385)
def q11EdgeS005G019082P05LogH1 : Rat := ((400187986085693987231530823954605055468708890914252371465111922613940768319127444897547 : Rat) / 1198205607483942006307812181678954272553205431521517384714329855264823095644966305808385)
def q11EdgeS005G019082P05LogH2 : Rat := ((180846588857214959147292536498365278100922930496845923777071528032 : Rat) / 902118716135818815928145878285411782689146620310133691723143756385)
def q11EdgeS005G019082P05LogH3 : Rat := ((19455169437612891066807238922942739645375991 : Rat) / 135839487466836044806339760644962650618420877)
def q11EdgeS005G019082P05LogH4 : Rat := ((1627718046790198327540 : Rat) / 14610340575551259167211)
def q11EdgeS005G019082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082P05LogP1 : Rat := ((4346871728947308961 : Rat) / 1328212779595569015201)
def q11EdgeS005G019082P05LogP2 : Rat := ((18895293827921367065401303483590899521 : Rat) / 1764149187880987594887529359025488969070401)
def q11EdgeS005G019082P05LogP3 : Rat := ((82135418550743968667621156111594120897009817862293907681 : Rat) / 2343165496456672249164015268273796838153627585221126472008165601)
def q11EdgeS005G019082P05LogP4 : Rat := ((357032128843483308776405627251703648875919003724689543091109825529918029441 : Rat) / 3112222357101148068331979692672608500138195926029915284972285338350189858818094300801)
def q11EdgeS005G019082P05LogP5 : Rat := ((1551972867195610666978390199418355927199535966405335319778573809852217277494192466932921120801 : Rat) / 4133693507644789464234966346379211873447331175093799237858042935167462201097992339038627784506602235476001)
def q11EdgeS005G019082P05LogP6 : Rat := ((6746226980505896458306852469499749253448474664810093945922890820843894647525551431390561841848191977768950797761 : Rat) / 5490424543785043330652220386029208908043720317772223940275833325312810788032682209081529116265605355746185215081846021039691201)
theorem q11EdgeS005G019082P05LogH6_exact : hsum (q11EdgeS005G019082P05LogY ^ 2) 6 0 = q11EdgeS005G019082P05LogH6 := by
  have hBridge1 : q11EdgeS005G019082P05LogY = N3.frac (2084915281) (36444653649) := by simp only [q11EdgeS005G019082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2084915281 : Int) * (2084915281 : Int) * (1328212779595569015201 : Int) = (4346871728947308961 : Int) * 36444653649 * 36444653649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) = N3.frac (4346871728947308961) (1328212779595569015201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P05LogY ^ 2) = (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) := pow_two q11EdgeS005G019082P05LogY
  have hBridge8 : (q11EdgeS005G019082P05LogY ^ 2) = N3.frac (4346871728947308961) (1328212779595569015201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G019082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G019082P05LogH5_exact : hsum (q11EdgeS005G019082P05LogY ^ 2) 5 1 = q11EdgeS005G019082P05LogH5 := by
  have hBridge1 : q11EdgeS005G019082P05LogY = N3.frac (2084915281) (36444653649) := by simp only [q11EdgeS005G019082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2084915281 : Int) * (2084915281 : Int) * (1328212779595569015201 : Int) = (4346871728947308961 : Int) * 36444653649 * 36444653649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) = N3.frac (4346871728947308961) (1328212779595569015201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P05LogY ^ 2) = (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) := pow_two q11EdgeS005G019082P05LogY
  have hBridge8 : (q11EdgeS005G019082P05LogY ^ 2) = N3.frac (4346871728947308961) (1328212779595569015201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4346871728947308961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1328212779595569015201 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P05LogY ^ 2) * q11EdgeS005G019082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082P05LogY ^ 2) * q11EdgeS005G019082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082P05LogY ^ 2) * q11EdgeS005G019082P05LogH6)) = q11EdgeS005G019082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P05LogY ^ 2) 5 0 q11EdgeS005G019082P05LogH6 q11EdgeS005G019082P05LogH5 q11EdgeS005G019082P05LogH6_exact hBridge32
theorem q11EdgeS005G019082P05LogH4_exact : hsum (q11EdgeS005G019082P05LogY ^ 2) 4 2 = q11EdgeS005G019082P05LogH4 := by
  have hBridge1 : q11EdgeS005G019082P05LogY = N3.frac (2084915281) (36444653649) := by simp only [q11EdgeS005G019082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2084915281 : Int) * (2084915281 : Int) * (1328212779595569015201 : Int) = (4346871728947308961 : Int) * 36444653649 * 36444653649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) = N3.frac (4346871728947308961) (1328212779595569015201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P05LogY ^ 2) = (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) := pow_two q11EdgeS005G019082P05LogY
  have hBridge8 : (q11EdgeS005G019082P05LogY ^ 2) = N3.frac (4346871728947308961) (1328212779595569015201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P05LogH4 = N3.frac (1627718046790198327540) (14610340575551259167211) := by simp only [q11EdgeS005G019082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14610340575551259167211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4346871728947308961 : Int) * (1 : Int) * (14610340575551259167211 : Int) = (4346871728947308961 : Int) * 1328212779595569015201 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P05LogY ^ 2) * q11EdgeS005G019082P05LogH5) = N3.frac (4346871728947308961) (14610340575551259167211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14610340575551259167211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14610340575551259167211 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14610340575551259167211 + (4346871728947308961 : Int) * 9) * (14610340575551259167211 : Int) = (1627718046790198327540 : Int) * 9 * 14610340575551259167211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082P05LogY ^ 2) * q11EdgeS005G019082P05LogH5)) = N3.frac (1627718046790198327540) (14610340575551259167211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14610340575551259167211 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14610340575551259167211 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1627718046790198327540 : Int) * 14610340575551259167211 = (1627718046790198327540 : Int) * 14610340575551259167211 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082P05LogY ^ 2) * q11EdgeS005G019082P05LogH5)) = q11EdgeS005G019082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P05LogY ^ 2) 4 1 q11EdgeS005G019082P05LogH5 q11EdgeS005G019082P05LogH4 q11EdgeS005G019082P05LogH5_exact hBridge32
theorem q11EdgeS005G019082P05LogH3_exact : hsum (q11EdgeS005G019082P05LogY ^ 2) 3 3 = q11EdgeS005G019082P05LogH3 := by
  have hBridge1 : q11EdgeS005G019082P05LogY = N3.frac (2084915281) (36444653649) := by simp only [q11EdgeS005G019082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2084915281 : Int) * (2084915281 : Int) * (1328212779595569015201 : Int) = (4346871728947308961 : Int) * 36444653649 * 36444653649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) = N3.frac (4346871728947308961) (1328212779595569015201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P05LogY ^ 2) = (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) := pow_two q11EdgeS005G019082P05LogY
  have hBridge8 : (q11EdgeS005G019082P05LogY ^ 2) = N3.frac (4346871728947308961) (1328212779595569015201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P05LogH3 = N3.frac (19455169437612891066807238922942739645375991) (135839487466836044806339760644962650618420877) := by simp only [q11EdgeS005G019082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P05LogH4 = N3.frac (1627718046790198327540) (14610340575551259167211) := by simp only [q11EdgeS005G019082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14610340575551259167211 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19405641066690863543762822949280378659774411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4346871728947308961 : Int) * (1627718046790198327540 : Int) * (19405641066690863543762822949280378659774411 : Int) = (7075481560289646149202281951765855085940 : Int) * 1328212779595569015201 * 14610340575551259167211 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P05LogY ^ 2) * q11EdgeS005G019082P05LogH4) = N3.frac (7075481560289646149202281951765855085940) (19405641066690863543762822949280378659774411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19405641066690863543762822949280378659774411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (135839487466836044806339760644962650618420877 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 19405641066690863543762822949280378659774411 + (7075481560289646149202281951765855085940 : Int) * 7) * (135839487466836044806339760644962650618420877 : Int) = (19455169437612891066807238922942739645375991 : Int) * 7 * 19405641066690863543762822949280378659774411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082P05LogY ^ 2) * q11EdgeS005G019082P05LogH4)) = N3.frac (19455169437612891066807238922942739645375991) (135839487466836044806339760644962650618420877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (135839487466836044806339760644962650618420877 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (135839487466836044806339760644962650618420877 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19455169437612891066807238922942739645375991 : Int) * 135839487466836044806339760644962650618420877 = (19455169437612891066807238922942739645375991 : Int) * 135839487466836044806339760644962650618420877 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082P05LogY ^ 2) * q11EdgeS005G019082P05LogH4)) = q11EdgeS005G019082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P05LogY ^ 2) 3 2 q11EdgeS005G019082P05LogH4 q11EdgeS005G019082P05LogH3 q11EdgeS005G019082P05LogH4_exact hBridge32
theorem q11EdgeS005G019082P05LogH2_exact : hsum (q11EdgeS005G019082P05LogY ^ 2) 2 4 = q11EdgeS005G019082P05LogH2 := by
  have hBridge1 : q11EdgeS005G019082P05LogY = N3.frac (2084915281) (36444653649) := by simp only [q11EdgeS005G019082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2084915281 : Int) * (2084915281 : Int) * (1328212779595569015201 : Int) = (4346871728947308961 : Int) * 36444653649 * 36444653649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) = N3.frac (4346871728947308961) (1328212779595569015201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P05LogY ^ 2) = (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) := pow_two q11EdgeS005G019082P05LogY
  have hBridge8 : (q11EdgeS005G019082P05LogY ^ 2) = N3.frac (4346871728947308961) (1328212779595569015201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P05LogH2 = N3.frac (180846588857214959147292536498365278100922930496845923777071528032) (902118716135818815928145878285411782689146620310133691723143756385) := by simp only [q11EdgeS005G019082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P05LogH3 = N3.frac (19455169437612891066807238922942739645375991) (135839487466836044806339760644962650618420877) := by simp only [q11EdgeS005G019082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (135839487466836044806339760644962650618420877 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (180423743227163763185629175657082356537829324062026738344628751277 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4346871728947308961 : Int) * (19455169437612891066807238922942739645375991 : Int) * (180423743227163763185629175657082356537829324062026738344628751277 : Int) = (84569126010239192332672168256584312618721286963837086488555351 : Int) * 1328212779595569015201 * 135839487466836044806339760644962650618420877 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P05LogY ^ 2) * q11EdgeS005G019082P05LogH3) = N3.frac (84569126010239192332672168256584312618721286963837086488555351) (180423743227163763185629175657082356537829324062026738344628751277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (180423743227163763185629175657082356537829324062026738344628751277 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (902118716135818815928145878285411782689146620310133691723143756385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 180423743227163763185629175657082356537829324062026738344628751277 + (84569126010239192332672168256584312618721286963837086488555351 : Int) * 5) * (902118716135818815928145878285411782689146620310133691723143756385 : Int) = (180846588857214959147292536498365278100922930496845923777071528032 : Int) * 5 * 180423743227163763185629175657082356537829324062026738344628751277 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082P05LogY ^ 2) * q11EdgeS005G019082P05LogH3)) = N3.frac (180846588857214959147292536498365278100922930496845923777071528032) (902118716135818815928145878285411782689146620310133691723143756385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (902118716135818815928145878285411782689146620310133691723143756385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (902118716135818815928145878285411782689146620310133691723143756385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (180846588857214959147292536498365278100922930496845923777071528032 : Int) * 902118716135818815928145878285411782689146620310133691723143756385 = (180846588857214959147292536498365278100922930496845923777071528032 : Int) * 902118716135818815928145878285411782689146620310133691723143756385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082P05LogY ^ 2) * q11EdgeS005G019082P05LogH3)) = q11EdgeS005G019082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P05LogY ^ 2) 2 3 q11EdgeS005G019082P05LogH3 q11EdgeS005G019082P05LogH2 q11EdgeS005G019082P05LogH3_exact hBridge32
theorem q11EdgeS005G019082P05LogH1_exact : hsum (q11EdgeS005G019082P05LogY ^ 2) 1 5 = q11EdgeS005G019082P05LogH1 := by
  have hBridge1 : q11EdgeS005G019082P05LogY = N3.frac (2084915281) (36444653649) := by simp only [q11EdgeS005G019082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2084915281 : Int) * (2084915281 : Int) * (1328212779595569015201 : Int) = (4346871728947308961 : Int) * 36444653649 * 36444653649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) = N3.frac (4346871728947308961) (1328212779595569015201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P05LogY ^ 2) = (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) := pow_two q11EdgeS005G019082P05LogY
  have hBridge8 : (q11EdgeS005G019082P05LogY ^ 2) = N3.frac (4346871728947308961) (1328212779595569015201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P05LogH1 = N3.frac (400187986085693987231530823954605055468708890914252371465111922613940768319127444897547) (1198205607483942006307812181678954272553205431521517384714329855264823095644966305808385) := by simp only [q11EdgeS005G019082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P05LogH2 = N3.frac (180846588857214959147292536498365278100922930496845923777071528032) (902118716135818815928145878285411782689146620310133691723143756385) := by simp only [q11EdgeS005G019082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (902118716135818815928145878285411782689146620310133691723143756385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1198205607483942006307812181678954272553205431521517384714329855264823095644966305808385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4346871728947308961 : Int) * (180846588857214959147292536498365278100922930496845923777071528032 : Int) * (1198205607483942006307812181678954272553205431521517384714329855264823095644966305808385 : Int) = (786116924379985128926763394953631284307080407079909893668637525666403104138676294752 : Int) * 1328212779595569015201 * 902118716135818815928145878285411782689146620310133691723143756385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P05LogY ^ 2) * q11EdgeS005G019082P05LogH2) = N3.frac (786116924379985128926763394953631284307080407079909893668637525666403104138676294752) (1198205607483942006307812181678954272553205431521517384714329855264823095644966305808385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1198205607483942006307812181678954272553205431521517384714329855264823095644966305808385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1198205607483942006307812181678954272553205431521517384714329855264823095644966305808385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1198205607483942006307812181678954272553205431521517384714329855264823095644966305808385 + (786116924379985128926763394953631284307080407079909893668637525666403104138676294752 : Int) * 3) * (1198205607483942006307812181678954272553205431521517384714329855264823095644966305808385 : Int) = (400187986085693987231530823954605055468708890914252371465111922613940768319127444897547 : Int) * 3 * 1198205607483942006307812181678954272553205431521517384714329855264823095644966305808385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082P05LogY ^ 2) * q11EdgeS005G019082P05LogH2)) = N3.frac (400187986085693987231530823954605055468708890914252371465111922613940768319127444897547) (1198205607483942006307812181678954272553205431521517384714329855264823095644966305808385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1198205607483942006307812181678954272553205431521517384714329855264823095644966305808385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1198205607483942006307812181678954272553205431521517384714329855264823095644966305808385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (400187986085693987231530823954605055468708890914252371465111922613940768319127444897547 : Int) * 1198205607483942006307812181678954272553205431521517384714329855264823095644966305808385 = (400187986085693987231530823954605055468708890914252371465111922613940768319127444897547 : Int) * 1198205607483942006307812181678954272553205431521517384714329855264823095644966305808385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082P05LogY ^ 2) * q11EdgeS005G019082P05LogH2)) = q11EdgeS005G019082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P05LogY ^ 2) 1 4 q11EdgeS005G019082P05LogH2 q11EdgeS005G019082P05LogH1 q11EdgeS005G019082P05LogH2_exact hBridge32
theorem q11EdgeS005G019082P05LogH0_exact : hsum (q11EdgeS005G019082P05LogY ^ 2) 0 6 = q11EdgeS005G019082P05LogH0 := by
  have hBridge1 : q11EdgeS005G019082P05LogY = N3.frac (2084915281) (36444653649) := by simp only [q11EdgeS005G019082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2084915281 : Int) * (2084915281 : Int) * (1328212779595569015201 : Int) = (4346871728947308961 : Int) * 36444653649 * 36444653649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) = N3.frac (4346871728947308961) (1328212779595569015201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P05LogY ^ 2) = (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) := pow_two q11EdgeS005G019082P05LogY
  have hBridge8 : (q11EdgeS005G019082P05LogY ^ 2) = N3.frac (4346871728947308961) (1328212779595569015201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P05LogH0 = N3.frac (1593211566286224205974121898912813637879525215703951516268588621748343611630360188335077656282145556658279052) (1591472000443243943730462043355996571277222502411112706575346530039472947422727050529871697035041860658260385) := by simp only [q11EdgeS005G019082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P05LogH1 = N3.frac (400187986085693987231530823954605055468708890914252371465111922613940768319127444897547) (1198205607483942006307812181678954272553205431521517384714329855264823095644966305808385) := by simp only [q11EdgeS005G019082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1198205607483942006307812181678954272553205431521517384714329855264823095644966305808385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1591472000443243943730462043355996571277222502411112706575346530039472947422727050529871697035041860658260385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4346871728947308961 : Int) * (400187986085693987231530823954605055468708890914252371465111922613940768319127444897547 : Int) * (1591472000443243943730462043355996571277222502411112706575346530039472947422727050529871697035041860658260385 : Int) = (1739565842980262243659855556817066602302713292838809693242091708870664207633137805205959247103696000018667 : Int) * 1328212779595569015201 * 1198205607483942006307812181678954272553205431521517384714329855264823095644966305808385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P05LogY ^ 2) * q11EdgeS005G019082P05LogH1) = N3.frac (1739565842980262243659855556817066602302713292838809693242091708870664207633137805205959247103696000018667) (1591472000443243943730462043355996571277222502411112706575346530039472947422727050529871697035041860658260385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1591472000443243943730462043355996571277222502411112706575346530039472947422727050529871697035041860658260385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1591472000443243943730462043355996571277222502411112706575346530039472947422727050529871697035041860658260385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1591472000443243943730462043355996571277222502411112706575346530039472947422727050529871697035041860658260385 + (1739565842980262243659855556817066602302713292838809693242091708870664207633137805205959247103696000018667 : Int) * 1) * (1591472000443243943730462043355996571277222502411112706575346530039472947422727050529871697035041860658260385 : Int) = (1593211566286224205974121898912813637879525215703951516268588621748343611630360188335077656282145556658279052 : Int) * 1 * 1591472000443243943730462043355996571277222502411112706575346530039472947422727050529871697035041860658260385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082P05LogY ^ 2) * q11EdgeS005G019082P05LogH1)) = N3.frac (1593211566286224205974121898912813637879525215703951516268588621748343611630360188335077656282145556658279052) (1591472000443243943730462043355996571277222502411112706575346530039472947422727050529871697035041860658260385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1591472000443243943730462043355996571277222502411112706575346530039472947422727050529871697035041860658260385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1591472000443243943730462043355996571277222502411112706575346530039472947422727050529871697035041860658260385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1593211566286224205974121898912813637879525215703951516268588621748343611630360188335077656282145556658279052 : Int) * 1591472000443243943730462043355996571277222502411112706575346530039472947422727050529871697035041860658260385 = (1593211566286224205974121898912813637879525215703951516268588621748343611630360188335077656282145556658279052 : Int) * 1591472000443243943730462043355996571277222502411112706575346530039472947422727050529871697035041860658260385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082P05LogY ^ 2) * q11EdgeS005G019082P05LogH1)) = q11EdgeS005G019082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P05LogY ^ 2) 0 5 q11EdgeS005G019082P05LogH1 q11EdgeS005G019082P05LogH0 q11EdgeS005G019082P05LogH1_exact hBridge32
theorem q11EdgeS005G019082P05LogP0_exact : (q11EdgeS005G019082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G019082P05LogP0 := by
  have hBridge1 : q11EdgeS005G019082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G019082P05LogP1_exact : (q11EdgeS005G019082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G019082P05LogP1 := by
  have hBridge1 : q11EdgeS005G019082P05LogP1 = N3.frac (4346871728947308961) (1328212779595569015201) := by simp only [q11EdgeS005G019082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P05LogY = N3.frac (2084915281) (36444653649) := by simp only [q11EdgeS005G019082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2084915281 : Int) * (2084915281 : Int) * (1328212779595569015201 : Int) = (4346871728947308961 : Int) * 36444653649 * 36444653649 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) = N3.frac (4346871728947308961) (1328212779595569015201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P05LogY ^ 2) = (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) := pow_two q11EdgeS005G019082P05LogY
  have hBridge10 : (q11EdgeS005G019082P05LogY ^ 2) = N3.frac (4346871728947308961) (1328212779595569015201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4346871728947308961 : Int) * (1328212779595569015201 : Int) = (4346871728947308961 : Int) * 1 * 1328212779595569015201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P05LogP0 * (q11EdgeS005G019082P05LogY ^ 2)) = N3.frac (4346871728947308961) (1328212779595569015201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4346871728947308961 : Int) * 1328212779595569015201 = (4346871728947308961 : Int) * 1328212779595569015201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P05LogP0 * (q11EdgeS005G019082P05LogY ^ 2)) = q11EdgeS005G019082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P05LogY ^ 2) 0 q11EdgeS005G019082P05LogP0 q11EdgeS005G019082P05LogP1 q11EdgeS005G019082P05LogP0_exact hBridge19
theorem q11EdgeS005G019082P05LogP2_exact : (q11EdgeS005G019082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G019082P05LogP2 := by
  have hBridge1 : q11EdgeS005G019082P05LogP2 = N3.frac (18895293827921367065401303483590899521) (1764149187880987594887529359025488969070401) := by simp only [q11EdgeS005G019082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P05LogP1 = N3.frac (4346871728947308961) (1328212779595569015201) := by simp only [q11EdgeS005G019082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P05LogY = N3.frac (2084915281) (36444653649) := by simp only [q11EdgeS005G019082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2084915281 : Int) * (2084915281 : Int) * (1328212779595569015201 : Int) = (4346871728947308961 : Int) * 36444653649 * 36444653649 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) = N3.frac (4346871728947308961) (1328212779595569015201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P05LogY ^ 2) = (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) := pow_two q11EdgeS005G019082P05LogY
  have hBridge10 : (q11EdgeS005G019082P05LogY ^ 2) = N3.frac (4346871728947308961) (1328212779595569015201) := hBridge9.trans hBridge8
  have hInt11 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1764149187880987594887529359025488969070401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4346871728947308961 : Int) * (4346871728947308961 : Int) * (1764149187880987594887529359025488969070401 : Int) = (18895293827921367065401303483590899521 : Int) * 1328212779595569015201 * 1328212779595569015201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P05LogP1 * (q11EdgeS005G019082P05LogY ^ 2)) = N3.frac (18895293827921367065401303483590899521) (1764149187880987594887529359025488969070401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1764149187880987594887529359025488969070401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1764149187880987594887529359025488969070401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18895293827921367065401303483590899521 : Int) * 1764149187880987594887529359025488969070401 = (18895293827921367065401303483590899521 : Int) * 1764149187880987594887529359025488969070401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P05LogP1 * (q11EdgeS005G019082P05LogY ^ 2)) = q11EdgeS005G019082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P05LogY ^ 2) 1 q11EdgeS005G019082P05LogP1 q11EdgeS005G019082P05LogP2 q11EdgeS005G019082P05LogP1_exact hBridge19
theorem q11EdgeS005G019082P05LogP3_exact : (q11EdgeS005G019082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G019082P05LogP3 := by
  have hBridge1 : q11EdgeS005G019082P05LogP3 = N3.frac (82135418550743968667621156111594120897009817862293907681) (2343165496456672249164015268273796838153627585221126472008165601) := by simp only [q11EdgeS005G019082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P05LogP2 = N3.frac (18895293827921367065401303483590899521) (1764149187880987594887529359025488969070401) := by simp only [q11EdgeS005G019082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P05LogY = N3.frac (2084915281) (36444653649) := by simp only [q11EdgeS005G019082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2084915281 : Int) * (2084915281 : Int) * (1328212779595569015201 : Int) = (4346871728947308961 : Int) * 36444653649 * 36444653649 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) = N3.frac (4346871728947308961) (1328212779595569015201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P05LogY ^ 2) = (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) := pow_two q11EdgeS005G019082P05LogY
  have hBridge10 : (q11EdgeS005G019082P05LogY ^ 2) = N3.frac (4346871728947308961) (1328212779595569015201) := hBridge9.trans hBridge8
  have hInt11 : (1764149187880987594887529359025488969070401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2343165496456672249164015268273796838153627585221126472008165601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18895293827921367065401303483590899521 : Int) * (4346871728947308961 : Int) * (2343165496456672249164015268273796838153627585221126472008165601 : Int) = (82135418550743968667621156111594120897009817862293907681 : Int) * 1764149187880987594887529359025488969070401 * 1328212779595569015201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P05LogP2 * (q11EdgeS005G019082P05LogY ^ 2)) = N3.frac (82135418550743968667621156111594120897009817862293907681) (2343165496456672249164015268273796838153627585221126472008165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2343165496456672249164015268273796838153627585221126472008165601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2343165496456672249164015268273796838153627585221126472008165601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (82135418550743968667621156111594120897009817862293907681 : Int) * 2343165496456672249164015268273796838153627585221126472008165601 = (82135418550743968667621156111594120897009817862293907681 : Int) * 2343165496456672249164015268273796838153627585221126472008165601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P05LogP2 * (q11EdgeS005G019082P05LogY ^ 2)) = q11EdgeS005G019082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P05LogY ^ 2) 2 q11EdgeS005G019082P05LogP2 q11EdgeS005G019082P05LogP3 q11EdgeS005G019082P05LogP2_exact hBridge19
theorem q11EdgeS005G019082P05LogP4_exact : (q11EdgeS005G019082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G019082P05LogP4 := by
  have hBridge1 : q11EdgeS005G019082P05LogP4 = N3.frac (357032128843483308776405627251703648875919003724689543091109825529918029441) (3112222357101148068331979692672608500138195926029915284972285338350189858818094300801) := by simp only [q11EdgeS005G019082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P05LogP3 = N3.frac (82135418550743968667621156111594120897009817862293907681) (2343165496456672249164015268273796838153627585221126472008165601) := by simp only [q11EdgeS005G019082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P05LogY = N3.frac (2084915281) (36444653649) := by simp only [q11EdgeS005G019082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2084915281 : Int) * (2084915281 : Int) * (1328212779595569015201 : Int) = (4346871728947308961 : Int) * 36444653649 * 36444653649 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) = N3.frac (4346871728947308961) (1328212779595569015201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P05LogY ^ 2) = (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) := pow_two q11EdgeS005G019082P05LogY
  have hBridge10 : (q11EdgeS005G019082P05LogY ^ 2) = N3.frac (4346871728947308961) (1328212779595569015201) := hBridge9.trans hBridge8
  have hInt11 : (2343165496456672249164015268273796838153627585221126472008165601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3112222357101148068331979692672608500138195926029915284972285338350189858818094300801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (82135418550743968667621156111594120897009817862293907681 : Int) * (4346871728947308961 : Int) * (3112222357101148068331979692672608500138195926029915284972285338350189858818094300801 : Int) = (357032128843483308776405627251703648875919003724689543091109825529918029441 : Int) * 2343165496456672249164015268273796838153627585221126472008165601 * 1328212779595569015201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P05LogP3 * (q11EdgeS005G019082P05LogY ^ 2)) = N3.frac (357032128843483308776405627251703648875919003724689543091109825529918029441) (3112222357101148068331979692672608500138195926029915284972285338350189858818094300801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3112222357101148068331979692672608500138195926029915284972285338350189858818094300801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3112222357101148068331979692672608500138195926029915284972285338350189858818094300801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (357032128843483308776405627251703648875919003724689543091109825529918029441 : Int) * 3112222357101148068331979692672608500138195926029915284972285338350189858818094300801 = (357032128843483308776405627251703648875919003724689543091109825529918029441 : Int) * 3112222357101148068331979692672608500138195926029915284972285338350189858818094300801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P05LogP3 * (q11EdgeS005G019082P05LogY ^ 2)) = q11EdgeS005G019082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P05LogY ^ 2) 3 q11EdgeS005G019082P05LogP3 q11EdgeS005G019082P05LogP4 q11EdgeS005G019082P05LogP3_exact hBridge19
theorem q11EdgeS005G019082P05LogP5_exact : (q11EdgeS005G019082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G019082P05LogP5 := by
  have hBridge1 : q11EdgeS005G019082P05LogP5 = N3.frac (1551972867195610666978390199418355927199535966405335319778573809852217277494192466932921120801) (4133693507644789464234966346379211873447331175093799237858042935167462201097992339038627784506602235476001) := by simp only [q11EdgeS005G019082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P05LogP4 = N3.frac (357032128843483308776405627251703648875919003724689543091109825529918029441) (3112222357101148068331979692672608500138195926029915284972285338350189858818094300801) := by simp only [q11EdgeS005G019082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P05LogY = N3.frac (2084915281) (36444653649) := by simp only [q11EdgeS005G019082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2084915281 : Int) * (2084915281 : Int) * (1328212779595569015201 : Int) = (4346871728947308961 : Int) * 36444653649 * 36444653649 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) = N3.frac (4346871728947308961) (1328212779595569015201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P05LogY ^ 2) = (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) := pow_two q11EdgeS005G019082P05LogY
  have hBridge10 : (q11EdgeS005G019082P05LogY ^ 2) = N3.frac (4346871728947308961) (1328212779595569015201) := hBridge9.trans hBridge8
  have hInt11 : (3112222357101148068331979692672608500138195926029915284972285338350189858818094300801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4133693507644789464234966346379211873447331175093799237858042935167462201097992339038627784506602235476001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (357032128843483308776405627251703648875919003724689543091109825529918029441 : Int) * (4346871728947308961 : Int) * (4133693507644789464234966346379211873447331175093799237858042935167462201097992339038627784506602235476001 : Int) = (1551972867195610666978390199418355927199535966405335319778573809852217277494192466932921120801 : Int) * 3112222357101148068331979692672608500138195926029915284972285338350189858818094300801 * 1328212779595569015201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P05LogP4 * (q11EdgeS005G019082P05LogY ^ 2)) = N3.frac (1551972867195610666978390199418355927199535966405335319778573809852217277494192466932921120801) (4133693507644789464234966346379211873447331175093799237858042935167462201097992339038627784506602235476001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4133693507644789464234966346379211873447331175093799237858042935167462201097992339038627784506602235476001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4133693507644789464234966346379211873447331175093799237858042935167462201097992339038627784506602235476001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1551972867195610666978390199418355927199535966405335319778573809852217277494192466932921120801 : Int) * 4133693507644789464234966346379211873447331175093799237858042935167462201097992339038627784506602235476001 = (1551972867195610666978390199418355927199535966405335319778573809852217277494192466932921120801 : Int) * 4133693507644789464234966346379211873447331175093799237858042935167462201097992339038627784506602235476001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P05LogP4 * (q11EdgeS005G019082P05LogY ^ 2)) = q11EdgeS005G019082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P05LogY ^ 2) 4 q11EdgeS005G019082P05LogP4 q11EdgeS005G019082P05LogP5 q11EdgeS005G019082P05LogP4_exact hBridge19
theorem q11EdgeS005G019082P05LogP6_exact : (q11EdgeS005G019082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G019082P05LogP6 := by
  have hBridge1 : q11EdgeS005G019082P05LogP6 = N3.frac (6746226980505896458306852469499749253448474664810093945922890820843894647525551431390561841848191977768950797761) (5490424543785043330652220386029208908043720317772223940275833325312810788032682209081529116265605355746185215081846021039691201) := by simp only [q11EdgeS005G019082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P05LogP5 = N3.frac (1551972867195610666978390199418355927199535966405335319778573809852217277494192466932921120801) (4133693507644789464234966346379211873447331175093799237858042935167462201097992339038627784506602235476001) := by simp only [q11EdgeS005G019082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P05LogY = N3.frac (2084915281) (36444653649) := by simp only [q11EdgeS005G019082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2084915281 : Int) * (2084915281 : Int) * (1328212779595569015201 : Int) = (4346871728947308961 : Int) * 36444653649 * 36444653649 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) = N3.frac (4346871728947308961) (1328212779595569015201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P05LogY ^ 2) = (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) := pow_two q11EdgeS005G019082P05LogY
  have hBridge10 : (q11EdgeS005G019082P05LogY ^ 2) = N3.frac (4346871728947308961) (1328212779595569015201) := hBridge9.trans hBridge8
  have hInt11 : (4133693507644789464234966346379211873447331175093799237858042935167462201097992339038627784506602235476001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5490424543785043330652220386029208908043720317772223940275833325312810788032682209081529116265605355746185215081846021039691201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1551972867195610666978390199418355927199535966405335319778573809852217277494192466932921120801 : Int) * (4346871728947308961 : Int) * (5490424543785043330652220386029208908043720317772223940275833325312810788032682209081529116265605355746185215081846021039691201 : Int) = (6746226980505896458306852469499749253448474664810093945922890820843894647525551431390561841848191977768950797761 : Int) * 4133693507644789464234966346379211873447331175093799237858042935167462201097992339038627784506602235476001 * 1328212779595569015201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P05LogP5 * (q11EdgeS005G019082P05LogY ^ 2)) = N3.frac (6746226980505896458306852469499749253448474664810093945922890820843894647525551431390561841848191977768950797761) (5490424543785043330652220386029208908043720317772223940275833325312810788032682209081529116265605355746185215081846021039691201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5490424543785043330652220386029208908043720317772223940275833325312810788032682209081529116265605355746185215081846021039691201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5490424543785043330652220386029208908043720317772223940275833325312810788032682209081529116265605355746185215081846021039691201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6746226980505896458306852469499749253448474664810093945922890820843894647525551431390561841848191977768950797761 : Int) * 5490424543785043330652220386029208908043720317772223940275833325312810788032682209081529116265605355746185215081846021039691201 = (6746226980505896458306852469499749253448474664810093945922890820843894647525551431390561841848191977768950797761 : Int) * 5490424543785043330652220386029208908043720317772223940275833325312810788032682209081529116265605355746185215081846021039691201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P05LogP5 * (q11EdgeS005G019082P05LogY ^ 2)) = q11EdgeS005G019082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P05LogY ^ 2) 5 q11EdgeS005G019082P05LogP5 q11EdgeS005G019082P05LogP6 q11EdgeS005G019082P05LogP5_exact hBridge19
def q11EdgeS005G019082P05LogPositive : QI := ⟨((125938598427 : Rat) / 1099511627776), ((125938598429 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G019082P05LogPositive_exact : logPos q11EdgeS005G019082P05LogArgument q11EdgeS005G019082P05LogK = q11EdgeS005G019082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G019082P05LogArgument q11EdgeS005G019082P05LogK q11EdgeS005G019082P05LogDown q11EdgeS005G019082P05LogUp q11EdgeS005G019082P05LogY q11EdgeS005G019082P05LogH0 q11EdgeS005G019082P05LogP6 q11EdgeS005G019082P05LogPositive
    q11EdgeS005G019082P05LogDown_exact q11EdgeS005G019082P05LogUp_exact q11EdgeS005G019082P05LogY_exact q11EdgeS005G019082P05LogH0_exact q11EdgeS005G019082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P05LogDown = N3.frac (19264784465) (17179869184) := by simp only [q11EdgeS005G019082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082P05LogUp = N3.frac (1232946205761) (1099511627776) := by simp only [q11EdgeS005G019082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082P05LogY = N3.frac (2084915281) (36444653649) := by simp only [q11EdgeS005G019082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G019082P05LogH0 = N3.frac (1593211566286224205974121898912813637879525215703951516268588621748343611630360188335077656282145556658279052) (1591472000443243943730462043355996571277222502411112706575346530039472947422727050529871697035041860658260385) := by simp only [q11EdgeS005G019082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082P05LogP6 = N3.frac (6746226980505896458306852469499749253448474664810093945922890820843894647525551431390561841848191977768950797761) (5490424543785043330652220386029208908043720317772223940275833325312810788032682209081529116265605355746185215081846021039691201) := by simp only [q11EdgeS005G019082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (17179869184 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 17179869184 < (19264784465 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G019082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (36444653649 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 36444653649 ≤ (2084915281 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G019082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1591472000443243943730462043355996571277222502411112706575346530039472947422727050529871697035041860658260385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (58000645848235200011273534180850116647429915663082069999841469209442565867326474547624495926849960827906818882182394865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2084915281 : Int) * (1593211566286224205974121898912813637879525215703951516268588621748343611630360188335077656282145556658279052 : Int) * (58000645848235200011273534180850116647429915663082069999841469209442565867326474547624495926849960827906818882182394865 : Int) = (3321711140416093266827538237600062440320222559245989688351500517785850532326867280193841353904310918543097290676993612 : Int) * 36444653649 * 1591472000443243943730462043355996571277222502411112706575346530039472947422727050529871697035041860658260385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogH0) = N3.frac (3321711140416093266827538237600062440320222559245989688351500517785850532326867280193841353904310918543097290676993612) (58000645848235200011273534180850116647429915663082069999841469209442565867326474547624495926849960827906818882182394865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (58000645848235200011273534180850116647429915663082069999841469209442565867326474547624495926849960827906818882182394865 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (58000645848235200011273534180850116647429915663082069999841469209442565867326474547624495926849960827906818882182394865 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (3321711140416093266827538237600062440320222559245989688351500517785850532326867280193841353904310918543097290676993612 : Int) * (58000645848235200011273534180850116647429915663082069999841469209442565867326474547624495926849960827906818882182394865 : Int) = (6643422280832186533655076475200124880640445118491979376703001035571701064653734560387682707808621837086194581353987224 : Int) * 1 * 58000645848235200011273534180850116647429915663082069999841469209442565867326474547624495926849960827906818882182394865 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogH0)) = N3.frac (6643422280832186533655076475200124880640445118491979376703001035571701064653734560387682707808621837086194581353987224) (58000645848235200011273534180850116647429915663082069999841469209442565867326474547624495926849960827906818882182394865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (5490424543785043330652220386029208908043720317772223940275833325312810788032682209081529116265605355746185215081846021039691201 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (200096620884214739692077557241651597051118877130632920775818807065877333752521857202460531045609039481489152116662449424340312702357842449 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2084915281 : Int) * (6746226980505896458306852469499749253448474664810093945922890820843894647525551431390561841848191977768950797761 : Int) * (200096620884214739692077557241651597051118877130632920775818807065877333752521857202460531045609039481489152116662449424340312702357842449 : Int) = (14065311720751232636527736100672613644183066774803917830900222720072069266180131017257605463244800736672097805589049485841 : Int) * 36444653649 * 5490424543785043330652220386029208908043720317772223940275833325312810788032682209081529116265605355746185215081846021039691201 := by decide +kernel
  have hBridge31 : (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogP6) = N3.frac (14065311720751232636527736100672613644183066774803917830900222720072069266180131017257605463244800736672097805589049485841) (200096620884214739692077557241651597051118877130632920775818807065877333752521857202460531045609039481489152116662449424340312702357842449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (36444653649 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (2084915281 : Int) * (2084915281 : Int) * (1328212779595569015201 : Int) = (4346871728947308961 : Int) * 36444653649 * 36444653649 := by decide +kernel
  have hBridge36 : (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) = N3.frac (4346871728947308961) (1328212779595569015201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G019082P05LogY ^ 2) = (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogY) := pow_two q11EdgeS005G019082P05LogY
  have hBridge38 : (q11EdgeS005G019082P05LogY ^ 2) = N3.frac (4346871728947308961) (1328212779595569015201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1328212779595569015201 - (4346871728947308961 : Int) * 1) * (1328212779595569015201 : Int) = (1323865907866621706240 : Int) * 1 * 1328212779595569015201 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G019082P05LogY ^ 2)) = N3.frac (1323865907866621706240) (1328212779595569015201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (200096620884214739692077557241651597051118877130632920775818807065877333752521857202460531045609039481489152116662449424340312702357842449 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1328212779595569015201 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (199441760188894275533170412155906958788750372314125696203992470056064898706885572060595773597930654138436298628838682350111491241027829760 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1323865907866621706240 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (14065311720751232636527736100672613644183066774803917830900222720072069266180131017257605463244800736672097805589049485841 : Int) * 1328212779595569015201 * (199441760188894275533170412155906958788750372314125696203992470056064898706885572060595773597930654138436298628838682350111491241027829760 : Int) = (14065311720751232636527736100672613644183066774803917830900222720072069266180131017257605463244800736672097805589049485841 : Int) * 200096620884214739692077557241651597051118877130632920775818807065877333752521857202460531045609039481489152116662449424340312702357842449 * (1323865907866621706240 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogP6) / ((1 : Rat) - (q11EdgeS005G019082P05LogY ^ 2))) = N3.frac (14065311720751232636527736100672613644183066774803917830900222720072069266180131017257605463244800736672097805589049485841) (199441760188894275533170412155906958788750372314125696203992470056064898706885572060595773597930654138436298628838682350111491241027829760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (199441760188894275533170412155906958788750372314125696203992470056064898706885572060595773597930654138436298628838682350111491241027829760 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (99720880094447137766585206077953479394375186157062848101996235028032449353442786030297886798965327069218149314419341175055745620513914880 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (14065311720751232636527736100672613644183066774803917830900222720072069266180131017257605463244800736672097805589049485841 : Int) * (99720880094447137766585206077953479394375186157062848101996235028032449353442786030297886798965327069218149314419341175055745620513914880 : Int) = (14065311720751232636527736100672613644183066774803917830900222720072069266180131017257605463244800736672097805589049485841 : Int) * 1 * 199441760188894275533170412155906958788750372314125696203992470056064898706885572060595773597930654138436298628838682350111491241027829760 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogP6) / ((1 : Rat) - (q11EdgeS005G019082P05LogY ^ 2)))) = N3.frac (14065311720751232636527736100672613644183066774803917830900222720072069266180131017257605463244800736672097805589049485841) (99720880094447137766585206077953479394375186157062848101996235028032449353442786030297886798965327069218149314419341175055745620513914880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G019082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G019082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G019082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G019082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1232946205761 : Int) * 17179869184 - (19264784465 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := by decide +kernel
  have hBridge70 : (q11EdgeS005G019082P05LogUp - q11EdgeS005G019082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1232946205760 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (19264784465 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 17179869184 * (1232946205760 : Int) = (1 : Int) * 1099511627776 * (19264784465 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G019082P05LogUp - q11EdgeS005G019082P05LogDown) / q11EdgeS005G019082P05LogDown) = N3.frac (1) (1232946205760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (58000645848235200011273534180850116647429915663082069999841469209442565867326474547624495926849960827906818882182394865 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (99720880094447137766585206077953479394375186157062848101996235028032449353442786030297886798965327069218149314419341175055745620513914880 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2559502589090809869342353622667472637788963111364613101284570032386166200071698174777645761173443394776599165736763090159764137593190481920 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((6643422280832186533655076475200124880640445118491979376703001035571701064653734560387682707808621837086194581353987224 : Int) * 99720880094447137766585206077953479394375186157062848101996235028032449353442786030297886798965327069218149314419341175055745620513914880 - (14065311720751232636527736100672613644183066774803917830900222720072069266180131017257605463244800736672097805589049485841 : Int) * 58000645848235200011273534180850116647429915663082069999841469209442565867326474547624495926849960827906818882182394865) * (2559502589090809869342353622667472637788963111364613101284570032386166200071698174777645761173443394776599165736763090159764137593190481920 : Int) = (293166675638507815405602026848405325461371645642843320711446489325186198783160733324699829347054124884625525198822520163116558730731232673 : Int) * 58000645848235200011273534180850116647429915663082069999841469209442565867326474547624495926849960827906818882182394865 * 99720880094447137766585206077953479394375186157062848101996235028032449353442786030297886798965327069218149314419341175055745620513914880 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogP6) / ((1 : Rat) - (q11EdgeS005G019082P05LogY ^ 2))))) = N3.frac (293166675638507815405602026848405325461371645642843320711446489325186198783160733324699829347054124884625525198822520163116558730731232673) (2559502589090809869342353622667472637788963111364613101284570032386166200071698174777645761173443394776599165736763090159764137593190481920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G019082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2559502589090809869342353622667472637788963111364613101284570032386166200071698174777645761173443394776599165736763090159764137593190481920 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2559502589090809869342353622667472637788963111364613101284570032386166200071698174777645761173443394776599165736763090159764137593190481920 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((293166675638507815405602026848405325461371645642843320711446489325186198783160733324699829347054124884625525198822520163116558730731232673 : Int) * 1 + (0 : Int) * 2559502589090809869342353622667472637788963111364613101284570032386166200071698174777645761173443394776599165736763090159764137593190481920) * (2559502589090809869342353622667472637788963111364613101284570032386166200071698174777645761173443394776599165736763090159764137593190481920 : Int) = (293166675638507815405602026848405325461371645642843320711446489325186198783160733324699829347054124884625525198822520163116558730731232673 : Int) * 2559502589090809869342353622667472637788963111364613101284570032386166200071698174777645761173443394776599165736763090159764137593190481920 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogP6) / ((1 : Rat) - (q11EdgeS005G019082P05LogY ^ 2))))) + ((q11EdgeS005G019082P05LogK : Rat) * L2.lo)) = N3.frac (293166675638507815405602026848405325461371645642843320711446489325186198783160733324699829347054124884625525198822520163116558730731232673) (2559502589090809869342353622667472637788963111364613101284570032386166200071698174777645761173443394776599165736763090159764137593190481920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (58000645848235200011273534180850116647429915663082069999841469209442565867326474547624495926849960827906818882182394865 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (99720880094447137766585206077953479394375186157062848101996235028032449353442786030297886798965327069218149314419341175055745620513914880 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7678507767272429608027060868002417913366889334093839303853710097158498600215094524332937283520330184329797497210289270479292412779571445760 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((6643422280832186533655076475200124880640445118491979376703001035571701064653734560387682707808621837086194581353987224 : Int) * 99720880094447137766585206077953479394375186157062848101996235028032449353442786030297886798965327069218149314419341175055745620513914880 + (14065311720751232636527736100672613644183066774803917830900222720072069266180131017257605463244800736672097805589049485841 : Int) * 58000645848235200011273534180850116647429915663082069999841469209442565867326474547624495926849960827906818882182394865) * (7678507767272429608027060868002417913366889334093839303853710097158498600215094524332937283520330184329797497210289270479292412779571445760 : Int) = (879500026915525612274811076235042001655474440511031166326622787778904554983781091072766479781339032325117915295781007992411736905814517533 : Int) * 58000645848235200011273534180850116647429915663082069999841469209442565867326474547624495926849960827906818882182394865 * 99720880094447137766585206077953479394375186157062848101996235028032449353442786030297886798965327069218149314419341175055745620513914880 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogP6) / ((1 : Rat) - (q11EdgeS005G019082P05LogY ^ 2))))) = N3.frac (879500026915525612274811076235042001655474440511031166326622787778904554983781091072766479781339032325117915295781007992411736905814517533) (7678507767272429608027060868002417913366889334093839303853710097158498600215094524332937283520330184329797497210289270479292412779571445760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7678507767272429608027060868002417913366889334093839303853710097158498600215094524332937283520330184329797497210289270479292412779571445760 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1232946205760 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (7678507767272429608027060868002417913366889334093839303853710097158498600215094524332937283520330184329797497210289270479292412779571445760 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((879500026915525612274811076235042001655474440511031166326622787778904554983781091072766479781339032325117915295781007992411736905814517533 : Int) * 1232946205760 + (1 : Int) * 7678507767272429608027060868002417913366889334093839303853710097158498600215094524332937283520330184329797497210289270479292412779571445760) * (7678507767272429608027060868002417913366889334093839303853710097158498600215094524332937283520330184329797497210289270479292412779571445760 : Int) = (879500026921753384201437285319152968170901675522993582582247178909237100869759760942528806859764622437475560047149529773270953482117850909 : Int) * 7678507767272429608027060868002417913366889334093839303853710097158498600215094524332937283520330184329797497210289270479292412779571445760 * 1232946205760 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogP6) / ((1 : Rat) - (q11EdgeS005G019082P05LogY ^ 2))))) + ((q11EdgeS005G019082P05LogUp - q11EdgeS005G019082P05LogDown) / q11EdgeS005G019082P05LogDown)) = N3.frac (879500026921753384201437285319152968170901675522993582582247178909237100869759760942528806859764622437475560047149529773270953482117850909) (7678507767272429608027060868002417913366889334093839303853710097158498600215094524332937283520330184329797497210289270479292412779571445760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G019082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7678507767272429608027060868002417913366889334093839303853710097158498600215094524332937283520330184329797497210289270479292412779571445760 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (7678507767272429608027060868002417913366889334093839303853710097158498600215094524332937283520330184329797497210289270479292412779571445760 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((879500026921753384201437285319152968170901675522993582582247178909237100869759760942528806859764622437475560047149529773270953482117850909 : Int) * 1 + (0 : Int) * 7678507767272429608027060868002417913366889334093839303853710097158498600215094524332937283520330184329797497210289270479292412779571445760) * (7678507767272429608027060868002417913366889334093839303853710097158498600215094524332937283520330184329797497210289270479292412779571445760 : Int) = (879500026921753384201437285319152968170901675522993582582247178909237100869759760942528806859764622437475560047149529773270953482117850909 : Int) * 7678507767272429608027060868002417913366889334093839303853710097158498600215094524332937283520330184329797497210289270479292412779571445760 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogP6) / ((1 : Rat) - (q11EdgeS005G019082P05LogY ^ 2))))) + ((q11EdgeS005G019082P05LogUp - q11EdgeS005G019082P05LogDown) / q11EdgeS005G019082P05LogDown)) + ((q11EdgeS005G019082P05LogK : Rat) * L2.hi)) = N3.frac (879500026921753384201437285319152968170901675522993582582247178909237100869759760942528806859764622437475560047149529773270953482117850909) (7678507767272429608027060868002417913366889334093839303853710097158498600215094524332937283520330184329797497210289270479292412779571445760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2559502589090809869342353622667472637788963111364613101284570032386166200071698174777645761173443394776599165736763090159764137593190481920 : Nat) := by decide +kernel
  have hInt113 : (125938598427 : Int) * 2559502589090809869342353622667472637788963111364613101284570032386166200071698174777645761173443394776599165736763090159764137593190481920 ≤ (293166675638507815405602026848405325461371645642843320711446489325186198783160733324699829347054124884625525198822520163116558730731232673 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (293166675638507815405602026848405325461371645642843320711446489325186198783160733324699829347054124884625525198822520163116558730731232673 : Int) * 1099511627776 < ((125938598427 : Int)+1) * 2559502589090809869342353622667472637788963111364613101284570032386166200071698174777645761173443394776599165736763090159764137593190481920 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogP6) / ((1 : Rat) - (q11EdgeS005G019082P05LogY ^ 2))))) + ((q11EdgeS005G019082P05LogK : Rat) * L2.lo))) = N3.frac (125938598427) 1099511627776 := root129_rdn_cert (125938598427 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7678507767272429608027060868002417913366889334093839303853710097158498600215094524332937283520330184329797497210289270479292412779571445760 : Nat) := by decide +kernel
  have hInt117 : ((125938598429 : Int)-1) * 7678507767272429608027060868002417913366889334093839303853710097158498600215094524332937283520330184329797497210289270479292412779571445760 < (879500026921753384201437285319152968170901675522993582582247178909237100869759760942528806859764622437475560047149529773270953482117850909 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (879500026921753384201437285319152968170901675522993582582247178909237100869759760942528806859764622437475560047149529773270953482117850909 : Int) * 1099511627776 ≤ (125938598429 : Int) * 7678507767272429608027060868002417913366889334093839303853710097158498600215094524332937283520330184329797497210289270479292412779571445760 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogP6) / ((1 : Rat) - (q11EdgeS005G019082P05LogY ^ 2))))) + ((q11EdgeS005G019082P05LogUp - q11EdgeS005G019082P05LogDown) / q11EdgeS005G019082P05LogDown)) + ((q11EdgeS005G019082P05LogK : Rat) * L2.hi))) = N3.frac (125938598429) 1099511627776 := root129_rup_cert (125938598429 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G019082P05LogPositive.lo = N3.frac (125938598427) (1099511627776) := by simp only [q11EdgeS005G019082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G019082P05LogPositive.hi = N3.frac (125938598429) (1099511627776) := by simp only [q11EdgeS005G019082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (125938598427 : Int) * 1099511627776 = (125938598427 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogP6) / ((1 : Rat) - (q11EdgeS005G019082P05LogY ^ 2))))) + ((q11EdgeS005G019082P05LogK : Rat) * L2.lo))) = q11EdgeS005G019082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (125938598429 : Int) * 1099511627776 = (125938598429 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082P05LogY * q11EdgeS005G019082P05LogP6) / ((1 : Rat) - (q11EdgeS005G019082P05LogY ^ 2))))) + ((q11EdgeS005G019082P05LogUp - q11EdgeS005G019082P05LogDown) / q11EdgeS005G019082P05LogDown)) + ((q11EdgeS005G019082P05LogK : Rat) * L2.hi))) = q11EdgeS005G019082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G019082P05LogValue : QI := ⟨((125938598427 : Rat) / 1099511627776), ((125938598429 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G019082P05LogValue_exact : logI q11EdgeS005G019082P05LogArgument = q11EdgeS005G019082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G019082P05LogArgument q11EdgeS005G019082P05LogK q11EdgeS005G019082P05LogPositive q11EdgeS005G019082P05LogValue q11EdgeS005G019082P05LogK_exact q11EdgeS005G019082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P05LogArgument = N3.frac (31652936829362566887146576128931593435129) (28227324058859227128340210835341506250000) := by simp only [q11EdgeS005G019082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28227324058859227128340210835341506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28227324058859227128340210835341506250000 < (31652936829362566887146576128931593435129 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G019082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P05LogPositive.lo = N3.frac (125938598427) (1099511627776) := by simp only [q11EdgeS005G019082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G019082P05LogPositive.hi = N3.frac (125938598429) (1099511627776) := by simp only [q11EdgeS005G019082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G019082P05LogValue.lo = N3.frac (125938598427) (1099511627776) := by simp only [q11EdgeS005G019082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G019082P05LogValue.hi = N3.frac (125938598429) (1099511627776) := by simp only [q11EdgeS005G019082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (125938598427 : Int) * 1099511627776 = (125938598427 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082P05LogPositive.lo = q11EdgeS005G019082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (125938598429 : Int) * 1099511627776 = (125938598429 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G019082P05LogPositive.hi = q11EdgeS005G019082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G019082P05AtanMagnitude : Rat := ((72376554538124770123 : Rat) / 162525601621875000000)
def q11EdgeS005G019082P05AtanReduced : Rat := ((72376554538124770123 : Rat) / 162525601621875000000)
def q11EdgeS005G019082P05AtanRatio : Rat := ((-17772492545625459754 : Rat) / 397427757781874770123)
def q11EdgeS005G019082P05AtanDown : Rat := ((-49168840943 : Rat) / 1099511627776)
def q11EdgeS005G019082P05AtanUp : Rat := ((-24584420471 : Rat) / 549755813888)
def q11EdgeS005G019082P05AtanIndex : Nat := 2
theorem q11EdgeS005G019082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G019082P05AtanArgument = q11EdgeS005G019082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G019082P05AtanArgument = N3.frac (-72376554538124770123) (162525601621875000000) := by simp only [q11EdgeS005G019082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (162525601621875000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-72376554538124770123 : Int) * 1 < (0 : Int) * 162525601621875000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G019082P05AtanArgument) = N3.frac (72376554538124770123) (162525601621875000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-72376554538124770123) (162525601621875000000))
  have hBridge8 : q11EdgeS005G019082P05AtanMagnitude = N3.frac (72376554538124770123) (162525601621875000000) := by simp only [q11EdgeS005G019082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (72376554538124770123 : Int) * 162525601621875000000 = (72376554538124770123 : Int) * 162525601621875000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G019082P05AtanArgument) = q11EdgeS005G019082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G019082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G019082P05AtanMagnitude = q11EdgeS005G019082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G019082P05AtanMagnitude = N3.frac (72376554538124770123) (162525601621875000000) := by simp only [q11EdgeS005G019082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (162525601621875000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (72376554538124770123 : Int) * 1 ≤ (1 : Int) * 162525601621875000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082P05AtanReduced = N3.frac (72376554538124770123) (162525601621875000000) := by simp only [q11EdgeS005G019082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (72376554538124770123 : Int) * 162525601621875000000 = (72376554538124770123 : Int) * 162525601621875000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082P05AtanMagnitude = q11EdgeS005G019082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082P05AtanIndex_exact : atIdx q11EdgeS005G019082P05AtanReduced = q11EdgeS005G019082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G019082P05AtanReduced = N3.frac (72376554538124770123) (162525601621875000000) := by simp only [q11EdgeS005G019082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (162525601621875000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 162525601621875000000 ≤ (72376554538124770123 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (162525601621875000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 162525601621875000000 ≤ (72376554538124770123 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (162525601621875000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (72376554538124770123 : Int) * 8 < (5 : Int) * 162525601621875000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G019082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G019082P05AtanIndex]
theorem q11EdgeS005G019082P05AtanRatio_exact : (q11EdgeS005G019082P05AtanReduced - (q11EdgeS005G019082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G019082P05AtanReduced * ((q11EdgeS005G019082P05AtanIndex : Rat) / 4)) = q11EdgeS005G019082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G019082P05AtanReduced = N3.frac (72376554538124770123) (162525601621875000000) := by simp only [q11EdgeS005G019082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G019082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G019082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G019082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G019082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((72376554538124770123 : Int) * 2 - (1 : Int) * 162525601621875000000) * (162525601621875000000 : Int) = (-8886246272812729877 : Int) * 162525601621875000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G019082P05AtanReduced - ((q11EdgeS005G019082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-8886246272812729877) (162525601621875000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (72376554538124770123 : Int) * (1 : Int) * (325051203243750000000 : Int) = (72376554538124770123 : Int) * 162525601621875000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P05AtanReduced * ((q11EdgeS005G019082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (72376554538124770123) (325051203243750000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 325051203243750000000 + (72376554538124770123 : Int) * 1) * (325051203243750000000 : Int) = (397427757781874770123 : Int) * 1 * 325051203243750000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G019082P05AtanReduced * ((q11EdgeS005G019082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (397427757781874770123) (325051203243750000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (397427757781874770123 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (397427757781874770123 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-8886246272812729877 : Int) * 325051203243750000000 * (397427757781874770123 : Int) = (-17772492545625459754 : Int) * 162525601621875000000 * (397427757781874770123 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G019082P05AtanReduced - ((q11EdgeS005G019082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082P05AtanReduced * ((q11EdgeS005G019082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-17772492545625459754) (397427757781874770123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G019082P05AtanRatio = N3.frac (-17772492545625459754) (397427757781874770123) := by simp only [q11EdgeS005G019082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (397427757781874770123 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (397427757781874770123 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-17772492545625459754 : Int) * 397427757781874770123 = (-17772492545625459754 : Int) * 397427757781874770123 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G019082P05AtanReduced - ((q11EdgeS005G019082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082P05AtanReduced * ((q11EdgeS005G019082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G019082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G019082P05AtanDown_exact : rdn q11EdgeS005G019082P05AtanRatio = q11EdgeS005G019082P05AtanDown := by
  have hBridge1 : q11EdgeS005G019082P05AtanRatio = N3.frac (-17772492545625459754) (397427757781874770123) := by simp only [q11EdgeS005G019082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (397427757781874770123 : Nat) := by decide +kernel
  have hInt3 : (-49168840943 : Int) * 397427757781874770123 ≤ (-17772492545625459754 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-17772492545625459754 : Int) * 1099511627776 < ((-49168840943 : Int)+1) * 397427757781874770123 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G019082P05AtanRatio) = N3.frac (-49168840943) 1099511627776 := root129_rdn_cert (-49168840943 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082P05AtanDown = N3.frac (-49168840943) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-49168840943 : Int) * 1099511627776 = (-49168840943 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G019082P05AtanRatio) = q11EdgeS005G019082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G019082P05AtanUp_exact : rup q11EdgeS005G019082P05AtanRatio = q11EdgeS005G019082P05AtanUp := by
  have hBridge1 : q11EdgeS005G019082P05AtanRatio = N3.frac (-17772492545625459754) (397427757781874770123) := by simp only [q11EdgeS005G019082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (397427757781874770123 : Nat) := by decide +kernel
  have hInt3 : ((-49168840942 : Int)-1) * 397427757781874770123 < (-17772492545625459754 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-17772492545625459754 : Int) * 1099511627776 ≤ (-49168840942 : Int) * 397427757781874770123 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G019082P05AtanRatio) = N3.frac (-49168840942) 1099511627776 := root129_rup_cert (-49168840942 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082P05AtanUp = N3.frac (-24584420471) (549755813888) := by simp only [q11EdgeS005G019082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-49168840942 : Int) * 549755813888 = (-24584420471 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G019082P05AtanRatio) = q11EdgeS005G019082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G019082P05AtanH0 : Rat := ((8941538659189870386018307242194236221016810483238993229800805720303878174053256489850371949411636615049780129946388823087333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G019082P05AtanH1 : Rat := ((2464109108999707292821502021970271013252187578101799237541585607820558576724072360670395946521197243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G019082P05AtanH2 : Rat := ((1222678753358971144894558355724621712065478235459054942352106424847464482213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G019082P05AtanH3 : Rat := ((144463984816798032658713590823842181562806794186239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G019082P05AtanH4 : Rat := ((13276425841483818623604695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G019082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082P05AtanP1 : Rat := ((2417574919678033129249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G019082P05AtanP2 : Rat := ((5844668492256248336506664336021191139304001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G019082P05AtanP3 : Rat := ((14129923960711130566601522559091084335781702992109562273935825249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G019082P05AtanP4 : Rat := ((34160149784372927221081491995488745674688013838237967393834211402001673575986694608001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G019082P05AtanP5 : Rat := ((82584721371144960246211911546300870349634455026219660919406489053985711978541863799077048854770033422521249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G019082P05AtanP6 : Rat := ((199654751135478523263928165443118259269263392763237029888138081338796788428791074100708691711666669148134878828698230850665912001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G019082P05AtanH6_exact : hsum (-q11EdgeS005G019082P05AtanDown ^ 2) 6 0 = q11EdgeS005G019082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G019082P05AtanDown = N3.frac (-49168840943) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49168840943 : Int) * (-49168840943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2417574919678033129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P05AtanDown ^ 2) = (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) := pow_two q11EdgeS005G019082P05AtanDown
  have hBridge8 : (q11EdgeS005G019082P05AtanDown ^ 2) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P05AtanDown ^ 2)) = N3.frac (-2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G019082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G019082P05AtanH5_exact : hsum (-q11EdgeS005G019082P05AtanDown ^ 2) 5 1 = q11EdgeS005G019082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G019082P05AtanDown = N3.frac (-49168840943) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49168840943 : Int) * (-49168840943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2417574919678033129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P05AtanDown ^ 2) = (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) := pow_two q11EdgeS005G019082P05AtanDown
  have hBridge8 : (q11EdgeS005G019082P05AtanDown ^ 2) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P05AtanDown ^ 2)) = N3.frac (-2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2417574919678033129249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P05AtanDown ^ 2)) * q11EdgeS005G019082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082P05AtanDown ^ 2)) * q11EdgeS005G019082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082P05AtanDown ^ 2)) * q11EdgeS005G019082P05AtanH6)) = q11EdgeS005G019082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P05AtanDown ^ 2) 5 0 q11EdgeS005G019082P05AtanH6 q11EdgeS005G019082P05AtanH5 q11EdgeS005G019082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_38d24871550010be : q11EdgeS005G019082P05AtanH4 = N3.frac (13276425841483818623604695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G019082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P05AtanH4_exact : hsum (-q11EdgeS005G019082P05AtanDown ^ 2) 4 2 = q11EdgeS005G019082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G019082P05AtanDown = N3.frac (-49168840943) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49168840943 : Int) * (-49168840943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2417574919678033129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P05AtanDown ^ 2) = (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) := pow_two q11EdgeS005G019082P05AtanDown
  have hBridge8 : (q11EdgeS005G019082P05AtanDown ^ 2) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P05AtanDown ^ 2)) = N3.frac (-2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P05AtanH4 = N3.frac (13276425841483818623604695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38d24871550010be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2417574919678033129249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2417574919678033129249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P05AtanDown ^ 2)) * q11EdgeS005G019082P05AtanH5) = N3.frac (-2417574919678033129249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2417574919678033129249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13276425841483818623604695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082P05AtanDown ^ 2)) * q11EdgeS005G019082P05AtanH5)) = N3.frac (13276425841483818623604695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13276425841483818623604695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13276425841483818623604695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082P05AtanDown ^ 2)) * q11EdgeS005G019082P05AtanH5)) = q11EdgeS005G019082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P05AtanDown ^ 2) 4 1 q11EdgeS005G019082P05AtanH5 q11EdgeS005G019082P05AtanH4 q11EdgeS005G019082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fdf27b5e418e38f0 : q11EdgeS005G019082P05AtanH3 = N3.frac (144463984816798032658713590823842181562806794186239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G019082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P05AtanH3_exact : hsum (-q11EdgeS005G019082P05AtanDown ^ 2) 3 3 = q11EdgeS005G019082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G019082P05AtanDown = N3.frac (-49168840943) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49168840943 : Int) * (-49168840943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2417574919678033129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P05AtanDown ^ 2) = (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) := pow_two q11EdgeS005G019082P05AtanDown
  have hBridge8 : (q11EdgeS005G019082P05AtanDown ^ 2) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P05AtanDown ^ 2)) = N3.frac (-2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P05AtanH3 = N3.frac (144463984816798032658713590823842181562806794186239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fdf27b5e418e38f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P05AtanH4 = N3.frac (13276425841483818623604695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38d24871550010be
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2417574919678033129249 : Int) * (13276425841483818623604695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-32096754137336606207315373581405340447218224055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P05AtanDown ^ 2)) * q11EdgeS005G019082P05AtanH4) = N3.frac (-32096754137336606207315373581405340447218224055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-32096754137336606207315373581405340447218224055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144463984816798032658713590823842181562806794186239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082P05AtanDown ^ 2)) * q11EdgeS005G019082P05AtanH4)) = N3.frac (144463984816798032658713590823842181562806794186239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144463984816798032658713590823842181562806794186239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144463984816798032658713590823842181562806794186239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082P05AtanDown ^ 2)) * q11EdgeS005G019082P05AtanH4)) = q11EdgeS005G019082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P05AtanDown ^ 2) 3 2 q11EdgeS005G019082P05AtanH4 q11EdgeS005G019082P05AtanH3 q11EdgeS005G019082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bf8e939a45e8667d : q11EdgeS005G019082P05AtanH2 = N3.frac (1222678753358971144894558355724621712065478235459054942352106424847464482213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G019082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P05AtanH2_exact : hsum (-q11EdgeS005G019082P05AtanDown ^ 2) 2 4 = q11EdgeS005G019082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G019082P05AtanDown = N3.frac (-49168840943) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49168840943 : Int) * (-49168840943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2417574919678033129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P05AtanDown ^ 2) = (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) := pow_two q11EdgeS005G019082P05AtanDown
  have hBridge8 : (q11EdgeS005G019082P05AtanDown ^ 2) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P05AtanDown ^ 2)) = N3.frac (-2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P05AtanH2 = N3.frac (1222678753358971144894558355724621712065478235459054942352106424847464482213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bf8e939a45e8667d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P05AtanH3 = N3.frac (144463984816798032658713590823842181562806794186239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fdf27b5e418e38f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2417574919678033129249 : Int) * (144463984816798032658713590823842181562806794186239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-349252506489839101333362458044163880593621015149799125233334529664204511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P05AtanDown ^ 2)) * q11EdgeS005G019082P05AtanH3) = N3.frac (-349252506489839101333362458044163880593621015149799125233334529664204511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-349252506489839101333362458044163880593621015149799125233334529664204511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222678753358971144894558355724621712065478235459054942352106424847464482213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082P05AtanDown ^ 2)) * q11EdgeS005G019082P05AtanH3)) = N3.frac (1222678753358971144894558355724621712065478235459054942352106424847464482213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222678753358971144894558355724621712065478235459054942352106424847464482213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222678753358971144894558355724621712065478235459054942352106424847464482213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082P05AtanDown ^ 2)) * q11EdgeS005G019082P05AtanH3)) = q11EdgeS005G019082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P05AtanDown ^ 2) 2 3 q11EdgeS005G019082P05AtanH3 q11EdgeS005G019082P05AtanH2 q11EdgeS005G019082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c857f9536d9c7af1 : q11EdgeS005G019082P05AtanH1 = N3.frac (2464109108999707292821502021970271013252187578101799237541585607820558576724072360670395946521197243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G019082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P05AtanH1_exact : hsum (-q11EdgeS005G019082P05AtanDown ^ 2) 1 5 = q11EdgeS005G019082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G019082P05AtanDown = N3.frac (-49168840943) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49168840943 : Int) * (-49168840943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2417574919678033129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P05AtanDown ^ 2) = (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) := pow_two q11EdgeS005G019082P05AtanDown
  have hBridge8 : (q11EdgeS005G019082P05AtanDown ^ 2) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P05AtanDown ^ 2)) = N3.frac (-2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P05AtanH1 = N3.frac (2464109108999707292821502021970271013252187578101799237541585607820558576724072360670395946521197243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c857f9536d9c7af1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P05AtanH2 = N3.frac (1222678753358971144894558355724621712065478235459054942352106424847464482213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bf8e939a45e8667d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2417574919678033129249 : Int) * (1222678753358971144894558355724621712065478235459054942352106424847464482213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2955917488943852344748048655561679113936145220134711747247449214105206552567474606125263890548037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P05AtanDown ^ 2)) * q11EdgeS005G019082P05AtanH2) = N3.frac (-2955917488943852344748048655561679113936145220134711747247449214105206552567474606125263890548037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2955917488943852344748048655561679113936145220134711747247449214105206552567474606125263890548037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464109108999707292821502021970271013252187578101799237541585607820558576724072360670395946521197243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082P05AtanDown ^ 2)) * q11EdgeS005G019082P05AtanH2)) = N3.frac (2464109108999707292821502021970271013252187578101799237541585607820558576724072360670395946521197243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464109108999707292821502021970271013252187578101799237541585607820558576724072360670395946521197243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464109108999707292821502021970271013252187578101799237541585607820558576724072360670395946521197243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082P05AtanDown ^ 2)) * q11EdgeS005G019082P05AtanH2)) = q11EdgeS005G019082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P05AtanDown ^ 2) 1 4 q11EdgeS005G019082P05AtanH2 q11EdgeS005G019082P05AtanH1 q11EdgeS005G019082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fdb189fbacdb4780 : q11EdgeS005G019082P05AtanH0 = N3.frac (8941538659189870386018307242194236221016810483238993229800805720303878174053256489850371949411636615049780129946388823087333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G019082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P05AtanH0_exact : hsum (-q11EdgeS005G019082P05AtanDown ^ 2) 0 6 = q11EdgeS005G019082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G019082P05AtanDown = N3.frac (-49168840943) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49168840943 : Int) * (-49168840943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2417574919678033129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P05AtanDown ^ 2) = (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) := pow_two q11EdgeS005G019082P05AtanDown
  have hBridge8 : (q11EdgeS005G019082P05AtanDown ^ 2) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P05AtanDown ^ 2)) = N3.frac (-2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P05AtanH0 = N3.frac (8941538659189870386018307242194236221016810483238993229800805720303878174053256489850371949411636615049780129946388823087333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fdb189fbacdb4780
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P05AtanH1 = N3.frac (2464109108999707292821502021970271013252187578101799237541585607820558576724072360670395946521197243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c857f9536d9c7af1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2417574919678033129249 : Int) * (2464109108999707292821502021970271013252187578101799237541585607820558576724072360670395946521197243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5957168381267877139452688796199923535620088914266242157428950109465836235098249541349199704040970875624360939181241460507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P05AtanDown ^ 2)) * q11EdgeS005G019082P05AtanH1) = N3.frac (-5957168381267877139452688796199923535620088914266242157428950109465836235098249541349199704040970875624360939181241460507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5957168381267877139452688796199923535620088914266242157428950109465836235098249541349199704040970875624360939181241460507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941538659189870386018307242194236221016810483238993229800805720303878174053256489850371949411636615049780129946388823087333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082P05AtanDown ^ 2)) * q11EdgeS005G019082P05AtanH1)) = N3.frac (8941538659189870386018307242194236221016810483238993229800805720303878174053256489850371949411636615049780129946388823087333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941538659189870386018307242194236221016810483238993229800805720303878174053256489850371949411636615049780129946388823087333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941538659189870386018307242194236221016810483238993229800805720303878174053256489850371949411636615049780129946388823087333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082P05AtanDown ^ 2)) * q11EdgeS005G019082P05AtanH1)) = q11EdgeS005G019082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P05AtanDown ^ 2) 0 5 q11EdgeS005G019082P05AtanH1 q11EdgeS005G019082P05AtanH0 q11EdgeS005G019082P05AtanH1_exact hBridge33
theorem q11EdgeS005G019082P05AtanP0_exact : (q11EdgeS005G019082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G019082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G019082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6a35e2c289dabc4c : q11EdgeS005G019082P05AtanP1 = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G019082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P05AtanP1_exact : (q11EdgeS005G019082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G019082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G019082P05AtanP1 = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a35e2c289dabc4c
  have hBridge2 : q11EdgeS005G019082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P05AtanDown = N3.frac (-49168840943) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49168840943 : Int) * (-49168840943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2417574919678033129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P05AtanDown ^ 2) = (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) := pow_two q11EdgeS005G019082P05AtanDown
  have hBridge10 : (q11EdgeS005G019082P05AtanDown ^ 2) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2417574919678033129249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2417574919678033129249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P05AtanP0 * (q11EdgeS005G019082P05AtanDown ^ 2)) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2417574919678033129249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2417574919678033129249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P05AtanP0 * (q11EdgeS005G019082P05AtanDown ^ 2)) = q11EdgeS005G019082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P05AtanDown ^ 2) 0 q11EdgeS005G019082P05AtanP0 q11EdgeS005G019082P05AtanP1 q11EdgeS005G019082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4e0aa0e29daab80e : q11EdgeS005G019082P05AtanP2 = N3.frac (5844668492256248336506664336021191139304001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G019082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P05AtanP2_exact : (q11EdgeS005G019082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G019082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G019082P05AtanP2 = N3.frac (5844668492256248336506664336021191139304001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4e0aa0e29daab80e
  have hBridge2 : q11EdgeS005G019082P05AtanP1 = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a35e2c289dabc4c
  have hBridge3 : q11EdgeS005G019082P05AtanDown = N3.frac (-49168840943) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49168840943 : Int) * (-49168840943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2417574919678033129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P05AtanDown ^ 2) = (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) := pow_two q11EdgeS005G019082P05AtanDown
  have hBridge10 : (q11EdgeS005G019082P05AtanDown ^ 2) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2417574919678033129249 : Int) * (2417574919678033129249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5844668492256248336506664336021191139304001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P05AtanP1 * (q11EdgeS005G019082P05AtanDown ^ 2)) = N3.frac (5844668492256248336506664336021191139304001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5844668492256248336506664336021191139304001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5844668492256248336506664336021191139304001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P05AtanP1 * (q11EdgeS005G019082P05AtanDown ^ 2)) = q11EdgeS005G019082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P05AtanDown ^ 2) 1 q11EdgeS005G019082P05AtanP1 q11EdgeS005G019082P05AtanP2 q11EdgeS005G019082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_eb101085d404d495 : q11EdgeS005G019082P05AtanP3 = N3.frac (14129923960711130566601522559091084335781702992109562273935825249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G019082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P05AtanP3_exact : (q11EdgeS005G019082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G019082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G019082P05AtanP3 = N3.frac (14129923960711130566601522559091084335781702992109562273935825249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb101085d404d495
  have hBridge2 : q11EdgeS005G019082P05AtanP2 = N3.frac (5844668492256248336506664336021191139304001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4e0aa0e29daab80e
  have hBridge3 : q11EdgeS005G019082P05AtanDown = N3.frac (-49168840943) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49168840943 : Int) * (-49168840943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2417574919678033129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P05AtanDown ^ 2) = (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) := pow_two q11EdgeS005G019082P05AtanDown
  have hBridge10 : (q11EdgeS005G019082P05AtanDown ^ 2) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5844668492256248336506664336021191139304001 : Int) * (2417574919678033129249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14129923960711130566601522559091084335781702992109562273935825249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P05AtanP2 * (q11EdgeS005G019082P05AtanDown ^ 2)) = N3.frac (14129923960711130566601522559091084335781702992109562273935825249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14129923960711130566601522559091084335781702992109562273935825249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14129923960711130566601522559091084335781702992109562273935825249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P05AtanP2 * (q11EdgeS005G019082P05AtanDown ^ 2)) = q11EdgeS005G019082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P05AtanDown ^ 2) 2 q11EdgeS005G019082P05AtanP2 q11EdgeS005G019082P05AtanP3 q11EdgeS005G019082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a241d1db29503bb3 : q11EdgeS005G019082P05AtanP4 = N3.frac (34160149784372927221081491995488745674688013838237967393834211402001673575986694608001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G019082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P05AtanP4_exact : (q11EdgeS005G019082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G019082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G019082P05AtanP4 = N3.frac (34160149784372927221081491995488745674688013838237967393834211402001673575986694608001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a241d1db29503bb3
  have hBridge2 : q11EdgeS005G019082P05AtanP3 = N3.frac (14129923960711130566601522559091084335781702992109562273935825249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb101085d404d495
  have hBridge3 : q11EdgeS005G019082P05AtanDown = N3.frac (-49168840943) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49168840943 : Int) * (-49168840943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2417574919678033129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P05AtanDown ^ 2) = (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) := pow_two q11EdgeS005G019082P05AtanDown
  have hBridge10 : (q11EdgeS005G019082P05AtanDown ^ 2) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14129923960711130566601522559091084335781702992109562273935825249 : Int) * (2417574919678033129249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (34160149784372927221081491995488745674688013838237967393834211402001673575986694608001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P05AtanP3 * (q11EdgeS005G019082P05AtanDown ^ 2)) = N3.frac (34160149784372927221081491995488745674688013838237967393834211402001673575986694608001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34160149784372927221081491995488745674688013838237967393834211402001673575986694608001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (34160149784372927221081491995488745674688013838237967393834211402001673575986694608001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P05AtanP3 * (q11EdgeS005G019082P05AtanDown ^ 2)) = q11EdgeS005G019082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P05AtanDown ^ 2) 3 q11EdgeS005G019082P05AtanP3 q11EdgeS005G019082P05AtanP4 q11EdgeS005G019082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c93f73962cf2fd90 : q11EdgeS005G019082P05AtanP5 = N3.frac (82584721371144960246211911546300870349634455026219660919406489053985711978541863799077048854770033422521249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G019082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P05AtanP5_exact : (q11EdgeS005G019082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G019082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G019082P05AtanP5 = N3.frac (82584721371144960246211911546300870349634455026219660919406489053985711978541863799077048854770033422521249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c93f73962cf2fd90
  have hBridge2 : q11EdgeS005G019082P05AtanP4 = N3.frac (34160149784372927221081491995488745674688013838237967393834211402001673575986694608001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a241d1db29503bb3
  have hBridge3 : q11EdgeS005G019082P05AtanDown = N3.frac (-49168840943) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49168840943 : Int) * (-49168840943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2417574919678033129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P05AtanDown ^ 2) = (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) := pow_two q11EdgeS005G019082P05AtanDown
  have hBridge10 : (q11EdgeS005G019082P05AtanDown ^ 2) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34160149784372927221081491995488745674688013838237967393834211402001673575986694608001 : Int) * (2417574919678033129249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (82584721371144960246211911546300870349634455026219660919406489053985711978541863799077048854770033422521249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P05AtanP4 * (q11EdgeS005G019082P05AtanDown ^ 2)) = N3.frac (82584721371144960246211911546300870349634455026219660919406489053985711978541863799077048854770033422521249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82584721371144960246211911546300870349634455026219660919406489053985711978541863799077048854770033422521249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (82584721371144960246211911546300870349634455026219660919406489053985711978541863799077048854770033422521249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P05AtanP4 * (q11EdgeS005G019082P05AtanDown ^ 2)) = q11EdgeS005G019082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P05AtanDown ^ 2) 4 q11EdgeS005G019082P05AtanP4 q11EdgeS005G019082P05AtanP5 q11EdgeS005G019082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_357fda7edd294579 : q11EdgeS005G019082P05AtanP6 = N3.frac (199654751135478523263928165443118259269263392763237029888138081338796788428791074100708691711666669148134878828698230850665912001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G019082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P05AtanP6_exact : (q11EdgeS005G019082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G019082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G019082P05AtanP6 = N3.frac (199654751135478523263928165443118259269263392763237029888138081338796788428791074100708691711666669148134878828698230850665912001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_357fda7edd294579
  have hBridge2 : q11EdgeS005G019082P05AtanP5 = N3.frac (82584721371144960246211911546300870349634455026219660919406489053985711978541863799077048854770033422521249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c93f73962cf2fd90
  have hBridge3 : q11EdgeS005G019082P05AtanDown = N3.frac (-49168840943) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49168840943 : Int) * (-49168840943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2417574919678033129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P05AtanDown ^ 2) = (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanDown) := pow_two q11EdgeS005G019082P05AtanDown
  have hBridge10 : (q11EdgeS005G019082P05AtanDown ^ 2) = N3.frac (2417574919678033129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82584721371144960246211911546300870349634455026219660919406489053985711978541863799077048854770033422521249 : Int) * (2417574919678033129249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (199654751135478523263928165443118259269263392763237029888138081338796788428791074100708691711666669148134878828698230850665912001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P05AtanP5 * (q11EdgeS005G019082P05AtanDown ^ 2)) = N3.frac (199654751135478523263928165443118259269263392763237029888138081338796788428791074100708691711666669148134878828698230850665912001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199654751135478523263928165443118259269263392763237029888138081338796788428791074100708691711666669148134878828698230850665912001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (199654751135478523263928165443118259269263392763237029888138081338796788428791074100708691711666669148134878828698230850665912001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P05AtanP5 * (q11EdgeS005G019082P05AtanDown ^ 2)) = q11EdgeS005G019082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P05AtanDown ^ 2) 5 q11EdgeS005G019082P05AtanP5 q11EdgeS005G019082P05AtanP6 q11EdgeS005G019082P05AtanP5_exact hBridge19
def q11EdgeS005G019082P05AtanSeries : QI := ⟨((-6909477943289810080550846307040317366040996295653267974146194912664609810573877370014151787917744226862111257868848964042446180341619595376522011857368838332967 : Rat) / (45045 * 2 ^ 520)), ((-6909477943149190849071489011462209687747661529381059699440182416065557337310795561923339653746078193095020347432427711569885724698122848169765928277964268740057 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G019082P05AtanShifted : QI := ⟨((6177539262395284595362959660700442514428275106345282501317489291101766256303190751731270011661433868263039798375073336228110213572384349430442222417179072901771484460481944713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1235507852481739018064633895734113148416336910364735191239487454647250873738096505512695319519018870175912350771954113936887847230636144460976619752641445601914559544535251531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G019082P05AtanPositive : QI := ⟨((6177539262395284595362959660700442514428275106345282501317489291101766256303190751731270011661433868263039798375073336228110213572384349430442222417179072901771484460481944713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1235507852481739018064633895734113148416336910364735191239487454647250873738096505512695319519018870175912350771954113936887847230636144460976619752641445601914559544535251531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G019082P05AtanValue : QI := ⟨((-460649832551 : Rat) / 1099511627776), ((-460649832549 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1389223f45c64e38 : q11EdgeS005G019082P05AtanSeries.lo = N3.frac (-6909477943289810080550846307040317366040996295653267974146194912664609810573877370014151787917744226862111257868848964042446180341619595376522011857368838332967) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f60cd118eae6013 : q11EdgeS005G019082P05AtanSeries.hi = N3.frac (-6909477943149190849071489011462209687747661529381059699440182416065557337310795561923339653746078193095020347432427711569885724698122848169765928277964268740057) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P05AtanSeries_exact : atser q11EdgeS005G019082P05AtanRatio = q11EdgeS005G019082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G019082P05AtanRatio q11EdgeS005G019082P05AtanDown q11EdgeS005G019082P05AtanUp q11EdgeS005G019082P05AtanH0 q11EdgeS005G019082P05AtanP6 q11EdgeS005G019082P05AtanSeries
    q11EdgeS005G019082P05AtanDown_exact q11EdgeS005G019082P05AtanUp_exact q11EdgeS005G019082P05AtanH0_exact q11EdgeS005G019082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P05AtanDown = N3.frac (-49168840943) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082P05AtanUp = N3.frac (-24584420471) (549755813888) := by simp only [q11EdgeS005G019082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082P05AtanH0 = N3.frac (8941538659189870386018307242194236221016810483238993229800805720303878174053256489850371949411636615049780129946388823087333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fdb189fbacdb4780
  have hBridge7 : q11EdgeS005G019082P05AtanP6 = N3.frac (199654751135478523263928165443118259269263392763237029888138081338796788428791074100708691711666669148134878828698230850665912001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_357fda7edd294579
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-49168840943 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-49168840943 : Int) * (8941538659189870386018307242194236221016810483238993229800805720303878174053256489850371949411636615049780129946388823087333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-439645092119392222246920159877553379062544948379553025571529664034865931566073837960635432250009603158697559236455863159614042475075019 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanH0) = N3.frac (-439645092119392222246920159877553379062544948379553025571529664034865931566073837960635432250009603158697559236455863159614042475075019) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G019082P05AtanDown) = N3.frac (49168840943) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-49168840943) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (49168840943 : Int) * (199654751135478523263928165443118259269263392763237029888138081338796788428791074100708691711666669148134878828698230850665912001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9816792702094592154556609176050470803949447167548138780377598403768495785254451204235872426348560872779249162238841456441887812809203856943 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G019082P05AtanDown) * q11EdgeS005G019082P05AtanP6) = N3.frac (9816792702094592154556609176050470803949447167548138780377598403768495785254451204235872426348560872779249162238841456441887812809203856943) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (9816792702094592154556609176050470803949447167548138780377598403768495785254451204235872426348560872779249162238841456441887812809203856943 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (9816792702094592154556609176050470803949447167548138780377598403768495785254451204235872426348560872779249162238841456441887812809203856943 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G019082P05AtanDown) * q11EdgeS005G019082P05AtanP6) / (13 : Rat)) = N3.frac (9816792702094592154556609176050470803949447167548138780377598403768495785254451204235872426348560872779249162238841456441887812809203856943) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-439645092119392222246920159877553379062544948379553025571529664034865931566073837960635432250009603158697559236455863159614042475075019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (9816792702094592154556609176050470803949447167548138780377598403768495785254451204235872426348560872779249162238841456441887812809203856943 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6909477943289810080550846307040317366040996295653267974146194912664609810573877370014151787917744226862111257868848964042446180341619595376522011857368838332967 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanH0) - (((-q11EdgeS005G019082P05AtanDown) * q11EdgeS005G019082P05AtanP6) / (13 : Rat))) = N3.frac (-6909477943289810080550846307040317366040996295653267974146194912664609810573877370014151787917744226862111257868848964042446180341619595376522011857368838332967) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-439645092119392222246920159877553379062544948379553025571529664034865931566073837960635432250009603158697559236455863159614042475075019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (9816792702094592154556609176050470803949447167548138780377598403768495785254451204235872426348560872779249162238841456441887812809203856943 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6909477943289810012520472881524793734963694705623505302776526041556008062557120431898475996104397381507515343273322115682249486026448302234239469089586109717977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanH0) + (((-q11EdgeS005G019082P05AtanDown) * q11EdgeS005G019082P05AtanP6) / (13 : Rat))) = N3.frac (-6909477943289810012520472881524793734963694705623505302776526041556008062557120431898475996104397381507515343273322115682249486026448302234239469089586109717977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-24584420471 : Int) * 1099511627776 - (-49168840943 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G019082P05AtanUp - q11EdgeS005G019082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-6909477943289810012520472881524793734963694705623505302776526041556008062557120431898475996104397381507515343273322115682249486026448302234239469089586109717977 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6909477943149190849071489011462209687747661529381059699440182416065557337310795561923339653746078193095020347432427711569885724698122848169765928277964268740057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanH0) + (((-q11EdgeS005G019082P05AtanDown) * q11EdgeS005G019082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G019082P05AtanUp - q11EdgeS005G019082P05AtanDown)) = N3.frac (-6909477943149190849071489011462209687747661529381059699440182416065557337310795561923339653746078193095020347432427711569885724698122848169765928277964268740057) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G019082P05AtanSeries.lo = N3.frac (-6909477943289810080550846307040317366040996295653267974146194912664609810573877370014151787917744226862111257868848964042446180341619595376522011857368838332967) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1389223f45c64e38
  have hBridge53 : q11EdgeS005G019082P05AtanSeries.hi = N3.frac (-6909477943149190849071489011462209687747661529381059699440182416065557337310795561923339653746078193095020347432427711569885724698122848169765928277964268740057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f60cd118eae6013
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-6909477943289810080550846307040317366040996295653267974146194912664609810573877370014151787917744226862111257868848964042446180341619595376522011857368838332967 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6909477943289810080550846307040317366040996295653267974146194912664609810573877370014151787917744226862111257868848964042446180341619595376522011857368838332967 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanH0) - (((-q11EdgeS005G019082P05AtanDown) * q11EdgeS005G019082P05AtanP6) / (13 : Rat))) = q11EdgeS005G019082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-6909477943149190849071489011462209687747661529381059699440182416065557337310795561923339653746078193095020347432427711569885724698122848169765928277964268740057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6909477943149190849071489011462209687747661529381059699440182416065557337310795561923339653746078193095020347432427711569885724698122848169765928277964268740057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G019082P05AtanDown * q11EdgeS005G019082P05AtanH0) + (((-q11EdgeS005G019082P05AtanDown) * q11EdgeS005G019082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G019082P05AtanUp - q11EdgeS005G019082P05AtanDown)) = q11EdgeS005G019082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_34dad4c4c463c334 : q11EdgeS005G019082P05AtanShifted.lo = N3.frac (6177539262395284595362959660700442514428275106345282501317489291101766256303190751731270011661433868263039798375073336228110213572384349430442222417179072901771484460481944713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ddbb956c425a57d : q11EdgeS005G019082P05AtanShifted.hi = N3.frac (1235507852481739018064633895734113148416336910364735191239487454647250873738096505512695319519018870175912350771954113936887847230636144460976619752641445601914559544535251531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P05AtanShifted_exact : atanS q11EdgeS005G019082P05AtanReduced = q11EdgeS005G019082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G019082P05AtanReduced q11EdgeS005G019082P05AtanRatio q11EdgeS005G019082P05AtanIndex q11EdgeS005G019082P05AtanSeries q11EdgeS005G019082P05AtanShifted
    q11EdgeS005G019082P05AtanIndex_exact q11EdgeS005G019082P05AtanRatio_exact q11EdgeS005G019082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082P05AtanSeries.lo = N3.frac (-6909477943289810080550846307040317366040996295653267974146194912664609810573877370014151787917744226862111257868848964042446180341619595376522011857368838332967) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1389223f45c64e38
  have hBridge9 : q11EdgeS005G019082P05AtanSeries.hi = N3.frac (-6909477943149190849071489011462209687747661529381059699440182416065557337310795561923339653746078193095020347432427711569885724698122848169765928277964268740057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f60cd118eae6013
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6909477943289810080550846307040317366040996295653267974146194912664609810573877370014151787917744226862111257868848964042446180341619595376522011857368838332967 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6177539262395284595362959660700442514428275106345282501317489291101766256303190751731270011661433868263039798375073336228110213572384349430442222417179072901771484460481944713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G019082P05AtanSeries.lo) = N3.frac (6177539262395284595362959660700442514428275106345282501317489291101766256303190751731270011661433868263039798375073336228110213572384349430442222417179072901771484460481944713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6909477943149190849071489011462209687747661529381059699440182416065557337310795561923339653746078193095020347432427711569885724698122848169765928277964268740057 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1235507852481739018064633895734113148416336910364735191239487454647250873738096505512695319519018870175912350771954113936887847230636144460976619752641445601914559544535251531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G019082P05AtanSeries.hi) = N3.frac (1235507852481739018064633895734113148416336910364735191239487454647250873738096505512695319519018870175912350771954113936887847230636144460976619752641445601914559544535251531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G019082P05AtanShifted.lo = N3.frac (6177539262395284595362959660700442514428275106345282501317489291101766256303190751731270011661433868263039798375073336228110213572384349430442222417179072901771484460481944713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34dad4c4c463c334
  have hBridge21 : q11EdgeS005G019082P05AtanShifted.hi = N3.frac (1235507852481739018064633895734113148416336910364735191239487454647250873738096505512695319519018870175912350771954113936887847230636144460976619752641445601914559544535251531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ddbb956c425a57d
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6177539262395284595362959660700442514428275106345282501317489291101766256303190751731270011661433868263039798375073336228110213572384349430442222417179072901771484460481944713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6177539262395284595362959660700442514428275106345282501317489291101766256303190751731270011661433868263039798375073336228110213572384349430442222417179072901771484460481944713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G019082P05AtanSeries.lo) = q11EdgeS005G019082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1235507852481739018064633895734113148416336910364735191239487454647250873738096505512695319519018870175912350771954113936887847230636144460976619752641445601914559544535251531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1235507852481739018064633895734113148416336910364735191239487454647250873738096505512695319519018870175912350771954113936887847230636144460976619752641445601914559544535251531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G019082P05AtanSeries.hi) = q11EdgeS005G019082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G019082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_895118ce586bda4c : q11EdgeS005G019082P05AtanPositive.lo = N3.frac (6177539262395284595362959660700442514428275106345282501317489291101766256303190751731270011661433868263039798375073336228110213572384349430442222417179072901771484460481944713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de0ab24abb2db7da : q11EdgeS005G019082P05AtanPositive.hi = N3.frac (1235507852481739018064633895734113148416336910364735191239487454647250873738096505512695319519018870175912350771954113936887847230636144460976619752641445601914559544535251531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P05AtanPositive_exact : atanP q11EdgeS005G019082P05AtanMagnitude = q11EdgeS005G019082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G019082P05AtanMagnitude q11EdgeS005G019082P05AtanReduced q11EdgeS005G019082P05AtanShifted q11EdgeS005G019082P05AtanPositive
    q11EdgeS005G019082P05AtanReduced_exact q11EdgeS005G019082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P05AtanMagnitude = N3.frac (72376554538124770123) (162525601621875000000) := by simp only [q11EdgeS005G019082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (162525601621875000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (72376554538124770123 : Int) * 1 ≤ (1 : Int) * 162525601621875000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P05AtanShifted.lo = N3.frac (6177539262395284595362959660700442514428275106345282501317489291101766256303190751731270011661433868263039798375073336228110213572384349430442222417179072901771484460481944713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34dad4c4c463c334
  have hBridge10 : q11EdgeS005G019082P05AtanShifted.hi = N3.frac (1235507852481739018064633895734113148416336910364735191239487454647250873738096505512695319519018870175912350771954113936887847230636144460976619752641445601914559544535251531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ddbb956c425a57d
  have hBridge11 : q11EdgeS005G019082P05AtanPositive.lo = N3.frac (6177539262395284595362959660700442514428275106345282501317489291101766256303190751731270011661433868263039798375073336228110213572384349430442222417179072901771484460481944713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_895118ce586bda4c
  have hBridge12 : q11EdgeS005G019082P05AtanPositive.hi = N3.frac (1235507852481739018064633895734113148416336910364735191239487454647250873738096505512695319519018870175912350771954113936887847230636144460976619752641445601914559544535251531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de0ab24abb2db7da
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (6177539262395284595362959660700442514428275106345282501317489291101766256303190751731270011661433868263039798375073336228110213572384349430442222417179072901771484460481944713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6177539262395284595362959660700442514428275106345282501317489291101766256303190751731270011661433868263039798375073336228110213572384349430442222417179072901771484460481944713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G019082P05AtanShifted.lo = q11EdgeS005G019082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1235507852481739018064633895734113148416336910364735191239487454647250873738096505512695319519018870175912350771954113936887847230636144460976619752641445601914559544535251531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1235507852481739018064633895734113148416336910364735191239487454647250873738096505512695319519018870175912350771954113936887847230636144460976619752641445601914559544535251531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G019082P05AtanShifted.hi = q11EdgeS005G019082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G019082P05AtanValue_exact : atanI q11EdgeS005G019082P05AtanArgument = q11EdgeS005G019082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G019082P05AtanArgument q11EdgeS005G019082P05AtanMagnitude q11EdgeS005G019082P05AtanPositive q11EdgeS005G019082P05AtanValue
    q11EdgeS005G019082P05AtanMagnitude_exact q11EdgeS005G019082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P05AtanArgument = N3.frac (-72376554538124770123) (162525601621875000000) := by simp only [q11EdgeS005G019082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (162525601621875000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-72376554538124770123 : Int) * 1 < (0 : Int) * 162525601621875000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P05AtanPositive.lo = N3.frac (6177539262395284595362959660700442514428275106345282501317489291101766256303190751731270011661433868263039798375073336228110213572384349430442222417179072901771484460481944713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_895118ce586bda4c
  have hBridge10 : q11EdgeS005G019082P05AtanPositive.hi = N3.frac (1235507852481739018064633895734113148416336910364735191239487454647250873738096505512695319519018870175912350771954113936887847230636144460976619752641445601914559544535251531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de0ab24abb2db7da
  have hBridge11 : (-q11EdgeS005G019082P05AtanPositive.hi) = N3.frac (-1235507852481739018064633895734113148416336910364735191239487454647250873738096505512695319519018870175912350771954113936887847230636144460976619752641445601914559544535251531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1235507852481739018064633895734113148416336910364735191239487454647250873738096505512695319519018870175912350771954113936887847230636144460976619752641445601914559544535251531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-460649832551 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (-1235507852481739018064633895734113148416336910364735191239487454647250873738096505512695319519018870175912350771954113936887847230636144460976619752641445601914559544535251531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 870753136745238186214323343385825367445568127039794777188424181947869640111522390260901416629965659164683186614444923713280113440502411971217642755445291513968423736593874944 rfl
  have hInt14 : (-1235507852481739018064633895734113148416336910364735191239487454647250873738096505512695319519018870175912350771954113936887847230636144460976619752641445601914559544535251531 : Int) * 1099511627776 < ((-460649832551 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2078244461908396024480559254486158708786404692240402291657073011569937297069448916233436609546441396012550627116073944258923712981685738630526027749823546886031576263406125055 rfl
  have hBridge15 : (rdn (-q11EdgeS005G019082P05AtanPositive.hi)) = N3.frac (-460649832551) 1099511627776 := root129_rdn_cert (-460649832551 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G019082P05AtanPositive.lo) = N3.frac (-6177539262395284595362959660700442514428275106345282501317489291101766256303190751731270011661433868263039798375073336228110213572384349430442222417179072901771484460481944713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (6177539262395284595362959660700442514428275106345282501317489291101766256303190751731270011661433868263039798375073336228110213572384349430442222417179072901771484460481944713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-460649832549 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-6177539262395284595362959660700442514428275106345282501317489291101766256303190751731270011661433868263039798375073336228110213572384349430442222417179072901771484460481944713 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4353772833440161184424049900076442610229887151234005040612226341623123296179915764659478944085599886559313080511840505947861852664711323940721716155712966875607823151332851711 rfl
  have hInt19 : (-6177539262395284595362959660700442514428275106345282501317489291101766256303190751731270011661433868263039798375073336228110213572384349430442222417179072901771484460481944713 : Int) * 1099511627776 ≤ (-460649832549 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10391215159828009869050363089283477770929976945166980303615259625965911389724940767812211186796435389326855988140753833913157279446229429067996636370631225124392176848667148288 rfl
  have hBridge20 : (rup (-q11EdgeS005G019082P05AtanPositive.lo)) = N3.frac (-460649832549) 1099511627776 := root129_rup_cert (-460649832549 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G019082P05AtanValue.lo = N3.frac (-460649832551) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G019082P05AtanValue.hi = N3.frac (-460649832549) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-460649832551 : Int) * 1099511627776 = (-460649832551 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G019082P05AtanPositive.hi)) = q11EdgeS005G019082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-460649832549 : Int) * 1099511627776 = (-460649832549 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G019082P05AtanPositive.lo)) = q11EdgeS005G019082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G019082P05 : EV := ⟨⟨((229110321 : Rat) / 274877906944), ((916441287 : Rat) / 1099511627776)⟩, ⟨((125938598427 : Rat) / 2199023255552), ((125938598429 : Rat) / 2199023255552)⟩, ⟨((-460649832551 : Rat) / 1099511627776), ((-460649832549 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G019082P05AtU_exact : edge q11EdgeS005G019082P05U q11EdgeS005G019082Y = q11EdgeS005G019082P05 := by
  refine q11Edge082_exact q11EdgeS005G019082P05U q11EdgeS005G019082Y q11EdgeS005G019082P05LogArgument q11EdgeS005G019082P05AtanArgument q11EdgeS005G019082P05LogValue q11EdgeS005G019082P05AtanValue q11EdgeS005G019082P05
    q11EdgeS005G019082P05LogArgument_exact q11EdgeS005G019082P05AtanArgument_exact q11EdgeS005G019082P05LogValue_exact q11EdgeS005G019082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P05U = N3.frac (-72376554538124770123) (168009892741050302500) := by simp only [q11EdgeS005G019082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (168009892741050302500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-72376554538124770123 : Int) * 1 < (0 : Int) * 168009892741050302500 := by decide +kernel
  have hBridge19 : q11EdgeS005G019082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (67203957096420121 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 67203957096420121 ≤ (65010240648750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G019082P05LogValue.lo = N3.frac (125938598427) (1099511627776) := by simp only [q11EdgeS005G019082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G019082P05LogValue.hi = N3.frac (125938598429) (1099511627776) := by simp only [q11EdgeS005G019082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (125938598427 : Int) * (2199023255552 : Int) = (125938598427 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P05LogValue.lo) = N3.frac (125938598427) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (125938598429 : Int) * (2199023255552 : Int) = (125938598429 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P05LogValue.hi) = N3.frac (125938598429) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G019082P05AtanValue.lo = N3.frac (-460649832551) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G019082P05AtanValue.hi = N3.frac (-460649832549) (1099511627776) := by simp only [q11EdgeS005G019082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((125938598429 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2073084657123 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P05LogValue.hi) - (1 : Rat)) = N3.frac (-2073084657123) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168009892741050302500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-72376554538124770123 : Int) * (-2073084657123 : Int) * (369457661300366769115344404480000 : Int) = (150042724748412498701832649536129 : Int) * 168009892741050302500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P05LogValue.hi) - (1 : Rat))) = N3.frac (150042724748412498701832649536129) (369457661300366769115344404480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (65010240648750000 : Int) * (-460649832551 : Int) * (4618220766254584613941805056 : Int) = (-1871684779309181319216328125 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G019082Y * q11EdgeS005G019082P05AtanValue.lo) = N3.frac (-1871684779309181319216328125) (4618220766254584613941805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((150042724748412498701832649536129 : Int) * 4618220766254584613941805056 + (-1871684779309181319216328125 : Int) * 369457661300366769115344404480000) * (369457661300366769115344404480000 : Int) = (307942403677993164526399536129 : Int) * 369457661300366769115344404480000 * 4618220766254584613941805056 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P05AtanValue.lo)) = N3.frac (307942403677993164526399536129) (369457661300366769115344404480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((125938598427 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2073084657125 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P05LogValue.lo) - (1 : Rat)) = N3.frac (-2073084657125) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168009892741050302500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2955661290402934152922755235840 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-72376554538124770123 : Int) * (-2073084657125 : Int) * (2955661290402934152922755235840 : Int) = (1200341797988458014487271192611 : Int) * 168009892741050302500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P05LogValue.lo) - (1 : Rat))) = N3.frac (1200341797988458014487271192611) (2955661290402934152922755235840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (65010240648750000 : Int) * (-460649832549 : Int) * (4618220766254584613941805056 : Int) = (-1871684779301055039135234375 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G019082Y * q11EdgeS005G019082P05AtanValue.hi) = N3.frac (-1871684779301055039135234375) (4618220766254584613941805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2955661290402934152922755235840 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2955661290402934152922755235840 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1200341797988458014487271192611 : Int) * 4618220766254584613941805056 + (-1871684779301055039135234375 : Int) * 2955661290402934152922755235840) * (2955661290402934152922755235840 : Int) = (2463539235782789440721192611 : Int) * 2955661290402934152922755235840 * 4618220766254584613941805056 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P05AtanValue.hi)) = N3.frac (2463539235782789440721192611) (2955661290402934152922755235840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (369457661300366769115344404480000 : Nat) := by decide +kernel
  have hInt79 : (916441284 : Int) * 369457661300366769115344404480000 ≤ (307942403677993164526399536129 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (307942403677993164526399536129 : Int) * 1099511627776 < ((916441284 : Int)+1) * 369457661300366769115344404480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P05AtanValue.lo))) = N3.frac (916441284) 1099511627776 := root129_rdn_cert (916441284 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2955661290402934152922755235840 : Nat) := by decide +kernel
  have hInt83 : ((916441287 : Int)-1) * 2955661290402934152922755235840 < (2463539235782789440721192611 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2463539235782789440721192611 : Int) * 1099511627776 ≤ (916441287 : Int) * 2955661290402934152922755235840 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P05AtanValue.hi))) = N3.frac (916441287) 1099511627776 := root129_rup_cert (916441287 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G019082P05.g.lo = N3.frac (229110321) (274877906944) := by simp only [q11EdgeS005G019082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (916441284 : Int) * 274877906944 = (229110321 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P05AtanValue.lo))) = q11EdgeS005G019082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G019082P05.g.hi = N3.frac (916441287) (1099511627776) := by simp only [q11EdgeS005G019082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (916441287 : Int) * 1099511627776 = (916441287 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P05AtanValue.hi))) = q11EdgeS005G019082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G019082P05.l.lo = N3.frac (125938598427) (2199023255552) := by simp only [q11EdgeS005G019082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (125938598427 : Int) * 2199023255552 = (125938598427 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P05LogValue.lo) = q11EdgeS005G019082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G019082P05.l.hi = N3.frac (125938598429) (2199023255552) := by simp only [q11EdgeS005G019082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125938598429 : Int) * 2199023255552 = (125938598429 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P05LogValue.hi) = q11EdgeS005G019082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G019082P05.a.lo = N3.frac (-460649832551) (1099511627776) := by simp only [q11EdgeS005G019082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-460649832551 : Int) * 1099511627776 = (-460649832551 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G019082P05AtanValue.lo = q11EdgeS005G019082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G019082P05.a.hi = N3.frac (-460649832549) (1099511627776) := by simp only [q11EdgeS005G019082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-460649832549 : Int) * 1099511627776 = (-460649832549 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G019082P05AtanValue.hi = q11EdgeS005G019082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G019082P05_exact : edge (q11EdgeS005G019082X - pinnedEdge 5) q11EdgeS005G019082Y = q11EdgeS005G019082P05 := by
  rw [q11EdgeS005G019082P05U_exact]
  exact q11EdgeS005G019082P05AtU_exact

end Li2Lean.P0.Q11Data
end
