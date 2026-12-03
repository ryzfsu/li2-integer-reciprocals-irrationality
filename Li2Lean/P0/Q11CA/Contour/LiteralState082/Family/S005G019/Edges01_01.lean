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

def q11EdgeS005G019082P01U : Rat := ((11628391832400381127 : Rat) / 168009892741050302500)
def q11EdgeS005G019082P01LogArgument : Rat := ((26549790679160253523956463439374857790129 : Rat) / 28227324058859227128340210835341506250000)
def q11EdgeS005G019082P01AtanArgument : Rat := ((11628391832400381127 : Rat) / 162525601621875000000)
theorem q11EdgeS005G019082P01U_exact : q11EdgeS005G019082X - pinnedEdge 1 = q11EdgeS005G019082P01U := by
  have hBridge1 : q11EdgeS005G019082X = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168009892741050302500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((149264203220588489129 : Int) * 32 - (12 : Int) * 336019785482100605000) * (168009892741050302500 : Int) = (11628391832400381127 : Int) * 336019785482100605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082X - pinnedEdge 1) = N3.frac (11628391832400381127) (168009892741050302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G019082P01U = N3.frac (11628391832400381127) (168009892741050302500) := by simp only [q11EdgeS005G019082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168009892741050302500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168009892741050302500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (11628391832400381127 : Int) * 168009892741050302500 = (11628391832400381127 : Int) * 168009892741050302500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G019082X - pinnedEdge 1) = q11EdgeS005G019082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G019082P01LogArgument_exact : q11EdgeS005G019082P01U ^ 2 + q11EdgeS005G019082Y ^ 2 = q11EdgeS005G019082P01LogArgument := by
  have hBridge1 : q11EdgeS005G019082P01U = N3.frac (11628391832400381127) (168009892741050302500) := by simp only [q11EdgeS005G019082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168009892741050302500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168009892741050302500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28227324058859227128340210835341506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11628391832400381127 : Int) * (11628391832400381127 : Int) * (28227324058859227128340210835341506250000 : Int) = (135219496607835893477947814374857790129 : Int) * 168009892741050302500 * 168009892741050302500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P01U * q11EdgeS005G019082P01U) = N3.frac (135219496607835893477947814374857790129) (28227324058859227128340210835341506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P01U ^ 2) = (q11EdgeS005G019082P01U * q11EdgeS005G019082P01U) := pow_two q11EdgeS005G019082P01U
  have hBridge8 : (q11EdgeS005G019082P01U ^ 2) = N3.frac (135219496607835893477947814374857790129) (28227324058859227128340210835341506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((135219496607835893477947814374857790129 : Int) * 4516371849417476340534433733654641 + (4226331389208386820876562500000000 : Int) * 28227324058859227128340210835341506250000) * (28227324058859227128340210835341506250000 : Int) = (26549790679160253523956463439374857790129 : Int) * 28227324058859227128340210835341506250000 * 4516371849417476340534433733654641 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G019082P01U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = N3.frac (26549790679160253523956463439374857790129) (28227324058859227128340210835341506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082P01LogArgument = N3.frac (26549790679160253523956463439374857790129) (28227324058859227128340210835341506250000) := by simp only [q11EdgeS005G019082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28227324058859227128340210835341506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28227324058859227128340210835341506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26549790679160253523956463439374857790129 : Int) * 28227324058859227128340210835341506250000 = (26549790679160253523956463439374857790129 : Int) * 28227324058859227128340210835341506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G019082P01U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = q11EdgeS005G019082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G019082P01AtanArgument_exact : q11EdgeS005G019082P01U / q11EdgeS005G019082Y = q11EdgeS005G019082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G019082P01U = N3.frac (11628391832400381127) (168009892741050302500) := by simp only [q11EdgeS005G019082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168009892741050302500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65010240648750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11628391832400381127 : Int) * 67203957096420121 * (162525601621875000000 : Int) = (11628391832400381127 : Int) * 168009892741050302500 * (65010240648750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P01U / q11EdgeS005G019082Y) = N3.frac (11628391832400381127) (162525601621875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G019082P01AtanArgument = N3.frac (11628391832400381127) (162525601621875000000) := by simp only [q11EdgeS005G019082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11628391832400381127 : Int) * 162525601621875000000 = (11628391832400381127 : Int) * 162525601621875000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082P01U / q11EdgeS005G019082Y) = q11EdgeS005G019082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G019082P01LogK : Int := 0
def q11EdgeS005G019082P01LogDown : Rat := ((1034168294021 : Rat) / 1099511627776)
def q11EdgeS005G019082P01LogUp : Rat := ((517084147011 : Rat) / 549755813888)
def q11EdgeS005G019082P01LogY : Rat := ((-65343333755 : Rat) / 2133679921797)
theorem q11EdgeS005G019082P01LogK_exact : logRed q11EdgeS005G019082P01LogArgument = q11EdgeS005G019082P01LogK := by
  have hBridge1 : q11EdgeS005G019082P01LogArgument = N3.frac (26549790679160253523956463439374857790129) (28227324058859227128340210835341506250000) := by simp only [q11EdgeS005G019082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28227324058859227128340210835341506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-3838296919395431695541402109638552314031 : Int) * 26549790679160253523956463439374857790129 + (3610189175634268508338159159318784563824 : Int) * 28227324058859227128340210835341506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G019082P01LogArgument.num = (26549790679160253523956463439374857790129 : Int) ∧ q11EdgeS005G019082P01LogArgument.den = (28227324058859227128340210835341506250000 : Nat) := N3.canonical hInt2 (-3838296919395431695541402109638552314031) (3610189175634268508338159159318784563824) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 26549790679160253523956463439374857790129 := by decide +kernel
  have hInt6 : (26549790679160253523956463439374857790129 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 26549790679160253523956463439374857790129 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (26549790679160253523956463439374857790129 : Int) * 1 * (28227324058859227128340210835341506250000 : Int) = (26549790679160253523956463439374857790129 : Int) * 28227324058859227128340210835341506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P01LogArgument / pow2z (0 : Int)) = N3.frac (26549790679160253523956463439374857790129) (28227324058859227128340210835341506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (26549790679160253523956463439374857790129 : Int) * 3 ≤ (4 : Int) * 28227324058859227128340210835341506250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G019082P01LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (28227324058859227128340210835341506250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 28227324058859227128340210835341506250000 ≤ (26549790679160253523956463439374857790129 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G019082P01LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 134 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G019082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G019082P01LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26549790679160253523956463439374857790129 : Int) - (Nat.log2 28227324058859227128340210835341506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G019082P01LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G019082P01LogDown_exact : rdn (q11EdgeS005G019082P01LogArgument / pow2z q11EdgeS005G019082P01LogK) = q11EdgeS005G019082P01LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G019082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G019082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P01LogArgument = N3.frac (26549790679160253523956463439374857790129) (28227324058859227128340210835341506250000) := by simp only [q11EdgeS005G019082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28227324058859227128340210835341506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28227324058859227128340210835341506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26549790679160253523956463439374857790129 : Int) * 1 * (28227324058859227128340210835341506250000 : Int) = (26549790679160253523956463439374857790129 : Int) * 28227324058859227128340210835341506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P01LogArgument / pow2z q11EdgeS005G019082P01LogK) = N3.frac (26549790679160253523956463439374857790129) (28227324058859227128340210835341506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28227324058859227128340210835341506250000 : Nat) := by decide +kernel
  have hInt17 : (1034168294021 : Int) * 28227324058859227128340210835341506250000 ≤ (26549790679160253523956463439374857790129 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (26549790679160253523956463439374857790129 : Int) * 1099511627776 < ((1034168294021 : Int)+1) * 28227324058859227128340210835341506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G019082P01LogArgument / pow2z q11EdgeS005G019082P01LogK)) = N3.frac (1034168294021) 1099511627776 := root129_rdn_cert (1034168294021 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082P01LogDown = N3.frac (1034168294021) (1099511627776) := by simp only [q11EdgeS005G019082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1034168294021 : Int) * 1099511627776 = (1034168294021 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G019082P01LogArgument / pow2z q11EdgeS005G019082P01LogK)) = q11EdgeS005G019082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082P01LogUp_exact : rup (q11EdgeS005G019082P01LogArgument / pow2z q11EdgeS005G019082P01LogK) = q11EdgeS005G019082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G019082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G019082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P01LogArgument = N3.frac (26549790679160253523956463439374857790129) (28227324058859227128340210835341506250000) := by simp only [q11EdgeS005G019082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28227324058859227128340210835341506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28227324058859227128340210835341506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26549790679160253523956463439374857790129 : Int) * 1 * (28227324058859227128340210835341506250000 : Int) = (26549790679160253523956463439374857790129 : Int) * 28227324058859227128340210835341506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P01LogArgument / pow2z q11EdgeS005G019082P01LogK) = N3.frac (26549790679160253523956463439374857790129) (28227324058859227128340210835341506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28227324058859227128340210835341506250000 : Nat) := by decide +kernel
  have hInt17 : ((1034168294022 : Int)-1) * 28227324058859227128340210835341506250000 < (26549790679160253523956463439374857790129 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (26549790679160253523956463439374857790129 : Int) * 1099511627776 ≤ (1034168294022 : Int) * 28227324058859227128340210835341506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G019082P01LogArgument / pow2z q11EdgeS005G019082P01LogK)) = N3.frac (1034168294022) 1099511627776 := root129_rup_cert (1034168294022 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082P01LogUp = N3.frac (517084147011) (549755813888) := by simp only [q11EdgeS005G019082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1034168294022 : Int) * 549755813888 = (517084147011 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G019082P01LogArgument / pow2z q11EdgeS005G019082P01LogK)) = q11EdgeS005G019082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082P01LogY_exact : logCoordinate q11EdgeS005G019082P01LogDown = q11EdgeS005G019082P01LogY := by
  have hBridge1 : q11EdgeS005G019082P01LogDown = N3.frac (1034168294021) (1099511627776) := by simp only [q11EdgeS005G019082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1034168294021 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-65343333755 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082P01LogDown - (1 : Rat)) = N3.frac (-65343333755) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1034168294021 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2133679921797 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082P01LogDown + (1 : Rat)) = N3.frac (2133679921797) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-65343333755 : Int) * 1099511627776 * (2133679921797 : Int) = (-65343333755 : Int) * 1099511627776 * (2133679921797 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G019082P01LogDown - (1 : Rat)) / (q11EdgeS005G019082P01LogDown + (1 : Rat))) = N3.frac (-65343333755) (2133679921797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G019082P01LogDown = ((q11EdgeS005G019082P01LogDown - (1 : Rat)) / (q11EdgeS005G019082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G019082P01LogDown = N3.frac (-65343333755) (2133679921797) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G019082P01LogY = N3.frac (-65343333755) (2133679921797) := by simp only [q11EdgeS005G019082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-65343333755 : Int) * 2133679921797 = (-65343333755 : Int) * 2133679921797 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G019082P01LogDown = q11EdgeS005G019082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G019082P01LogH0 : Rat := ((7172985639000320966507539921519706584287284935508331284720220017231735233627866352756374269039275926684657761636271320214988 : Rat) / 7170742628026782591241386635224530767991021223123745445777436474514704207901263782944224425269524467451241443160087468538513)
def q11EdgeS005G019082P01LogH1 : Rat := ((525325910969402632735491117174877075306006736586792289621323117123786781347654805944145956585203059 : Rat) / 1575090797624109033147383562128977974019902049105628917776565382790090218690745944591610326807270457)
def q11EdgeS005G019082P01LogH2 : Rat := ((346208802651800537908487332979978800442629990676551101882478956991515681248 : Rat) / 1729884301706446520527689904076389415685796355269934097329092341815861299365)
def q11EdgeS005G019082P01LogH3 : Rat := ((76051089271859172249032144340914561618275704319597 : Rat) / 531969278536331384411101799966016074912545923412479)
def q11EdgeS005G019082P01LogH4 : Rat := ((1856182142847115862755612 : Rat) / 16692830031825390797600433)
def q11EdgeS005G019082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082P01LogP1 : Rat := ((4269751266217322400025 : Rat) / 4552590008679652035709209)
def q11EdgeS005G019082P01LogP2 : Rat := ((18230775875364427941321033388852626120000625 : Rat) / 20726075787129794197835135063611015905683607405681)
def q11EdgeS005G019082P01LogP3 : Rat := ((77840878377961480381373323776200827508375948303963789479500015625 : Rat) / 94357325547624355665146722040530331764679801196541859854314127735410616329)
def q11EdgeS005G019082P01LogP4 : Rat := ((332361189017769623866755629995543386952691190685311244823655411712242320182650000390625 : Rat) / 429570217533847918131104607853357629278155104301535159393608740760933696006567075797711907311073761)
def q11EdgeS005G019082P01LogP5 : Rat := ((1419099607650116679273928033517363805119993462442231215882245405145295026265531186099239582730707812509765625 : Rat) / 1955657080370940706702196355061235663997551242670112394302937220322192056700344668075697570528052127486702211770932945965049)
def q11EdgeS005G019082P01LogP6 : Rat := ((6059202346652591108986629389114747754546791512814183548248192011293309821572959032954430460296323083486179379788671234375244140625 : Rat) / 8903304884500363910716115766193082091395006467275072747666068156019647527311371576122203492415327528854346693508895229590318114111934175399641436241)
theorem q11EdgeS005G019082P01LogH6_exact : hsum (q11EdgeS005G019082P01LogY ^ 2) 6 0 = q11EdgeS005G019082P01LogH6 := by
  have hBridge1 : q11EdgeS005G019082P01LogY = N3.frac (-65343333755) (2133679921797) := by simp only [q11EdgeS005G019082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65343333755 : Int) * (-65343333755 : Int) * (4552590008679652035709209 : Int) = (4269751266217322400025 : Int) * 2133679921797 * 2133679921797 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) = N3.frac (4269751266217322400025) (4552590008679652035709209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P01LogY ^ 2) = (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) := pow_two q11EdgeS005G019082P01LogY
  have hBridge8 : (q11EdgeS005G019082P01LogY ^ 2) = N3.frac (4269751266217322400025) (4552590008679652035709209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G019082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G019082P01LogH5_exact : hsum (q11EdgeS005G019082P01LogY ^ 2) 5 1 = q11EdgeS005G019082P01LogH5 := by
  have hBridge1 : q11EdgeS005G019082P01LogY = N3.frac (-65343333755) (2133679921797) := by simp only [q11EdgeS005G019082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65343333755 : Int) * (-65343333755 : Int) * (4552590008679652035709209 : Int) = (4269751266217322400025 : Int) * 2133679921797 * 2133679921797 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) = N3.frac (4269751266217322400025) (4552590008679652035709209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P01LogY ^ 2) = (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) := pow_two q11EdgeS005G019082P01LogY
  have hBridge8 : (q11EdgeS005G019082P01LogY ^ 2) = N3.frac (4269751266217322400025) (4552590008679652035709209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4269751266217322400025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4552590008679652035709209 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P01LogY ^ 2) * q11EdgeS005G019082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082P01LogY ^ 2) * q11EdgeS005G019082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082P01LogY ^ 2) * q11EdgeS005G019082P01LogH6)) = q11EdgeS005G019082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P01LogY ^ 2) 5 0 q11EdgeS005G019082P01LogH6 q11EdgeS005G019082P01LogH5 q11EdgeS005G019082P01LogH6_exact hBridge32
theorem q11EdgeS005G019082P01LogH4_exact : hsum (q11EdgeS005G019082P01LogY ^ 2) 4 2 = q11EdgeS005G019082P01LogH4 := by
  have hBridge1 : q11EdgeS005G019082P01LogY = N3.frac (-65343333755) (2133679921797) := by simp only [q11EdgeS005G019082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65343333755 : Int) * (-65343333755 : Int) * (4552590008679652035709209 : Int) = (4269751266217322400025 : Int) * 2133679921797 * 2133679921797 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) = N3.frac (4269751266217322400025) (4552590008679652035709209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P01LogY ^ 2) = (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) := pow_two q11EdgeS005G019082P01LogY
  have hBridge8 : (q11EdgeS005G019082P01LogY ^ 2) = N3.frac (4269751266217322400025) (4552590008679652035709209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P01LogH4 = N3.frac (1856182142847115862755612) (16692830031825390797600433) := by simp only [q11EdgeS005G019082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (50078490095476172392801299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4269751266217322400025 : Int) * (1 : Int) * (50078490095476172392801299 : Int) = (4269751266217322400025 : Int) * 4552590008679652035709209 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P01LogY ^ 2) * q11EdgeS005G019082P01LogH5) = N3.frac (4269751266217322400025) (50078490095476172392801299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50078490095476172392801299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16692830031825390797600433 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 50078490095476172392801299 + (4269751266217322400025 : Int) * 9) * (16692830031825390797600433 : Int) = (1856182142847115862755612 : Int) * 9 * 50078490095476172392801299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082P01LogY ^ 2) * q11EdgeS005G019082P01LogH5)) = N3.frac (1856182142847115862755612) (16692830031825390797600433) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16692830031825390797600433 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16692830031825390797600433 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1856182142847115862755612 : Int) * 16692830031825390797600433 = (1856182142847115862755612 : Int) * 16692830031825390797600433 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082P01LogY ^ 2) * q11EdgeS005G019082P01LogH5)) = q11EdgeS005G019082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P01LogY ^ 2) 4 1 q11EdgeS005G019082P01LogH5 q11EdgeS005G019082P01LogH4 q11EdgeS005G019082P01LogH5_exact hBridge32
theorem q11EdgeS005G019082P01LogH3_exact : hsum (q11EdgeS005G019082P01LogY ^ 2) 3 3 = q11EdgeS005G019082P01LogH3 := by
  have hBridge1 : q11EdgeS005G019082P01LogY = N3.frac (-65343333755) (2133679921797) := by simp only [q11EdgeS005G019082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65343333755 : Int) * (-65343333755 : Int) * (4552590008679652035709209 : Int) = (4269751266217322400025 : Int) * 2133679921797 * 2133679921797 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) = N3.frac (4269751266217322400025) (4552590008679652035709209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P01LogY ^ 2) = (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) := pow_two q11EdgeS005G019082P01LogY
  have hBridge8 : (q11EdgeS005G019082P01LogY ^ 2) = N3.frac (4269751266217322400025) (4552590008679652035709209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P01LogH3 = N3.frac (76051089271859172249032144340914561618275704319597) (531969278536331384411101799966016074912545923412479) := by simp only [q11EdgeS005G019082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P01LogH4 = N3.frac (1856182142847115862755612) (16692830031825390797600433) := by simp only [q11EdgeS005G019082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16692830031825390797600433 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (75995611219475912058728828566573724987506560487497 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4269751266217322400025 : Int) * (1856182142847115862755612 : Int) * (75995611219475912058728828566573724987506560487497 : Int) = (7925436054751455757616539191548090109877690300 : Int) * 4552590008679652035709209 * 16692830031825390797600433 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P01LogY ^ 2) * q11EdgeS005G019082P01LogH4) = N3.frac (7925436054751455757616539191548090109877690300) (75995611219475912058728828566573724987506560487497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (75995611219475912058728828566573724987506560487497 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (531969278536331384411101799966016074912545923412479 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 75995611219475912058728828566573724987506560487497 + (7925436054751455757616539191548090109877690300 : Int) * 7) * (531969278536331384411101799966016074912545923412479 : Int) = (76051089271859172249032144340914561618275704319597 : Int) * 7 * 75995611219475912058728828566573724987506560487497 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082P01LogY ^ 2) * q11EdgeS005G019082P01LogH4)) = N3.frac (76051089271859172249032144340914561618275704319597) (531969278536331384411101799966016074912545923412479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (531969278536331384411101799966016074912545923412479 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (531969278536331384411101799966016074912545923412479 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (76051089271859172249032144340914561618275704319597 : Int) * 531969278536331384411101799966016074912545923412479 = (76051089271859172249032144340914561618275704319597 : Int) * 531969278536331384411101799966016074912545923412479 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082P01LogY ^ 2) * q11EdgeS005G019082P01LogH4)) = q11EdgeS005G019082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P01LogY ^ 2) 3 2 q11EdgeS005G019082P01LogH4 q11EdgeS005G019082P01LogH3 q11EdgeS005G019082P01LogH4_exact hBridge32
theorem q11EdgeS005G019082P01LogH2_exact : hsum (q11EdgeS005G019082P01LogY ^ 2) 2 4 = q11EdgeS005G019082P01LogH2 := by
  have hBridge1 : q11EdgeS005G019082P01LogY = N3.frac (-65343333755) (2133679921797) := by simp only [q11EdgeS005G019082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65343333755 : Int) * (-65343333755 : Int) * (4552590008679652035709209 : Int) = (4269751266217322400025 : Int) * 2133679921797 * 2133679921797 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) = N3.frac (4269751266217322400025) (4552590008679652035709209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P01LogY ^ 2) = (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) := pow_two q11EdgeS005G019082P01LogY
  have hBridge8 : (q11EdgeS005G019082P01LogY ^ 2) = N3.frac (4269751266217322400025) (4552590008679652035709209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P01LogH2 = N3.frac (346208802651800537908487332979978800442629990676551101882478956991515681248) (1729884301706446520527689904076389415685796355269934097329092341815861299365) := by simp only [q11EdgeS005G019082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P01LogH3 = N3.frac (76051089271859172249032144340914561618275704319597) (531969278536331384411101799966016074912545923412479) := by simp only [q11EdgeS005G019082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (531969278536331384411101799966016074912545923412479 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (345976860341289304105537980815277883137159271053986819465818468363172259873 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4269751266217322400025 : Int) * (76051089271859172249032144340914561618275704319597 : Int) * (345976860341289304105537980815277883137159271053986819465818468363172259873 : Int) = (46388462102246760589870432940183461094143924512856483332097725668684275 : Int) * 4552590008679652035709209 * 531969278536331384411101799966016074912545923412479 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P01LogY ^ 2) * q11EdgeS005G019082P01LogH3) = N3.frac (46388462102246760589870432940183461094143924512856483332097725668684275) (345976860341289304105537980815277883137159271053986819465818468363172259873) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (345976860341289304105537980815277883137159271053986819465818468363172259873 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1729884301706446520527689904076389415685796355269934097329092341815861299365 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 345976860341289304105537980815277883137159271053986819465818468363172259873 + (46388462102246760589870432940183461094143924512856483332097725668684275 : Int) * 5) * (1729884301706446520527689904076389415685796355269934097329092341815861299365 : Int) = (346208802651800537908487332979978800442629990676551101882478956991515681248 : Int) * 5 * 345976860341289304105537980815277883137159271053986819465818468363172259873 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082P01LogY ^ 2) * q11EdgeS005G019082P01LogH3)) = N3.frac (346208802651800537908487332979978800442629990676551101882478956991515681248) (1729884301706446520527689904076389415685796355269934097329092341815861299365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1729884301706446520527689904076389415685796355269934097329092341815861299365 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1729884301706446520527689904076389415685796355269934097329092341815861299365 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (346208802651800537908487332979978800442629990676551101882478956991515681248 : Int) * 1729884301706446520527689904076389415685796355269934097329092341815861299365 = (346208802651800537908487332979978800442629990676551101882478956991515681248 : Int) * 1729884301706446520527689904076389415685796355269934097329092341815861299365 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082P01LogY ^ 2) * q11EdgeS005G019082P01LogH3)) = q11EdgeS005G019082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P01LogY ^ 2) 2 3 q11EdgeS005G019082P01LogH3 q11EdgeS005G019082P01LogH2 q11EdgeS005G019082P01LogH3_exact hBridge32
theorem q11EdgeS005G019082P01LogH1_exact : hsum (q11EdgeS005G019082P01LogY ^ 2) 1 5 = q11EdgeS005G019082P01LogH1 := by
  have hBridge1 : q11EdgeS005G019082P01LogY = N3.frac (-65343333755) (2133679921797) := by simp only [q11EdgeS005G019082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65343333755 : Int) * (-65343333755 : Int) * (4552590008679652035709209 : Int) = (4269751266217322400025 : Int) * 2133679921797 * 2133679921797 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) = N3.frac (4269751266217322400025) (4552590008679652035709209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P01LogY ^ 2) = (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) := pow_two q11EdgeS005G019082P01LogY
  have hBridge8 : (q11EdgeS005G019082P01LogY ^ 2) = N3.frac (4269751266217322400025) (4552590008679652035709209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P01LogH1 = N3.frac (525325910969402632735491117174877075306006736586792289621323117123786781347654805944145956585203059) (1575090797624109033147383562128977974019902049105628917776565382790090218690745944591610326807270457) := by simp only [q11EdgeS005G019082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P01LogH2 = N3.frac (346208802651800537908487332979978800442629990676551101882478956991515681248) (1729884301706446520527689904076389415685796355269934097329092341815861299365) := by simp only [q11EdgeS005G019082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1729884301706446520527689904076389415685796355269934097329092341815861299365 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1575090797624109033147383562128977974019902049105628917776565382790090218690745944591610326807270457 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4269751266217322400025 : Int) * (346208802651800537908487332979978800442629990676551101882478956991515681248 : Int) * (1575090797624109033147383562128977974019902049105628917776565382790090218690745944591610326807270457 : Int) = (295645094699621686363263131884417299372720218249317029134656193756708450739491080275847649446240 : Int) * 4552590008679652035709209 * 1729884301706446520527689904076389415685796355269934097329092341815861299365 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P01LogY ^ 2) * q11EdgeS005G019082P01LogH2) = N3.frac (295645094699621686363263131884417299372720218249317029134656193756708450739491080275847649446240) (1575090797624109033147383562128977974019902049105628917776565382790090218690745944591610326807270457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1575090797624109033147383562128977974019902049105628917776565382790090218690745944591610326807270457 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1575090797624109033147383562128977974019902049105628917776565382790090218690745944591610326807270457 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1575090797624109033147383562128977974019902049105628917776565382790090218690745944591610326807270457 + (295645094699621686363263131884417299372720218249317029134656193756708450739491080275847649446240 : Int) * 3) * (1575090797624109033147383562128977974019902049105628917776565382790090218690745944591610326807270457 : Int) = (525325910969402632735491117174877075306006736586792289621323117123786781347654805944145956585203059 : Int) * 3 * 1575090797624109033147383562128977974019902049105628917776565382790090218690745944591610326807270457 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082P01LogY ^ 2) * q11EdgeS005G019082P01LogH2)) = N3.frac (525325910969402632735491117174877075306006736586792289621323117123786781347654805944145956585203059) (1575090797624109033147383562128977974019902049105628917776565382790090218690745944591610326807270457) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1575090797624109033147383562128977974019902049105628917776565382790090218690745944591610326807270457 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1575090797624109033147383562128977974019902049105628917776565382790090218690745944591610326807270457 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (525325910969402632735491117174877075306006736586792289621323117123786781347654805944145956585203059 : Int) * 1575090797624109033147383562128977974019902049105628917776565382790090218690745944591610326807270457 = (525325910969402632735491117174877075306006736586792289621323117123786781347654805944145956585203059 : Int) * 1575090797624109033147383562128977974019902049105628917776565382790090218690745944591610326807270457 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082P01LogY ^ 2) * q11EdgeS005G019082P01LogH2)) = q11EdgeS005G019082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P01LogY ^ 2) 1 4 q11EdgeS005G019082P01LogH2 q11EdgeS005G019082P01LogH1 q11EdgeS005G019082P01LogH2_exact hBridge32
theorem q11EdgeS005G019082P01LogH0_exact : hsum (q11EdgeS005G019082P01LogY ^ 2) 0 6 = q11EdgeS005G019082P01LogH0 := by
  have hBridge1 : q11EdgeS005G019082P01LogY = N3.frac (-65343333755) (2133679921797) := by simp only [q11EdgeS005G019082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65343333755 : Int) * (-65343333755 : Int) * (4552590008679652035709209 : Int) = (4269751266217322400025 : Int) * 2133679921797 * 2133679921797 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) = N3.frac (4269751266217322400025) (4552590008679652035709209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P01LogY ^ 2) = (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) := pow_two q11EdgeS005G019082P01LogY
  have hBridge8 : (q11EdgeS005G019082P01LogY ^ 2) = N3.frac (4269751266217322400025) (4552590008679652035709209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P01LogH0 = N3.frac (7172985639000320966507539921519706584287284935508331284720220017231735233627866352756374269039275926684657761636271320214988) (7170742628026782591241386635224530767991021223123745445777436474514704207901263782944224425269524467451241443160087468538513) := by simp only [q11EdgeS005G019082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P01LogH1 = N3.frac (525325910969402632735491117174877075306006736586792289621323117123786781347654805944145956585203059) (1575090797624109033147383562128977974019902049105628917776565382790090218690745944591610326807270457) := by simp only [q11EdgeS005G019082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1575090797624109033147383562128977974019902049105628917776565382790090218690745944591610326807270457 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7170742628026782591241386635224530767991021223123745445777436474514704207901263782944224425269524467451241443160087468538513 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4269751266217322400025 : Int) * (525325910969402632735491117174877075306006736586792289621323117123786781347654805944145956585203059 : Int) * (7170742628026782591241386635224530767991021223123745445777436474514704207901263782944224425269524467451241443160087468538513 : Int) = (2243010973538375266153286295175816296263712384585838942783542717031025726602569812149843769751459233416318476183851676475 : Int) * 4552590008679652035709209 * 1575090797624109033147383562128977974019902049105628917776565382790090218690745944591610326807270457 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P01LogY ^ 2) * q11EdgeS005G019082P01LogH1) = N3.frac (2243010973538375266153286295175816296263712384585838942783542717031025726602569812149843769751459233416318476183851676475) (7170742628026782591241386635224530767991021223123745445777436474514704207901263782944224425269524467451241443160087468538513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7170742628026782591241386635224530767991021223123745445777436474514704207901263782944224425269524467451241443160087468538513 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7170742628026782591241386635224530767991021223123745445777436474514704207901263782944224425269524467451241443160087468538513 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7170742628026782591241386635224530767991021223123745445777436474514704207901263782944224425269524467451241443160087468538513 + (2243010973538375266153286295175816296263712384585838942783542717031025726602569812149843769751459233416318476183851676475 : Int) * 1) * (7170742628026782591241386635224530767991021223123745445777436474514704207901263782944224425269524467451241443160087468538513 : Int) = (7172985639000320966507539921519706584287284935508331284720220017231735233627866352756374269039275926684657761636271320214988 : Int) * 1 * 7170742628026782591241386635224530767991021223123745445777436474514704207901263782944224425269524467451241443160087468538513 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082P01LogY ^ 2) * q11EdgeS005G019082P01LogH1)) = N3.frac (7172985639000320966507539921519706584287284935508331284720220017231735233627866352756374269039275926684657761636271320214988) (7170742628026782591241386635224530767991021223123745445777436474514704207901263782944224425269524467451241443160087468538513) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7170742628026782591241386635224530767991021223123745445777436474514704207901263782944224425269524467451241443160087468538513 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7170742628026782591241386635224530767991021223123745445777436474514704207901263782944224425269524467451241443160087468538513 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7172985639000320966507539921519706584287284935508331284720220017231735233627866352756374269039275926684657761636271320214988 : Int) * 7170742628026782591241386635224530767991021223123745445777436474514704207901263782944224425269524467451241443160087468538513 = (7172985639000320966507539921519706584287284935508331284720220017231735233627866352756374269039275926684657761636271320214988 : Int) * 7170742628026782591241386635224530767991021223123745445777436474514704207901263782944224425269524467451241443160087468538513 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082P01LogY ^ 2) * q11EdgeS005G019082P01LogH1)) = q11EdgeS005G019082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P01LogY ^ 2) 0 5 q11EdgeS005G019082P01LogH1 q11EdgeS005G019082P01LogH0 q11EdgeS005G019082P01LogH1_exact hBridge32
theorem q11EdgeS005G019082P01LogP0_exact : (q11EdgeS005G019082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G019082P01LogP0 := by
  have hBridge1 : q11EdgeS005G019082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G019082P01LogP1_exact : (q11EdgeS005G019082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G019082P01LogP1 := by
  have hBridge1 : q11EdgeS005G019082P01LogP1 = N3.frac (4269751266217322400025) (4552590008679652035709209) := by simp only [q11EdgeS005G019082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P01LogY = N3.frac (-65343333755) (2133679921797) := by simp only [q11EdgeS005G019082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65343333755 : Int) * (-65343333755 : Int) * (4552590008679652035709209 : Int) = (4269751266217322400025 : Int) * 2133679921797 * 2133679921797 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) = N3.frac (4269751266217322400025) (4552590008679652035709209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P01LogY ^ 2) = (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) := pow_two q11EdgeS005G019082P01LogY
  have hBridge10 : (q11EdgeS005G019082P01LogY ^ 2) = N3.frac (4269751266217322400025) (4552590008679652035709209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4269751266217322400025 : Int) * (4552590008679652035709209 : Int) = (4269751266217322400025 : Int) * 1 * 4552590008679652035709209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P01LogP0 * (q11EdgeS005G019082P01LogY ^ 2)) = N3.frac (4269751266217322400025) (4552590008679652035709209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4269751266217322400025 : Int) * 4552590008679652035709209 = (4269751266217322400025 : Int) * 4552590008679652035709209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P01LogP0 * (q11EdgeS005G019082P01LogY ^ 2)) = q11EdgeS005G019082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P01LogY ^ 2) 0 q11EdgeS005G019082P01LogP0 q11EdgeS005G019082P01LogP1 q11EdgeS005G019082P01LogP0_exact hBridge19
theorem q11EdgeS005G019082P01LogP2_exact : (q11EdgeS005G019082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G019082P01LogP2 := by
  have hBridge1 : q11EdgeS005G019082P01LogP2 = N3.frac (18230775875364427941321033388852626120000625) (20726075787129794197835135063611015905683607405681) := by simp only [q11EdgeS005G019082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P01LogP1 = N3.frac (4269751266217322400025) (4552590008679652035709209) := by simp only [q11EdgeS005G019082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P01LogY = N3.frac (-65343333755) (2133679921797) := by simp only [q11EdgeS005G019082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65343333755 : Int) * (-65343333755 : Int) * (4552590008679652035709209 : Int) = (4269751266217322400025 : Int) * 2133679921797 * 2133679921797 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) = N3.frac (4269751266217322400025) (4552590008679652035709209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P01LogY ^ 2) = (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) := pow_two q11EdgeS005G019082P01LogY
  have hBridge10 : (q11EdgeS005G019082P01LogY ^ 2) = N3.frac (4269751266217322400025) (4552590008679652035709209) := hBridge9.trans hBridge8
  have hInt11 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20726075787129794197835135063611015905683607405681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4269751266217322400025 : Int) * (4269751266217322400025 : Int) * (20726075787129794197835135063611015905683607405681 : Int) = (18230775875364427941321033388852626120000625 : Int) * 4552590008679652035709209 * 4552590008679652035709209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P01LogP1 * (q11EdgeS005G019082P01LogY ^ 2)) = N3.frac (18230775875364427941321033388852626120000625) (20726075787129794197835135063611015905683607405681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20726075787129794197835135063611015905683607405681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20726075787129794197835135063611015905683607405681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18230775875364427941321033388852626120000625 : Int) * 20726075787129794197835135063611015905683607405681 = (18230775875364427941321033388852626120000625 : Int) * 20726075787129794197835135063611015905683607405681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P01LogP1 * (q11EdgeS005G019082P01LogY ^ 2)) = q11EdgeS005G019082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P01LogY ^ 2) 1 q11EdgeS005G019082P01LogP1 q11EdgeS005G019082P01LogP2 q11EdgeS005G019082P01LogP1_exact hBridge19
theorem q11EdgeS005G019082P01LogP3_exact : (q11EdgeS005G019082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G019082P01LogP3 := by
  have hBridge1 : q11EdgeS005G019082P01LogP3 = N3.frac (77840878377961480381373323776200827508375948303963789479500015625) (94357325547624355665146722040530331764679801196541859854314127735410616329) := by simp only [q11EdgeS005G019082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P01LogP2 = N3.frac (18230775875364427941321033388852626120000625) (20726075787129794197835135063611015905683607405681) := by simp only [q11EdgeS005G019082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P01LogY = N3.frac (-65343333755) (2133679921797) := by simp only [q11EdgeS005G019082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65343333755 : Int) * (-65343333755 : Int) * (4552590008679652035709209 : Int) = (4269751266217322400025 : Int) * 2133679921797 * 2133679921797 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) = N3.frac (4269751266217322400025) (4552590008679652035709209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P01LogY ^ 2) = (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) := pow_two q11EdgeS005G019082P01LogY
  have hBridge10 : (q11EdgeS005G019082P01LogY ^ 2) = N3.frac (4269751266217322400025) (4552590008679652035709209) := hBridge9.trans hBridge8
  have hInt11 : (20726075787129794197835135063611015905683607405681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (94357325547624355665146722040530331764679801196541859854314127735410616329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18230775875364427941321033388852626120000625 : Int) * (4269751266217322400025 : Int) * (94357325547624355665146722040530331764679801196541859854314127735410616329 : Int) = (77840878377961480381373323776200827508375948303963789479500015625 : Int) * 20726075787129794197835135063611015905683607405681 * 4552590008679652035709209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P01LogP2 * (q11EdgeS005G019082P01LogY ^ 2)) = N3.frac (77840878377961480381373323776200827508375948303963789479500015625) (94357325547624355665146722040530331764679801196541859854314127735410616329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (94357325547624355665146722040530331764679801196541859854314127735410616329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (94357325547624355665146722040530331764679801196541859854314127735410616329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (77840878377961480381373323776200827508375948303963789479500015625 : Int) * 94357325547624355665146722040530331764679801196541859854314127735410616329 = (77840878377961480381373323776200827508375948303963789479500015625 : Int) * 94357325547624355665146722040530331764679801196541859854314127735410616329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P01LogP2 * (q11EdgeS005G019082P01LogY ^ 2)) = q11EdgeS005G019082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P01LogY ^ 2) 2 q11EdgeS005G019082P01LogP2 q11EdgeS005G019082P01LogP3 q11EdgeS005G019082P01LogP2_exact hBridge19
theorem q11EdgeS005G019082P01LogP4_exact : (q11EdgeS005G019082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G019082P01LogP4 := by
  have hBridge1 : q11EdgeS005G019082P01LogP4 = N3.frac (332361189017769623866755629995543386952691190685311244823655411712242320182650000390625) (429570217533847918131104607853357629278155104301535159393608740760933696006567075797711907311073761) := by simp only [q11EdgeS005G019082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P01LogP3 = N3.frac (77840878377961480381373323776200827508375948303963789479500015625) (94357325547624355665146722040530331764679801196541859854314127735410616329) := by simp only [q11EdgeS005G019082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P01LogY = N3.frac (-65343333755) (2133679921797) := by simp only [q11EdgeS005G019082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65343333755 : Int) * (-65343333755 : Int) * (4552590008679652035709209 : Int) = (4269751266217322400025 : Int) * 2133679921797 * 2133679921797 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) = N3.frac (4269751266217322400025) (4552590008679652035709209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P01LogY ^ 2) = (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) := pow_two q11EdgeS005G019082P01LogY
  have hBridge10 : (q11EdgeS005G019082P01LogY ^ 2) = N3.frac (4269751266217322400025) (4552590008679652035709209) := hBridge9.trans hBridge8
  have hInt11 : (94357325547624355665146722040530331764679801196541859854314127735410616329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (429570217533847918131104607853357629278155104301535159393608740760933696006567075797711907311073761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (77840878377961480381373323776200827508375948303963789479500015625 : Int) * (4269751266217322400025 : Int) * (429570217533847918131104607853357629278155104301535159393608740760933696006567075797711907311073761 : Int) = (332361189017769623866755629995543386952691190685311244823655411712242320182650000390625 : Int) * 94357325547624355665146722040530331764679801196541859854314127735410616329 * 4552590008679652035709209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P01LogP3 * (q11EdgeS005G019082P01LogY ^ 2)) = N3.frac (332361189017769623866755629995543386952691190685311244823655411712242320182650000390625) (429570217533847918131104607853357629278155104301535159393608740760933696006567075797711907311073761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (429570217533847918131104607853357629278155104301535159393608740760933696006567075797711907311073761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (429570217533847918131104607853357629278155104301535159393608740760933696006567075797711907311073761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (332361189017769623866755629995543386952691190685311244823655411712242320182650000390625 : Int) * 429570217533847918131104607853357629278155104301535159393608740760933696006567075797711907311073761 = (332361189017769623866755629995543386952691190685311244823655411712242320182650000390625 : Int) * 429570217533847918131104607853357629278155104301535159393608740760933696006567075797711907311073761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P01LogP3 * (q11EdgeS005G019082P01LogY ^ 2)) = q11EdgeS005G019082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P01LogY ^ 2) 3 q11EdgeS005G019082P01LogP3 q11EdgeS005G019082P01LogP4 q11EdgeS005G019082P01LogP3_exact hBridge19
theorem q11EdgeS005G019082P01LogP5_exact : (q11EdgeS005G019082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G019082P01LogP5 := by
  have hBridge1 : q11EdgeS005G019082P01LogP5 = N3.frac (1419099607650116679273928033517363805119993462442231215882245405145295026265531186099239582730707812509765625) (1955657080370940706702196355061235663997551242670112394302937220322192056700344668075697570528052127486702211770932945965049) := by simp only [q11EdgeS005G019082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P01LogP4 = N3.frac (332361189017769623866755629995543386952691190685311244823655411712242320182650000390625) (429570217533847918131104607853357629278155104301535159393608740760933696006567075797711907311073761) := by simp only [q11EdgeS005G019082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P01LogY = N3.frac (-65343333755) (2133679921797) := by simp only [q11EdgeS005G019082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65343333755 : Int) * (-65343333755 : Int) * (4552590008679652035709209 : Int) = (4269751266217322400025 : Int) * 2133679921797 * 2133679921797 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) = N3.frac (4269751266217322400025) (4552590008679652035709209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P01LogY ^ 2) = (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) := pow_two q11EdgeS005G019082P01LogY
  have hBridge10 : (q11EdgeS005G019082P01LogY ^ 2) = N3.frac (4269751266217322400025) (4552590008679652035709209) := hBridge9.trans hBridge8
  have hInt11 : (429570217533847918131104607853357629278155104301535159393608740760933696006567075797711907311073761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1955657080370940706702196355061235663997551242670112394302937220322192056700344668075697570528052127486702211770932945965049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (332361189017769623866755629995543386952691190685311244823655411712242320182650000390625 : Int) * (4269751266217322400025 : Int) * (1955657080370940706702196355061235663997551242670112394302937220322192056700344668075697570528052127486702211770932945965049 : Int) = (1419099607650116679273928033517363805119993462442231215882245405145295026265531186099239582730707812509765625 : Int) * 429570217533847918131104607853357629278155104301535159393608740760933696006567075797711907311073761 * 4552590008679652035709209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P01LogP4 * (q11EdgeS005G019082P01LogY ^ 2)) = N3.frac (1419099607650116679273928033517363805119993462442231215882245405145295026265531186099239582730707812509765625) (1955657080370940706702196355061235663997551242670112394302937220322192056700344668075697570528052127486702211770932945965049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1955657080370940706702196355061235663997551242670112394302937220322192056700344668075697570528052127486702211770932945965049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1955657080370940706702196355061235663997551242670112394302937220322192056700344668075697570528052127486702211770932945965049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1419099607650116679273928033517363805119993462442231215882245405145295026265531186099239582730707812509765625 : Int) * 1955657080370940706702196355061235663997551242670112394302937220322192056700344668075697570528052127486702211770932945965049 = (1419099607650116679273928033517363805119993462442231215882245405145295026265531186099239582730707812509765625 : Int) * 1955657080370940706702196355061235663997551242670112394302937220322192056700344668075697570528052127486702211770932945965049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P01LogP4 * (q11EdgeS005G019082P01LogY ^ 2)) = q11EdgeS005G019082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P01LogY ^ 2) 4 q11EdgeS005G019082P01LogP4 q11EdgeS005G019082P01LogP5 q11EdgeS005G019082P01LogP4_exact hBridge19
theorem q11EdgeS005G019082P01LogP6_exact : (q11EdgeS005G019082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G019082P01LogP6 := by
  have hBridge1 : q11EdgeS005G019082P01LogP6 = N3.frac (6059202346652591108986629389114747754546791512814183548248192011293309821572959032954430460296323083486179379788671234375244140625) (8903304884500363910716115766193082091395006467275072747666068156019647527311371576122203492415327528854346693508895229590318114111934175399641436241) := by simp only [q11EdgeS005G019082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P01LogP5 = N3.frac (1419099607650116679273928033517363805119993462442231215882245405145295026265531186099239582730707812509765625) (1955657080370940706702196355061235663997551242670112394302937220322192056700344668075697570528052127486702211770932945965049) := by simp only [q11EdgeS005G019082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P01LogY = N3.frac (-65343333755) (2133679921797) := by simp only [q11EdgeS005G019082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65343333755 : Int) * (-65343333755 : Int) * (4552590008679652035709209 : Int) = (4269751266217322400025 : Int) * 2133679921797 * 2133679921797 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) = N3.frac (4269751266217322400025) (4552590008679652035709209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P01LogY ^ 2) = (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) := pow_two q11EdgeS005G019082P01LogY
  have hBridge10 : (q11EdgeS005G019082P01LogY ^ 2) = N3.frac (4269751266217322400025) (4552590008679652035709209) := hBridge9.trans hBridge8
  have hInt11 : (1955657080370940706702196355061235663997551242670112394302937220322192056700344668075697570528052127486702211770932945965049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8903304884500363910716115766193082091395006467275072747666068156019647527311371576122203492415327528854346693508895229590318114111934175399641436241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1419099607650116679273928033517363805119993462442231215882245405145295026265531186099239582730707812509765625 : Int) * (4269751266217322400025 : Int) * (8903304884500363910716115766193082091395006467275072747666068156019647527311371576122203492415327528854346693508895229590318114111934175399641436241 : Int) = (6059202346652591108986629389114747754546791512814183548248192011293309821572959032954430460296323083486179379788671234375244140625 : Int) * 1955657080370940706702196355061235663997551242670112394302937220322192056700344668075697570528052127486702211770932945965049 * 4552590008679652035709209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P01LogP5 * (q11EdgeS005G019082P01LogY ^ 2)) = N3.frac (6059202346652591108986629389114747754546791512814183548248192011293309821572959032954430460296323083486179379788671234375244140625) (8903304884500363910716115766193082091395006467275072747666068156019647527311371576122203492415327528854346693508895229590318114111934175399641436241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8903304884500363910716115766193082091395006467275072747666068156019647527311371576122203492415327528854346693508895229590318114111934175399641436241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8903304884500363910716115766193082091395006467275072747666068156019647527311371576122203492415327528854346693508895229590318114111934175399641436241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6059202346652591108986629389114747754546791512814183548248192011293309821572959032954430460296323083486179379788671234375244140625 : Int) * 8903304884500363910716115766193082091395006467275072747666068156019647527311371576122203492415327528854346693508895229590318114111934175399641436241 = (6059202346652591108986629389114747754546791512814183548248192011293309821572959032954430460296323083486179379788671234375244140625 : Int) * 8903304884500363910716115766193082091395006467275072747666068156019647527311371576122203492415327528854346693508895229590318114111934175399641436241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P01LogP5 * (q11EdgeS005G019082P01LogY ^ 2)) = q11EdgeS005G019082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P01LogY ^ 2) 5 q11EdgeS005G019082P01LogP5 q11EdgeS005G019082P01LogP6 q11EdgeS005G019082P01LogP5_exact hBridge19
def q11EdgeS005G019082P01LogPositive : QI := ⟨((-67365519923 : Rat) / 1099511627776), ((-67365519921 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G019082P01LogPositive_exact : logPos q11EdgeS005G019082P01LogArgument q11EdgeS005G019082P01LogK = q11EdgeS005G019082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G019082P01LogArgument q11EdgeS005G019082P01LogK q11EdgeS005G019082P01LogDown q11EdgeS005G019082P01LogUp q11EdgeS005G019082P01LogY q11EdgeS005G019082P01LogH0 q11EdgeS005G019082P01LogP6 q11EdgeS005G019082P01LogPositive
    q11EdgeS005G019082P01LogDown_exact q11EdgeS005G019082P01LogUp_exact q11EdgeS005G019082P01LogY_exact q11EdgeS005G019082P01LogH0_exact q11EdgeS005G019082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P01LogDown = N3.frac (1034168294021) (1099511627776) := by simp only [q11EdgeS005G019082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082P01LogUp = N3.frac (517084147011) (549755813888) := by simp only [q11EdgeS005G019082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082P01LogY = N3.frac (-65343333755) (2133679921797) := by simp only [q11EdgeS005G019082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G019082P01LogH0 = N3.frac (7172985639000320966507539921519706584287284935508331284720220017231735233627866352756374269039275926684657761636271320214988) (7170742628026782591241386635224530767991021223123745445777436474514704207901263782944224425269524467451241443160087468538513) := by simp only [q11EdgeS005G019082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082P01LogP6 = N3.frac (6059202346652591108986629389114747754546791512814183548248192011293309821572959032954430460296323083486179379788671234375244140625) (8903304884500363910716115766193082091395006467275072747666068156019647527311371576122203492415327528854346693508895229590318114111934175399641436241) := by simp only [q11EdgeS005G019082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1034168294021 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G019082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2133679921797 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-65343333755 : Int) * 1 < (0 : Int) * 2133679921797 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G019082P01LogY) = N3.frac (65343333755) (2133679921797) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-65343333755) (2133679921797))
  have hInt18 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7170742628026782591241386635224530767991021223123745445777436474514704207901263782944224425269524467451241443160087468538513 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15300069569794599739701442852995717774583102514152840470800135560809669457841355337889901154121896236358742914352380850422934115722667861 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-65343333755 : Int) * (7172985639000320966507539921519706584287284935508331284720220017231735233627866352756374269039275926684657761636271320214988 : Int) * (15300069569794599739701442852995717774583102514152840470800135560809669457841355337889901154121896236358742914352380850422934115722667861 : Int) = (-468706794629019917466626357815848694146755098343704541720581268383005126548738570556694328065527570080892502756550111790542439237319940 : Int) * 2133679921797 * 7170742628026782591241386635224530767991021223123745445777436474514704207901263782944224425269524467451241443160087468538513 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogH0) = N3.frac (-468706794629019917466626357815848694146755098343704541720581268383005126548738570556694328065527570080892502756550111790542439237319940) (15300069569794599739701442852995717774583102514152840470800135560809669457841355337889901154121896236358742914352380850422934115722667861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15300069569794599739701442852995717774583102514152840470800135560809669457841355337889901154121896236358742914352380850422934115722667861 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15300069569794599739701442852995717774583102514152840470800135560809669457841355337889901154121896236358742914352380850422934115722667861 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-468706794629019917466626357815848694146755098343704541720581268383005126548738570556694328065527570080892502756550111790542439237319940 : Int) * (15300069569794599739701442852995717774583102514152840470800135560809669457841355337889901154121896236358742914352380850422934115722667861 : Int) = (-937413589258039834933252715631697388293510196687409083441162536766010253097477141113388656131055140161785005513100223581084878474639880 : Int) * 1 * 15300069569794599739701442852995717774583102514152840470800135560809669457841355337889901154121896236358742914352380850422934115722667861 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogH0)) = N3.frac (-937413589258039834933252715631697388293510196687409083441162536766010253097477141113388656131055140161785005513100223581084878474639880) (15300069569794599739701442852995717774583102514152840470800135560809669457841355337889901154121896236358742914352380850422934115722667861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8903304884500363910716115766193082091395006467275072747666068156019647527311371576122203492415327528854346693508895229590318114111934175399641436241 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18996802869695584586434802978278454133170098605731786459927622217406473530869231726209231780212056324410083714009585100996136314066704233471118620900537641645077 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (65343333755 : Int) * (6059202346652591108986629389114747754546791512814183548248192011293309821572959032954430460296323083486179379788671234375244140625 : Int) * (18996802869695584586434802978278454133170098605731786459927622217406473530869231726209231780212056324410083714009585100996136314066704233471118620900537641645077 : Int) = (395928481226399467870058904005416726517987816586218554891011756169263472869661361173283393273080915443548148143330045835749406790467529296875 : Int) * 2133679921797 * 8903304884500363910716115766193082091395006467275072747666068156019647527311371576122203492415327528854346693508895229590318114111934175399641436241 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G019082P01LogY) * q11EdgeS005G019082P01LogP6) = N3.frac (395928481226399467870058904005416726517987816586218554891011756169263472869661361173283393273080915443548148143330045835749406790467529296875) (18996802869695584586434802978278454133170098605731786459927622217406473530869231726209231780212056324410083714009585100996136314066704233471118620900537641645077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2133679921797 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-65343333755 : Int) * (-65343333755 : Int) * (4552590008679652035709209 : Int) = (4269751266217322400025 : Int) * 2133679921797 * 2133679921797 := by decide +kernel
  have hBridge37 : (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) = N3.frac (4269751266217322400025) (4552590008679652035709209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G019082P01LogY ^ 2) = (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogY) := pow_two q11EdgeS005G019082P01LogY
  have hBridge39 : (q11EdgeS005G019082P01LogY ^ 2) = N3.frac (4269751266217322400025) (4552590008679652035709209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4552590008679652035709209 - (4269751266217322400025 : Int) * 1) * (4552590008679652035709209 : Int) = (4548320257413434713309184 : Int) * 1 * 4552590008679652035709209 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G019082P01LogY ^ 2)) = N3.frac (4548320257413434713309184) (4552590008679652035709209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18996802869695584586434802978278454133170098605731786459927622217406473530869231726209231780212056324410083714009585100996136314066704233471118620900537641645077 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4552590008679652035709209 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (18978986281126809054951709140711548330706905882850923234845836429679785182902459862405618247361377441034209941545890345255250904430060175057645830911578972618752 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4548320257413434713309184 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (395928481226399467870058904005416726517987816586218554891011756169263472869661361173283393273080915443548148143330045835749406790467529296875 : Int) * 4552590008679652035709209 * (18978986281126809054951709140711548330706905882850923234845836429679785182902459862405618247361377441034209941545890345255250904430060175057645830911578972618752 : Int) = (395928481226399467870058904005416726517987816586218554891011756169263472869661361173283393273080915443548148143330045835749406790467529296875 : Int) * 18996802869695584586434802978278454133170098605731786459927622217406473530869231726209231780212056324410083714009585100996136314066704233471118620900537641645077 * (4548320257413434713309184 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G019082P01LogY) * q11EdgeS005G019082P01LogP6) / ((1 : Rat) - (q11EdgeS005G019082P01LogY ^ 2))) = N3.frac (395928481226399467870058904005416726517987816586218554891011756169263472869661361173283393273080915443548148143330045835749406790467529296875) (18978986281126809054951709140711548330706905882850923234845836429679785182902459862405618247361377441034209941545890345255250904430060175057645830911578972618752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (18978986281126809054951709140711548330706905882850923234845836429679785182902459862405618247361377441034209941545890345255250904430060175057645830911578972618752 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (9489493140563404527475854570355774165353452941425461617422918214839892591451229931202809123680688720517104970772945172627625452215030087528822915455789486309376 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (395928481226399467870058904005416726517987816586218554891011756169263472869661361173283393273080915443548148143330045835749406790467529296875 : Int) * (9489493140563404527475854570355774165353452941425461617422918214839892591451229931202809123680688720517104970772945172627625452215030087528822915455789486309376 : Int) = (395928481226399467870058904005416726517987816586218554891011756169263472869661361173283393273080915443548148143330045835749406790467529296875 : Int) * 1 * 18978986281126809054951709140711548330706905882850923234845836429679785182902459862405618247361377441034209941545890345255250904430060175057645830911578972618752 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G019082P01LogY) * q11EdgeS005G019082P01LogP6) / ((1 : Rat) - (q11EdgeS005G019082P01LogY ^ 2)))) = N3.frac (395928481226399467870058904005416726517987816586218554891011756169263472869661361173283393273080915443548148143330045835749406790467529296875) (9489493140563404527475854570355774165353452941425461617422918214839892591451229931202809123680688720517104970772945172627625452215030087528822915455789486309376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G019082P01LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G019082P01LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G019082P01LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G019082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((517084147011 : Int) * 1099511627776 - (1034168294021 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G019082P01LogUp - q11EdgeS005G019082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1034168294021 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1034168294021 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1034168294021 : Int) = (1 : Int) * 1099511627776 * (1034168294021 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082P01LogUp - q11EdgeS005G019082P01LogDown) / q11EdgeS005G019082P01LogDown) = N3.frac (1) (1034168294021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15300069569794599739701442852995717774583102514152840470800135560809669457841355337889901154121896236358742914352380850422934115722667861 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (9489493140563404527475854570355774165353452941425461617422918214839892591451229931202809123680688720517104970772945172627625452215030087528822915455789486309376 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-937413589258039834933252715631697388293510196687409083441162536766010253097477141113388656131055140161785005513100223581084878474639880 : Int) * 9489493140563404527475854570355774165353452941425461617422918214839892591451229931202809123680688720517104970772945172627625452215030087528822915455789486309376 - (395928481226399467870058904005416726517987816586218554891011756169263472869661361173283393273080915443548148143330045835749406790467529296875 : Int) * 15300069569794599739701442852995717774583102514152840470800135560809669457841355337889901154121896236358742914352380850422934115722667861) * (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 : Int) = (-6395485826395469254155533945521290568726194924496451048137990005519966622393877425010420344889550051933349468560805473223335797512078302402062360143829067252505 : Int) * 15300069569794599739701442852995717774583102514152840470800135560809669457841355337889901154121896236358742914352380850422934115722667861 * 9489493140563404527475854570355774165353452941425461617422918214839892591451229931202809123680688720517104970772945172627625452215030087528822915455789486309376 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P01LogY) * q11EdgeS005G019082P01LogP6) / ((1 : Rat) - (q11EdgeS005G019082P01LogY ^ 2))))) = N3.frac (-6395485826395469254155533945521290568726194924496451048137990005519966622393877425010420344889550051933349468560805473223335797512078302402062360143829067252505) (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G019082P01LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-6395485826395469254155533945521290568726194924496451048137990005519966622393877425010420344889550051933349468560805473223335797512078302402062360143829067252505 : Int) * 1 + (0 : Int) * 104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136) * (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 : Int) = (-6395485826395469254155533945521290568726194924496451048137990005519966622393877425010420344889550051933349468560805473223335797512078302402062360143829067252505 : Int) * 104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P01LogY) * q11EdgeS005G019082P01LogP6) / ((1 : Rat) - (q11EdgeS005G019082P01LogY ^ 2))))) + ((q11EdgeS005G019082P01LogK : Rat) * L2.lo)) = N3.frac (-6395485826395469254155533945521290568726194924496451048137990005519966622393877425010420344889550051933349468560805473223335797512078302402062360143829067252505) (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15300069569794599739701442852995717774583102514152840470800135560809669457841355337889901154121896236358742914352380850422934115722667861 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (9489493140563404527475854570355774165353452941425461617422918214839892591451229931202809123680688720517104970772945172627625452215030087528822915455789486309376 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-937413589258039834933252715631697388293510196687409083441162536766010253097477141113388656131055140161785005513100223581084878474639880 : Int) * 9489493140563404527475854570355774165353452941425461617422918214839892591451229931202809123680688720517104970772945172627625452215030087528822915455789486309376 + (395928481226399467870058904005416726517987816586218554891011756169263472869661361173283393273080915443548148143330045835749406790467529296875 : Int) * 15300069569794599739701442852995717774583102514152840470800135560809669457841355337889901154121896236358742914352380850422934115722667861) * (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 : Int) = (-6395485826395469245445107358540502275584899036377283064742258040623158414791618789286623941757000106121114816553025333465276538358817294015575410753543422721255 : Int) * 15300069569794599739701442852995717774583102514152840470800135560809669457841355337889901154121896236358742914352380850422934115722667861 * 9489493140563404527475854570355774165353452941425461617422918214839892591451229931202809123680688720517104970772945172627625452215030087528822915455789486309376 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P01LogY) * q11EdgeS005G019082P01LogP6) / ((1 : Rat) - (q11EdgeS005G019082P01LogY ^ 2))))) = N3.frac (-6395485826395469245445107358540502275584899036377283064742258040623158414791618789286623941757000106121114816553025333465276538358817294015575410753543422721255) (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1034168294021 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-6395485826395469245445107358540502275584899036377283064742258040623158414791618789286623941757000106121114816553025333465276538358817294015575410753543422721255 : Int) * 1034168294021 + (1 : Int) * 104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136) * (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 : Int) = (-6395485826294533619058481932129861159643580057607546885031535234400937371305854975497953981668599995878872973456449916724184383828559625209854008586966362078439 : Int) * 104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 * 1034168294021 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P01LogY) * q11EdgeS005G019082P01LogP6) / ((1 : Rat) - (q11EdgeS005G019082P01LogY ^ 2))))) + ((q11EdgeS005G019082P01LogUp - q11EdgeS005G019082P01LogDown) / q11EdgeS005G019082P01LogDown)) = N3.frac (-6395485826294533619058481932129861159643580057607546885031535234400937371305854975497953981668599995878872973456449916724184383828559625209854008586966362078439) (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G019082P01LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-6395485826294533619058481932129861159643580057607546885031535234400937371305854975497953981668599995878872973456449916724184383828559625209854008586966362078439 : Int) * 1 + (0 : Int) * 104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136) * (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 : Int) = (-6395485826294533619058481932129861159643580057607546885031535234400937371305854975497953981668599995878872973456449916724184383828559625209854008586966362078439 : Int) * 104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P01LogY) * q11EdgeS005G019082P01LogP6) / ((1 : Rat) - (q11EdgeS005G019082P01LogY ^ 2))))) + ((q11EdgeS005G019082P01LogUp - q11EdgeS005G019082P01LogDown) / q11EdgeS005G019082P01LogDown)) + ((q11EdgeS005G019082P01LogK : Rat) * L2.hi)) = N3.frac (-6395485826294533619058481932129861159643580057607546885031535234400937371305854975497953981668599995878872973456449916724184383828559625209854008586966362078439) (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 : Nat) := by decide +kernel
  have hInt114 : (-67365519923 : Int) * 104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 ≤ (-6395485826395469254155533945521290568726194924496451048137990005519966622393877425010420344889550051933349468560805473223335797512078302402062360143829067252505 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-6395485826395469254155533945521290568726194924496451048137990005519966622393877425010420344889550051933349468560805473223335797512078302402062360143829067252505 : Int) * 1099511627776 < ((-67365519923 : Int)+1) * 104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P01LogY) * q11EdgeS005G019082P01LogP6) / ((1 : Rat) - (q11EdgeS005G019082P01LogY ^ 2))))) + ((q11EdgeS005G019082P01LogK : Rat) * L2.lo))) = N3.frac (-67365519923) 1099511627776 := root129_rdn_cert (-67365519923 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 : Nat) := by decide +kernel
  have hInt118 : ((-67365519921 : Int)-1) * 104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 < (-6395485826294533619058481932129861159643580057607546885031535234400937371305854975497953981668599995878872973456449916724184383828559625209854008586966362078439 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-6395485826294533619058481932129861159643580057607546885031535234400937371305854975497953981668599995878872973456449916724184383828559625209854008586966362078439 : Int) * 1099511627776 ≤ (-67365519921 : Int) * 104384424546197449802234400273913515818887982355680077791652100363238818505963529243230900360487575925688154678502396898903879974365330962817052070013684349403136 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P01LogY) * q11EdgeS005G019082P01LogP6) / ((1 : Rat) - (q11EdgeS005G019082P01LogY ^ 2))))) + ((q11EdgeS005G019082P01LogUp - q11EdgeS005G019082P01LogDown) / q11EdgeS005G019082P01LogDown)) + ((q11EdgeS005G019082P01LogK : Rat) * L2.hi))) = N3.frac (-67365519921) 1099511627776 := root129_rup_cert (-67365519921 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G019082P01LogPositive.lo = N3.frac (-67365519923) (1099511627776) := by simp only [q11EdgeS005G019082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G019082P01LogPositive.hi = N3.frac (-67365519921) (1099511627776) := by simp only [q11EdgeS005G019082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-67365519923 : Int) * 1099511627776 = (-67365519923 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P01LogY) * q11EdgeS005G019082P01LogP6) / ((1 : Rat) - (q11EdgeS005G019082P01LogY ^ 2))))) + ((q11EdgeS005G019082P01LogK : Rat) * L2.lo))) = q11EdgeS005G019082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-67365519921 : Int) * 1099511627776 = (-67365519921 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G019082P01LogY * q11EdgeS005G019082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P01LogY) * q11EdgeS005G019082P01LogP6) / ((1 : Rat) - (q11EdgeS005G019082P01LogY ^ 2))))) + ((q11EdgeS005G019082P01LogUp - q11EdgeS005G019082P01LogDown) / q11EdgeS005G019082P01LogDown)) + ((q11EdgeS005G019082P01LogK : Rat) * L2.hi))) = q11EdgeS005G019082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G019082P01LogValue : QI := ⟨((-67365519923 : Rat) / 1099511627776), ((-67365519921 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G019082P01LogValue_exact : logI q11EdgeS005G019082P01LogArgument = q11EdgeS005G019082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G019082P01LogArgument q11EdgeS005G019082P01LogK q11EdgeS005G019082P01LogPositive q11EdgeS005G019082P01LogValue q11EdgeS005G019082P01LogK_exact q11EdgeS005G019082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P01LogArgument = N3.frac (26549790679160253523956463439374857790129) (28227324058859227128340210835341506250000) := by simp only [q11EdgeS005G019082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28227324058859227128340210835341506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28227324058859227128340210835341506250000 < (26549790679160253523956463439374857790129 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G019082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P01LogPositive.lo = N3.frac (-67365519923) (1099511627776) := by simp only [q11EdgeS005G019082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G019082P01LogPositive.hi = N3.frac (-67365519921) (1099511627776) := by simp only [q11EdgeS005G019082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G019082P01LogValue.lo = N3.frac (-67365519923) (1099511627776) := by simp only [q11EdgeS005G019082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G019082P01LogValue.hi = N3.frac (-67365519921) (1099511627776) := by simp only [q11EdgeS005G019082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-67365519923 : Int) * 1099511627776 = (-67365519923 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082P01LogPositive.lo = q11EdgeS005G019082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-67365519921 : Int) * 1099511627776 = (-67365519921 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G019082P01LogPositive.hi = q11EdgeS005G019082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G019082P01AtanMagnitude : Rat := ((11628391832400381127 : Rat) / 162525601621875000000)
def q11EdgeS005G019082P01AtanReduced : Rat := ((11628391832400381127 : Rat) / 162525601621875000000)
def q11EdgeS005G019082P01AtanRatio : Rat := ((11628391832400381127 : Rat) / 162525601621875000000)
def q11EdgeS005G019082P01AtanDown : Rat := ((19666981547 : Rat) / 274877906944)
def q11EdgeS005G019082P01AtanUp : Rat := ((78667926189 : Rat) / 1099511627776)
def q11EdgeS005G019082P01AtanIndex : Nat := 0
theorem q11EdgeS005G019082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G019082P01AtanArgument = q11EdgeS005G019082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G019082P01AtanArgument = N3.frac (11628391832400381127) (162525601621875000000) := by simp only [q11EdgeS005G019082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (162525601621875000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 162525601621875000000 ≤ (11628391832400381127 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G019082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082P01AtanMagnitude = N3.frac (11628391832400381127) (162525601621875000000) := by simp only [q11EdgeS005G019082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11628391832400381127 : Int) * 162525601621875000000 = (11628391832400381127 : Int) * 162525601621875000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082P01AtanArgument = q11EdgeS005G019082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G019082P01AtanMagnitude = q11EdgeS005G019082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G019082P01AtanMagnitude = N3.frac (11628391832400381127) (162525601621875000000) := by simp only [q11EdgeS005G019082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (162525601621875000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (11628391832400381127 : Int) * 1 ≤ (1 : Int) * 162525601621875000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082P01AtanReduced = N3.frac (11628391832400381127) (162525601621875000000) := by simp only [q11EdgeS005G019082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11628391832400381127 : Int) * 162525601621875000000 = (11628391832400381127 : Int) * 162525601621875000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082P01AtanMagnitude = q11EdgeS005G019082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082P01AtanIndex_exact : atIdx q11EdgeS005G019082P01AtanReduced = q11EdgeS005G019082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G019082P01AtanReduced = N3.frac (11628391832400381127) (162525601621875000000) := by simp only [q11EdgeS005G019082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (162525601621875000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (11628391832400381127 : Int) * 8 < (1 : Int) * 162525601621875000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G019082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G019082P01AtanIndex]
theorem q11EdgeS005G019082P01AtanRatio_exact : (q11EdgeS005G019082P01AtanReduced - (q11EdgeS005G019082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G019082P01AtanReduced * ((q11EdgeS005G019082P01AtanIndex : Rat) / 4)) = q11EdgeS005G019082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G019082P01AtanReduced = N3.frac (11628391832400381127) (162525601621875000000) := by simp only [q11EdgeS005G019082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G019082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G019082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G019082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G019082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((11628391832400381127 : Int) * 1 - (0 : Int) * 162525601621875000000) * (162525601621875000000 : Int) = (11628391832400381127 : Int) * 162525601621875000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G019082P01AtanReduced - ((q11EdgeS005G019082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (11628391832400381127) (162525601621875000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11628391832400381127 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 162525601621875000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P01AtanReduced * ((q11EdgeS005G019082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G019082P01AtanReduced * ((q11EdgeS005G019082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (11628391832400381127 : Int) * 1 * (162525601621875000000 : Int) = (11628391832400381127 : Int) * 162525601621875000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G019082P01AtanReduced - ((q11EdgeS005G019082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082P01AtanReduced * ((q11EdgeS005G019082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11628391832400381127) (162525601621875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G019082P01AtanRatio = N3.frac (11628391832400381127) (162525601621875000000) := by simp only [q11EdgeS005G019082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (162525601621875000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (11628391832400381127 : Int) * 162525601621875000000 = (11628391832400381127 : Int) * 162525601621875000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G019082P01AtanReduced - ((q11EdgeS005G019082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082P01AtanReduced * ((q11EdgeS005G019082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G019082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G019082P01AtanDown_exact : rdn q11EdgeS005G019082P01AtanRatio = q11EdgeS005G019082P01AtanDown := by
  have hBridge1 : q11EdgeS005G019082P01AtanRatio = N3.frac (11628391832400381127) (162525601621875000000) := by simp only [q11EdgeS005G019082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (162525601621875000000 : Nat) := by decide +kernel
  have hInt3 : (78667926188 : Int) * 162525601621875000000 ≤ (11628391832400381127 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (11628391832400381127 : Int) * 1099511627776 < ((78667926188 : Int)+1) * 162525601621875000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G019082P01AtanRatio) = N3.frac (78667926188) 1099511627776 := root129_rdn_cert (78667926188 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082P01AtanDown = N3.frac (19666981547) (274877906944) := by simp only [q11EdgeS005G019082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (78667926188 : Int) * 274877906944 = (19666981547 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G019082P01AtanRatio) = q11EdgeS005G019082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G019082P01AtanUp_exact : rup q11EdgeS005G019082P01AtanRatio = q11EdgeS005G019082P01AtanUp := by
  have hBridge1 : q11EdgeS005G019082P01AtanRatio = N3.frac (11628391832400381127) (162525601621875000000) := by simp only [q11EdgeS005G019082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (162525601621875000000 : Nat) := by decide +kernel
  have hInt3 : ((78667926189 : Int)-1) * 162525601621875000000 < (11628391832400381127 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (11628391832400381127 : Int) * 1099511627776 ≤ (78667926189 : Int) * 162525601621875000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G019082P01AtanRatio) = N3.frac (78667926189) 1099511627776 := root129_rup_cert (78667926189 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082P01AtanUp = N3.frac (78667926189) (1099511627776) := by simp only [q11EdgeS005G019082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (78667926189 : Int) * 1099511627776 = (78667926189 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G019082P01AtanRatio) = q11EdgeS005G019082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G019082P01AtanH0 : Rat := ((8518481032992764085404307712506633577484125018383922241510536440494648057602462458067366669918520621109010739815220413 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G019082P01AtanH1 : Rat := ((37529222033327424328613212691231088665525843447385155457163948116236278511459925251510299002203 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G019082P01AtanH2 : Rat := ((297843172612519970905204190683305697825999356984100188571137372786171853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G019082P01AtanH3 : Rat := ((562949183569442497497967926433587319407407465359 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G019082P01AtanH4 : Rat := ((827655389516527210991615 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G019082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082P01AtanP1 : Rat := ((386790163170038513209 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G019082P01AtanP2 : Rat := ((149606630325105017509686622108327267477681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G019082P01AtanP3 : Rat := ((57866372954767001701378892128332332423854230351901536831188329 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G019082P01AtanP4 : Rat := ((22382143837232632237123688189394319999069986276046859325268175446345043683833137761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G019082P01AtanP5 : Rat := ((8657193066898481752429144888594999378073563214991362443173590209286974678812611000583788057925715185049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G019082P01AtanP6 : Rat := ((3348517118940189899133275307532745271405907777117221486693196483959792080476598773766323166141085970715536051620726265812241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G019082P01AtanH6_exact : hsum (-q11EdgeS005G019082P01AtanDown ^ 2) 6 0 = q11EdgeS005G019082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G019082P01AtanDown = N3.frac (19666981547) (274877906944) := by simp only [q11EdgeS005G019082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19666981547 : Int) * (19666981547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (386790163170038513209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P01AtanDown ^ 2) = (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) := pow_two q11EdgeS005G019082P01AtanDown
  have hBridge8 : (q11EdgeS005G019082P01AtanDown ^ 2) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P01AtanDown ^ 2)) = N3.frac (-386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G019082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G019082P01AtanH5_exact : hsum (-q11EdgeS005G019082P01AtanDown ^ 2) 5 1 = q11EdgeS005G019082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G019082P01AtanDown = N3.frac (19666981547) (274877906944) := by simp only [q11EdgeS005G019082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19666981547 : Int) * (19666981547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (386790163170038513209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P01AtanDown ^ 2) = (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) := pow_two q11EdgeS005G019082P01AtanDown
  have hBridge8 : (q11EdgeS005G019082P01AtanDown ^ 2) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P01AtanDown ^ 2)) = N3.frac (-386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-386790163170038513209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P01AtanDown ^ 2)) * q11EdgeS005G019082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082P01AtanDown ^ 2)) * q11EdgeS005G019082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082P01AtanDown ^ 2)) * q11EdgeS005G019082P01AtanH6)) = q11EdgeS005G019082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P01AtanDown ^ 2) 5 0 q11EdgeS005G019082P01AtanH6 q11EdgeS005G019082P01AtanH5 q11EdgeS005G019082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_86e929df0c0728de : q11EdgeS005G019082P01AtanH4 = N3.frac (827655389516527210991615) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G019082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P01AtanH4_exact : hsum (-q11EdgeS005G019082P01AtanDown ^ 2) 4 2 = q11EdgeS005G019082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G019082P01AtanDown = N3.frac (19666981547) (274877906944) := by simp only [q11EdgeS005G019082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19666981547 : Int) * (19666981547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (386790163170038513209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P01AtanDown ^ 2) = (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) := pow_two q11EdgeS005G019082P01AtanDown
  have hBridge8 : (q11EdgeS005G019082P01AtanDown ^ 2) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P01AtanDown ^ 2)) = N3.frac (-386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P01AtanH4 = N3.frac (827655389516527210991615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_86e929df0c0728de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-386790163170038513209 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-386790163170038513209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P01AtanDown ^ 2)) * q11EdgeS005G019082P01AtanH5) = N3.frac (-386790163170038513209) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-386790163170038513209 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827655389516527210991615 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082P01AtanDown ^ 2)) * q11EdgeS005G019082P01AtanH5)) = N3.frac (827655389516527210991615) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827655389516527210991615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827655389516527210991615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082P01AtanDown ^ 2)) * q11EdgeS005G019082P01AtanH5)) = q11EdgeS005G019082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P01AtanDown ^ 2) 4 1 q11EdgeS005G019082P01AtanH5 q11EdgeS005G019082P01AtanH4 q11EdgeS005G019082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_75e2d207d29fc2f9 : q11EdgeS005G019082P01AtanH3 = N3.frac (562949183569442497497967926433587319407407465359) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G019082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P01AtanH3_exact : hsum (-q11EdgeS005G019082P01AtanDown ^ 2) 3 3 = q11EdgeS005G019082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G019082P01AtanDown = N3.frac (19666981547) (274877906944) := by simp only [q11EdgeS005G019082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19666981547 : Int) * (19666981547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (386790163170038513209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P01AtanDown ^ 2) = (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) := pow_two q11EdgeS005G019082P01AtanDown
  have hBridge8 : (q11EdgeS005G019082P01AtanDown ^ 2) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P01AtanDown ^ 2)) = N3.frac (-386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P01AtanH3 = N3.frac (562949183569442497497967926433587319407407465359) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_75e2d207d29fc2f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P01AtanH4 = N3.frac (827655389516527210991615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_86e929df0c0728de
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-386790163170038513209 : Int) * (827655389516527210991615 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-320128963159659343016188209773250657165742535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P01AtanDown ^ 2)) * q11EdgeS005G019082P01AtanH4) = N3.frac (-320128963159659343016188209773250657165742535) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-320128963159659343016188209773250657165742535 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562949183569442497497967926433587319407407465359 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082P01AtanDown ^ 2)) * q11EdgeS005G019082P01AtanH4)) = N3.frac (562949183569442497497967926433587319407407465359) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562949183569442497497967926433587319407407465359 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562949183569442497497967926433587319407407465359 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082P01AtanDown ^ 2)) * q11EdgeS005G019082P01AtanH4)) = q11EdgeS005G019082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P01AtanDown ^ 2) 3 2 q11EdgeS005G019082P01AtanH4 q11EdgeS005G019082P01AtanH3 q11EdgeS005G019082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3974d3d3449c496b : q11EdgeS005G019082P01AtanH2 = N3.frac (297843172612519970905204190683305697825999356984100188571137372786171853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G019082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P01AtanH2_exact : hsum (-q11EdgeS005G019082P01AtanDown ^ 2) 2 4 = q11EdgeS005G019082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G019082P01AtanDown = N3.frac (19666981547) (274877906944) := by simp only [q11EdgeS005G019082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19666981547 : Int) * (19666981547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (386790163170038513209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P01AtanDown ^ 2) = (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) := pow_two q11EdgeS005G019082P01AtanDown
  have hBridge8 : (q11EdgeS005G019082P01AtanDown ^ 2) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P01AtanDown ^ 2)) = N3.frac (-386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P01AtanH2 = N3.frac (297843172612519970905204190683305697825999356984100188571137372786171853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3974d3d3449c496b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P01AtanH3 = N3.frac (562949183569442497497967926433587319407407465359) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_75e2d207d29fc2f9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-386790163170038513209 : Int) * (562949183569442497497967926433587319407407465359 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-217743206569264627612734520313593416657860074605935819867891531427031 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P01AtanDown ^ 2)) * q11EdgeS005G019082P01AtanH3) = N3.frac (-217743206569264627612734520313593416657860074605935819867891531427031) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-217743206569264627612734520313593416657860074605935819867891531427031 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297843172612519970905204190683305697825999356984100188571137372786171853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082P01AtanDown ^ 2)) * q11EdgeS005G019082P01AtanH3)) = N3.frac (297843172612519970905204190683305697825999356984100188571137372786171853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297843172612519970905204190683305697825999356984100188571137372786171853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297843172612519970905204190683305697825999356984100188571137372786171853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082P01AtanDown ^ 2)) * q11EdgeS005G019082P01AtanH3)) = q11EdgeS005G019082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P01AtanDown ^ 2) 2 3 q11EdgeS005G019082P01AtanH3 q11EdgeS005G019082P01AtanH2 q11EdgeS005G019082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b6e3fb99868f2c53 : q11EdgeS005G019082P01AtanH1 = N3.frac (37529222033327424328613212691231088665525843447385155457163948116236278511459925251510299002203) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G019082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P01AtanH1_exact : hsum (-q11EdgeS005G019082P01AtanDown ^ 2) 1 5 = q11EdgeS005G019082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G019082P01AtanDown = N3.frac (19666981547) (274877906944) := by simp only [q11EdgeS005G019082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19666981547 : Int) * (19666981547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (386790163170038513209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P01AtanDown ^ 2) = (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) := pow_two q11EdgeS005G019082P01AtanDown
  have hBridge8 : (q11EdgeS005G019082P01AtanDown ^ 2) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P01AtanDown ^ 2)) = N3.frac (-386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P01AtanH1 = N3.frac (37529222033327424328613212691231088665525843447385155457163948116236278511459925251510299002203) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b6e3fb99868f2c53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P01AtanH2 = N3.frac (297843172612519970905204190683305697825999356984100188571137372786171853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3974d3d3449c496b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-386790163170038513209 : Int) * (297843172612519970905204190683305697825999356984100188571137372786171853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-115202809333878545627663630574219750705292467561346454591927387832687908166537078758884506277 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P01AtanDown ^ 2)) * q11EdgeS005G019082P01AtanH2) = N3.frac (-115202809333878545627663630574219750705292467561346454591927387832687908166537078758884506277) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-115202809333878545627663630574219750705292467561346454591927387832687908166537078758884506277 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37529222033327424328613212691231088665525843447385155457163948116236278511459925251510299002203 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082P01AtanDown ^ 2)) * q11EdgeS005G019082P01AtanH2)) = N3.frac (37529222033327424328613212691231088665525843447385155457163948116236278511459925251510299002203) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37529222033327424328613212691231088665525843447385155457163948116236278511459925251510299002203 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37529222033327424328613212691231088665525843447385155457163948116236278511459925251510299002203 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082P01AtanDown ^ 2)) * q11EdgeS005G019082P01AtanH2)) = q11EdgeS005G019082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P01AtanDown ^ 2) 1 4 q11EdgeS005G019082P01AtanH2 q11EdgeS005G019082P01AtanH1 q11EdgeS005G019082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cb6ec19ffa36a678 : q11EdgeS005G019082P01AtanH0 = N3.frac (8518481032992764085404307712506633577484125018383922241510536440494648057602462458067366669918520621109010739815220413) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G019082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P01AtanH0_exact : hsum (-q11EdgeS005G019082P01AtanDown ^ 2) 0 6 = q11EdgeS005G019082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G019082P01AtanDown = N3.frac (19666981547) (274877906944) := by simp only [q11EdgeS005G019082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19666981547 : Int) * (19666981547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (386790163170038513209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P01AtanDown ^ 2) = (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) := pow_two q11EdgeS005G019082P01AtanDown
  have hBridge8 : (q11EdgeS005G019082P01AtanDown ^ 2) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P01AtanDown ^ 2)) = N3.frac (-386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P01AtanH0 = N3.frac (8518481032992764085404307712506633577484125018383922241510536440494648057602462458067366669918520621109010739815220413) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cb6ec19ffa36a678
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P01AtanH1 = N3.frac (37529222033327424328613212691231088665525843447385155457163948116236278511459925251510299002203) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b6e3fb99868f2c53
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-386790163170038513209 : Int) * (37529222033327424328613212691231088665525843447385155457163948116236278511459925251510299002203 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-14515933913915319004871909180717787178456017376251052517015849862316063537402214967035365904993922353174634335599427 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P01AtanDown ^ 2)) * q11EdgeS005G019082P01AtanH1) = N3.frac (-14515933913915319004871909180717787178456017376251052517015849862316063537402214967035365904993922353174634335599427) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-14515933913915319004871909180717787178456017376251052517015849862316063537402214967035365904993922353174634335599427 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8518481032992764085404307712506633577484125018383922241510536440494648057602462458067366669918520621109010739815220413 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082P01AtanDown ^ 2)) * q11EdgeS005G019082P01AtanH1)) = N3.frac (8518481032992764085404307712506633577484125018383922241510536440494648057602462458067366669918520621109010739815220413) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8518481032992764085404307712506633577484125018383922241510536440494648057602462458067366669918520621109010739815220413 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8518481032992764085404307712506633577484125018383922241510536440494648057602462458067366669918520621109010739815220413 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082P01AtanDown ^ 2)) * q11EdgeS005G019082P01AtanH1)) = q11EdgeS005G019082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P01AtanDown ^ 2) 0 5 q11EdgeS005G019082P01AtanH1 q11EdgeS005G019082P01AtanH0 q11EdgeS005G019082P01AtanH1_exact hBridge33
theorem q11EdgeS005G019082P01AtanP0_exact : (q11EdgeS005G019082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G019082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G019082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e303debdb723c580 : q11EdgeS005G019082P01AtanP1 = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G019082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P01AtanP1_exact : (q11EdgeS005G019082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G019082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G019082P01AtanP1 = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e303debdb723c580
  have hBridge2 : q11EdgeS005G019082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P01AtanDown = N3.frac (19666981547) (274877906944) := by simp only [q11EdgeS005G019082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19666981547 : Int) * (19666981547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (386790163170038513209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P01AtanDown ^ 2) = (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) := pow_two q11EdgeS005G019082P01AtanDown
  have hBridge10 : (q11EdgeS005G019082P01AtanDown ^ 2) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (386790163170038513209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (386790163170038513209 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P01AtanP0 * (q11EdgeS005G019082P01AtanDown ^ 2)) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (386790163170038513209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (386790163170038513209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P01AtanP0 * (q11EdgeS005G019082P01AtanDown ^ 2)) = q11EdgeS005G019082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P01AtanDown ^ 2) 0 q11EdgeS005G019082P01AtanP0 q11EdgeS005G019082P01AtanP1 q11EdgeS005G019082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_497f168d830f3b29 : q11EdgeS005G019082P01AtanP2 = N3.frac (149606630325105017509686622108327267477681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G019082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P01AtanP2_exact : (q11EdgeS005G019082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G019082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G019082P01AtanP2 = N3.frac (149606630325105017509686622108327267477681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_497f168d830f3b29
  have hBridge2 : q11EdgeS005G019082P01AtanP1 = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e303debdb723c580
  have hBridge3 : q11EdgeS005G019082P01AtanDown = N3.frac (19666981547) (274877906944) := by simp only [q11EdgeS005G019082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19666981547 : Int) * (19666981547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (386790163170038513209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P01AtanDown ^ 2) = (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) := pow_two q11EdgeS005G019082P01AtanDown
  have hBridge10 : (q11EdgeS005G019082P01AtanDown ^ 2) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (386790163170038513209 : Int) * (386790163170038513209 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (149606630325105017509686622108327267477681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P01AtanP1 * (q11EdgeS005G019082P01AtanDown ^ 2)) = N3.frac (149606630325105017509686622108327267477681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149606630325105017509686622108327267477681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (149606630325105017509686622108327267477681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P01AtanP1 * (q11EdgeS005G019082P01AtanDown ^ 2)) = q11EdgeS005G019082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P01AtanDown ^ 2) 1 q11EdgeS005G019082P01AtanP1 q11EdgeS005G019082P01AtanP2 q11EdgeS005G019082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_169b4422cc55aebc : q11EdgeS005G019082P01AtanP3 = N3.frac (57866372954767001701378892128332332423854230351901536831188329) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G019082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P01AtanP3_exact : (q11EdgeS005G019082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G019082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G019082P01AtanP3 = N3.frac (57866372954767001701378892128332332423854230351901536831188329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_169b4422cc55aebc
  have hBridge2 : q11EdgeS005G019082P01AtanP2 = N3.frac (149606630325105017509686622108327267477681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_497f168d830f3b29
  have hBridge3 : q11EdgeS005G019082P01AtanDown = N3.frac (19666981547) (274877906944) := by simp only [q11EdgeS005G019082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19666981547 : Int) * (19666981547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (386790163170038513209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P01AtanDown ^ 2) = (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) := pow_two q11EdgeS005G019082P01AtanDown
  have hBridge10 : (q11EdgeS005G019082P01AtanDown ^ 2) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149606630325105017509686622108327267477681 : Int) * (386790163170038513209 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (57866372954767001701378892128332332423854230351901536831188329 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P01AtanP2 * (q11EdgeS005G019082P01AtanDown ^ 2)) = N3.frac (57866372954767001701378892128332332423854230351901536831188329) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57866372954767001701378892128332332423854230351901536831188329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (57866372954767001701378892128332332423854230351901536831188329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P01AtanP2 * (q11EdgeS005G019082P01AtanDown ^ 2)) = q11EdgeS005G019082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P01AtanDown ^ 2) 2 q11EdgeS005G019082P01AtanP2 q11EdgeS005G019082P01AtanP3 q11EdgeS005G019082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7d7f69bf91b44fd0 : q11EdgeS005G019082P01AtanP4 = N3.frac (22382143837232632237123688189394319999069986276046859325268175446345043683833137761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G019082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P01AtanP4_exact : (q11EdgeS005G019082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G019082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G019082P01AtanP4 = N3.frac (22382143837232632237123688189394319999069986276046859325268175446345043683833137761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7d7f69bf91b44fd0
  have hBridge2 : q11EdgeS005G019082P01AtanP3 = N3.frac (57866372954767001701378892128332332423854230351901536831188329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_169b4422cc55aebc
  have hBridge3 : q11EdgeS005G019082P01AtanDown = N3.frac (19666981547) (274877906944) := by simp only [q11EdgeS005G019082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19666981547 : Int) * (19666981547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (386790163170038513209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P01AtanDown ^ 2) = (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) := pow_two q11EdgeS005G019082P01AtanDown
  have hBridge10 : (q11EdgeS005G019082P01AtanDown ^ 2) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57866372954767001701378892128332332423854230351901536831188329 : Int) * (386790163170038513209 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (22382143837232632237123688189394319999069986276046859325268175446345043683833137761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P01AtanP3 * (q11EdgeS005G019082P01AtanDown ^ 2)) = N3.frac (22382143837232632237123688189394319999069986276046859325268175446345043683833137761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22382143837232632237123688189394319999069986276046859325268175446345043683833137761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (22382143837232632237123688189394319999069986276046859325268175446345043683833137761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P01AtanP3 * (q11EdgeS005G019082P01AtanDown ^ 2)) = q11EdgeS005G019082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P01AtanDown ^ 2) 3 q11EdgeS005G019082P01AtanP3 q11EdgeS005G019082P01AtanP4 q11EdgeS005G019082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_853be504fa865e1b : q11EdgeS005G019082P01AtanP5 = N3.frac (8657193066898481752429144888594999378073563214991362443173590209286974678812611000583788057925715185049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G019082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P01AtanP5_exact : (q11EdgeS005G019082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G019082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G019082P01AtanP5 = N3.frac (8657193066898481752429144888594999378073563214991362443173590209286974678812611000583788057925715185049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_853be504fa865e1b
  have hBridge2 : q11EdgeS005G019082P01AtanP4 = N3.frac (22382143837232632237123688189394319999069986276046859325268175446345043683833137761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7d7f69bf91b44fd0
  have hBridge3 : q11EdgeS005G019082P01AtanDown = N3.frac (19666981547) (274877906944) := by simp only [q11EdgeS005G019082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19666981547 : Int) * (19666981547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (386790163170038513209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P01AtanDown ^ 2) = (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) := pow_two q11EdgeS005G019082P01AtanDown
  have hBridge10 : (q11EdgeS005G019082P01AtanDown ^ 2) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22382143837232632237123688189394319999069986276046859325268175446345043683833137761 : Int) * (386790163170038513209 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (8657193066898481752429144888594999378073563214991362443173590209286974678812611000583788057925715185049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P01AtanP4 * (q11EdgeS005G019082P01AtanDown ^ 2)) = N3.frac (8657193066898481752429144888594999378073563214991362443173590209286974678812611000583788057925715185049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8657193066898481752429144888594999378073563214991362443173590209286974678812611000583788057925715185049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (8657193066898481752429144888594999378073563214991362443173590209286974678812611000583788057925715185049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P01AtanP4 * (q11EdgeS005G019082P01AtanDown ^ 2)) = q11EdgeS005G019082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P01AtanDown ^ 2) 4 q11EdgeS005G019082P01AtanP4 q11EdgeS005G019082P01AtanP5 q11EdgeS005G019082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_426def2a84951a98 : q11EdgeS005G019082P01AtanP6 = N3.frac (3348517118940189899133275307532745271405907777117221486693196483959792080476598773766323166141085970715536051620726265812241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G019082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P01AtanP6_exact : (q11EdgeS005G019082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G019082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G019082P01AtanP6 = N3.frac (3348517118940189899133275307532745271405907777117221486693196483959792080476598773766323166141085970715536051620726265812241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_426def2a84951a98
  have hBridge2 : q11EdgeS005G019082P01AtanP5 = N3.frac (8657193066898481752429144888594999378073563214991362443173590209286974678812611000583788057925715185049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_853be504fa865e1b
  have hBridge3 : q11EdgeS005G019082P01AtanDown = N3.frac (19666981547) (274877906944) := by simp only [q11EdgeS005G019082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19666981547 : Int) * (19666981547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (386790163170038513209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P01AtanDown ^ 2) = (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanDown) := pow_two q11EdgeS005G019082P01AtanDown
  have hBridge10 : (q11EdgeS005G019082P01AtanDown ^ 2) = N3.frac (386790163170038513209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8657193066898481752429144888594999378073563214991362443173590209286974678812611000583788057925715185049 : Int) * (386790163170038513209 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (3348517118940189899133275307532745271405907777117221486693196483959792080476598773766323166141085970715536051620726265812241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P01AtanP5 * (q11EdgeS005G019082P01AtanDown ^ 2)) = N3.frac (3348517118940189899133275307532745271405907777117221486693196483959792080476598773766323166141085970715536051620726265812241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3348517118940189899133275307532745271405907777117221486693196483959792080476598773766323166141085970715536051620726265812241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (3348517118940189899133275307532745271405907777117221486693196483959792080476598773766323166141085970715536051620726265812241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P01AtanP5 * (q11EdgeS005G019082P01AtanDown ^ 2)) = q11EdgeS005G019082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P01AtanDown ^ 2) 5 q11EdgeS005G019082P01AtanP5 q11EdgeS005G019082P01AtanP6 q11EdgeS005G019082P01AtanP5_exact hBridge19
def q11EdgeS005G019082P01AtanSeries : QI := ⟨((164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093 : Rat) / (45045 * 2 ^ 494)), ((164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G019082P01AtanShifted : QI := ⟨((164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093 : Rat) / (45045 * 2 ^ 494)), ((164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G019082P01AtanPositive : QI := ⟨((164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093 : Rat) / (45045 * 2 ^ 494)), ((164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G019082P01AtanValue : QI := ⟨((19633525001 : Rat) / 274877906944), ((39267050003 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4159de3a823973d6 : q11EdgeS005G019082P01AtanSeries.lo = N3.frac (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G019082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_748383c95d86c6d3 : q11EdgeS005G019082P01AtanSeries.hi = N3.frac (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G019082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P01AtanSeries_exact : atser q11EdgeS005G019082P01AtanRatio = q11EdgeS005G019082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G019082P01AtanRatio q11EdgeS005G019082P01AtanDown q11EdgeS005G019082P01AtanUp q11EdgeS005G019082P01AtanH0 q11EdgeS005G019082P01AtanP6 q11EdgeS005G019082P01AtanSeries
    q11EdgeS005G019082P01AtanDown_exact q11EdgeS005G019082P01AtanUp_exact q11EdgeS005G019082P01AtanH0_exact q11EdgeS005G019082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P01AtanDown = N3.frac (19666981547) (274877906944) := by simp only [q11EdgeS005G019082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082P01AtanUp = N3.frac (78667926189) (1099511627776) := by simp only [q11EdgeS005G019082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082P01AtanH0 = N3.frac (8518481032992764085404307712506633577484125018383922241510536440494648057602462458067366669918520621109010739815220413) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cb6ec19ffa36a678
  have hBridge7 : q11EdgeS005G019082P01AtanP6 = N3.frac (3348517118940189899133275307532745271405907777117221486693196483959792080476598773766323166141085970715536051620726265812241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_426def2a84951a98
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (19666981547 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G019082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (19666981547 : Int) * (8518481032992764085404307712506633577484125018383922241510536440494648057602462458067366669918520621109010739815220413 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (167532809284338189452170851816177743683470881421997634485270597581279306901127022224571161580170385048889892895370758052208718911 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanH0) = N3.frac (167532809284338189452170851816177743683470881421997634485270597581279306901127022224571161580170385048889892895370758052208718911) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19666981547 : Int) * (3348517118940189899133275307532745271405907777117221486693196483959792080476598773766323166141085970715536051620726265812241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (65855224388010318942929916766917251350991494999348183834707001300482512336690007048985105398535352984603029913438062912467560713716827 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanP6) = N3.frac (65855224388010318942929916766917251350991494999348183834707001300482512336690007048985105398535352984603029913438062912467560713716827) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (65855224388010318942929916766917251350991494999348183834707001300482512336690007048985105398535352984603029913438062912467560713716827 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (65855224388010318942929916766917251350991494999348183834707001300482512336690007048985105398535352984603029913438062912467560713716827 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanP6) / (13 : Rat)) = N3.frac (65855224388010318942929916766917251350991494999348183834707001300482512336690007048985105398535352984603029913438062912467560713716827) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((167532809284338189452170851816177743683470881421997634485270597581279306901127022224571161580170385048889892895370758052208718911 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (65855224388010318942929916766917251350991494999348183834707001300482512336690007048985105398535352984603029913438062912467560713716827 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanH0) - ((q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanP6) / (13 : Rat))) = N3.frac (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((167532809284338189452170851816177743683470881421997634485270597581279306901127022224571161580170385048889892895370758052208718911 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (65855224388010318942929916766917251350991494999348183834707001300482512336690007048985105398535352984603029913438062912467560713716827 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (164559475255833273452107255087759216042752006473155940475751379539796397276469912854135726498466287887587824385395152710974923647145120778401279241057203 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanH0) + ((q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanP6) / (13 : Rat))) = N3.frac (164559475255833273452107255087759216042752006473155940475751379539796397276469912854135726498466287887587824385395152710974923647145120778401279241057203) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((78667926189 : Int) * 274877906944 - (19666981547 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G019082P01AtanUp - q11EdgeS005G019082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((164559475255833273452107255087759216042752006473155940475751379539796397276469912854135726498466287887587824385395152710974923647145120778401279241057203 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanH0) + ((q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G019082P01AtanUp - q11EdgeS005G019082P01AtanDown)) = N3.frac (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G019082P01AtanSeries.lo = N3.frac (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4159de3a823973d6
  have hBridge52 : q11EdgeS005G019082P01AtanSeries.hi = N3.frac (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_748383c95d86c6d3
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanH0) - ((q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanP6) / (13 : Rat))) = q11EdgeS005G019082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanH0) + ((q11EdgeS005G019082P01AtanDown * q11EdgeS005G019082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G019082P01AtanUp - q11EdgeS005G019082P01AtanDown)) = q11EdgeS005G019082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e164dee385196120 : q11EdgeS005G019082P01AtanShifted.lo = N3.frac (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G019082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5bf258191724ece : q11EdgeS005G019082P01AtanShifted.hi = N3.frac (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G019082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P01AtanShifted_exact : atanS q11EdgeS005G019082P01AtanReduced = q11EdgeS005G019082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G019082P01AtanReduced q11EdgeS005G019082P01AtanRatio q11EdgeS005G019082P01AtanIndex q11EdgeS005G019082P01AtanSeries q11EdgeS005G019082P01AtanShifted
    q11EdgeS005G019082P01AtanIndex_exact q11EdgeS005G019082P01AtanRatio_exact q11EdgeS005G019082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P01AtanSeries.lo = N3.frac (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4159de3a823973d6
  have hBridge5 : q11EdgeS005G019082P01AtanSeries.hi = N3.frac (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_748383c95d86c6d3
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G019082P01AtanSeries.lo) = N3.frac (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G019082P01AtanSeries.hi) = N3.frac (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G019082P01AtanShifted.lo = N3.frac (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e164dee385196120
  have hBridge17 : q11EdgeS005G019082P01AtanShifted.hi = N3.frac (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5bf258191724ece
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G019082P01AtanSeries.lo) = q11EdgeS005G019082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G019082P01AtanSeries.hi) = q11EdgeS005G019082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G019082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b0e192ab5216d149 : q11EdgeS005G019082P01AtanPositive.lo = N3.frac (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G019082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4262b4e57dedbdc8 : q11EdgeS005G019082P01AtanPositive.hi = N3.frac (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G019082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P01AtanPositive_exact : atanP q11EdgeS005G019082P01AtanMagnitude = q11EdgeS005G019082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G019082P01AtanMagnitude q11EdgeS005G019082P01AtanReduced q11EdgeS005G019082P01AtanShifted q11EdgeS005G019082P01AtanPositive
    q11EdgeS005G019082P01AtanReduced_exact q11EdgeS005G019082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P01AtanMagnitude = N3.frac (11628391832400381127) (162525601621875000000) := by simp only [q11EdgeS005G019082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (162525601621875000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (11628391832400381127 : Int) * 1 ≤ (1 : Int) * 162525601621875000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P01AtanShifted.lo = N3.frac (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e164dee385196120
  have hBridge10 : q11EdgeS005G019082P01AtanShifted.hi = N3.frac (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5bf258191724ece
  have hBridge11 : q11EdgeS005G019082P01AtanPositive.lo = N3.frac (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0e192ab5216d149
  have hBridge12 : q11EdgeS005G019082P01AtanPositive.hi = N3.frac (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4262b4e57dedbdc8
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G019082P01AtanShifted.lo = q11EdgeS005G019082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G019082P01AtanShifted.hi = q11EdgeS005G019082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G019082P01AtanValue_exact : atanI q11EdgeS005G019082P01AtanArgument = q11EdgeS005G019082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G019082P01AtanArgument q11EdgeS005G019082P01AtanMagnitude q11EdgeS005G019082P01AtanPositive q11EdgeS005G019082P01AtanValue
    q11EdgeS005G019082P01AtanMagnitude_exact q11EdgeS005G019082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P01AtanArgument = N3.frac (11628391832400381127) (162525601621875000000) := by simp only [q11EdgeS005G019082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (162525601621875000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 162525601621875000000 ≤ (11628391832400381127 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G019082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P01AtanPositive.lo = N3.frac (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0e192ab5216d149
  have hBridge10 : q11EdgeS005G019082P01AtanPositive.hi = N3.frac (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4262b4e57dedbdc8
  have hInt11 : 0 < ((45045 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (78534100004 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) ≤ (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1207974693636174335465930631420148753479115856250594312412952996856930840116040972896671742230105500313520357773594141994012121488207145612353053600514048 rfl
  have hInt13 : (164559475255832817075402246176248941538428811736604078104691034056882422756950900510325233236717438420807412535398969411977623521369137378205533183446093 : Int) * 1099511627776 < ((78534100004 : Int)+1) * ((45045 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1095929680311977391639446398167338806077112908812059647622591685578855829556592860302029840720212511543693559203373723609272117904127347045259188981727231 rfl
  have hBridge14 : (rdn q11EdgeS005G019082P01AtanPositive.lo) = N3.frac (78534100004) 1099511627776 := root129_rdn_cert (78534100004 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((45045 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt16 : ((78534100006 : Int)-1) * ((45045 * 2 ^ 494 : Nat) : Int) < (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208476485129977731133178494217136147457889537299477689456625916591067586838953377591628855945025771454503396241381311915173164964587130447079283682705407 rfl
  have hInt17 : (164559475257928662273604574280386050662036176985153366081649635029420699741883794245052079103664897543869519093278963769263196286186149010744379860546483 : Int) * 1099511627776 ≤ (78534100006 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1095427888818173995972198535370351412098339227763176270578918765844719082833680455607072727005292240402710520735586553688111074427747362210532958899535872 rfl
  have hBridge18 : (rup q11EdgeS005G019082P01AtanPositive.hi) = N3.frac (78534100006) 1099511627776 := root129_rup_cert (78534100006 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G019082P01AtanValue.lo = N3.frac (19633525001) (274877906944) := by simp only [q11EdgeS005G019082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G019082P01AtanValue.hi = N3.frac (39267050003) (549755813888) := by simp only [q11EdgeS005G019082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (78534100004 : Int) * 274877906944 = (19633525001 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G019082P01AtanPositive.lo) = q11EdgeS005G019082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (78534100006 : Int) * 549755813888 = (39267050003 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G019082P01AtanPositive.hi) = q11EdgeS005G019082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G019082P01 : EV := ⟨⟨((-1230363597 : Rat) / 549755813888), ((-2460727191 : Rat) / 1099511627776)⟩, ⟨((-67365519923 : Rat) / 2199023255552), ((-67365519921 : Rat) / 2199023255552)⟩, ⟨((19633525001 : Rat) / 274877906944), ((39267050003 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G019082P01AtU_exact : edge q11EdgeS005G019082P01U q11EdgeS005G019082Y = q11EdgeS005G019082P01 := by
  refine q11Edge082_exact q11EdgeS005G019082P01U q11EdgeS005G019082Y q11EdgeS005G019082P01LogArgument q11EdgeS005G019082P01AtanArgument q11EdgeS005G019082P01LogValue q11EdgeS005G019082P01AtanValue q11EdgeS005G019082P01
    q11EdgeS005G019082P01LogArgument_exact q11EdgeS005G019082P01AtanArgument_exact q11EdgeS005G019082P01LogValue_exact q11EdgeS005G019082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P01U = N3.frac (11628391832400381127) (168009892741050302500) := by simp only [q11EdgeS005G019082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (168009892741050302500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 168009892741050302500 ≤ (11628391832400381127 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G019082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (67203957096420121 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 67203957096420121 ≤ (65010240648750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G019082P01LogValue.lo = N3.frac (-67365519923) (1099511627776) := by simp only [q11EdgeS005G019082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G019082P01LogValue.hi = N3.frac (-67365519921) (1099511627776) := by simp only [q11EdgeS005G019082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-67365519923 : Int) * (2199023255552 : Int) = (-67365519923 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P01LogValue.lo) = N3.frac (-67365519923) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-67365519921 : Int) * (2199023255552 : Int) = (-67365519921 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P01LogValue.hi) = N3.frac (-67365519921) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G019082P01AtanValue.lo = N3.frac (19633525001) (274877906944) := by simp only [q11EdgeS005G019082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G019082P01AtanValue.hi = N3.frac (39267050003) (549755813888) := by simp only [q11EdgeS005G019082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-67365519923 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2266388775475 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P01LogValue.lo) - (1 : Rat)) = N3.frac (-2266388775475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168009892741050302500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (11628391832400381127 : Int) * (-2266388775475 : Int) * (14778306452014670764613776179200 : Int) = (-1054178269031095648493793218413 : Int) * 168009892741050302500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P01LogValue.lo) - (1 : Rat))) = N3.frac (-1054178269031095648493793218413) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1154555191563646153485451264 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (65010240648750000 : Int) * (19633525001 : Int) * (1154555191563646153485451264 : Int) = (79773761568641224024921875 : Int) * 67203957096420121 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G019082Y * q11EdgeS005G019082P01AtanValue.lo) = N3.frac (79773761568641224024921875) (1154555191563646153485451264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1154555191563646153485451264 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1054178269031095648493793218413 : Int) * 1154555191563646153485451264 + (79773761568641224024921875 : Int) * 14778306452014670764613776179200) * (14778306452014670764613776179200 : Int) = (-33074120952487980974793218413 : Int) * 14778306452014670764613776179200 * 1154555191563646153485451264 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P01AtanValue.lo)) = N3.frac (-33074120952487980974793218413) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-67365519921 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2266388775473 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P01LogValue.hi) - (1 : Rat)) = N3.frac (-2266388775473) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168009892741050302500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (11628391832400381127 : Int) * (-2266388775473 : Int) * (369457661300366769115344404480000 : Int) = (-26354456725754134428680029698071 : Int) * 168009892741050302500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P01LogValue.hi) - (1 : Rat))) = N3.frac (-26354456725754134428680029698071) (369457661300366769115344404480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (65010240648750000 : Int) * (39267050003 : Int) * (2309110383127292306970902528 : Int) = (159547523141345588090390625 : Int) * 67203957096420121 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G019082Y * q11EdgeS005G019082P01AtanValue.hi) = N3.frac (159547523141345588090390625) (2309110383127292306970902528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-26354456725754134428680029698071 : Int) * 2309110383127292306970902528 + (159547523141345588090390625 : Int) * 369457661300366769115344404480000) * (369457661300366769115344404480000 : Int) = (-826853023138840334217529698071 : Int) * 369457661300366769115344404480000 * 2309110383127292306970902528 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P01AtanValue.hi)) = N3.frac (-826853023138840334217529698071) (369457661300366769115344404480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14778306452014670764613776179200 : Nat) := by decide +kernel
  have hInt79 : (-2460727194 : Int) * 14778306452014670764613776179200 ≤ (-33074120952487980974793218413 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-33074120952487980974793218413 : Int) * 1099511627776 < ((-2460727194 : Int)+1) * 14778306452014670764613776179200 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P01AtanValue.lo))) = N3.frac (-2460727194) 1099511627776 := root129_rdn_cert (-2460727194 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (369457661300366769115344404480000 : Nat) := by decide +kernel
  have hInt83 : ((-2460727191 : Int)-1) * 369457661300366769115344404480000 < (-826853023138840334217529698071 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-826853023138840334217529698071 : Int) * 1099511627776 ≤ (-2460727191 : Int) * 369457661300366769115344404480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P01AtanValue.hi))) = N3.frac (-2460727191) 1099511627776 := root129_rup_cert (-2460727191 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G019082P01.g.lo = N3.frac (-1230363597) (549755813888) := by simp only [q11EdgeS005G019082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-2460727194 : Int) * 549755813888 = (-1230363597 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P01AtanValue.lo))) = q11EdgeS005G019082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G019082P01.g.hi = N3.frac (-2460727191) (1099511627776) := by simp only [q11EdgeS005G019082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-2460727191 : Int) * 1099511627776 = (-2460727191 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P01AtanValue.hi))) = q11EdgeS005G019082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G019082P01.l.lo = N3.frac (-67365519923) (2199023255552) := by simp only [q11EdgeS005G019082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-67365519923 : Int) * 2199023255552 = (-67365519923 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P01LogValue.lo) = q11EdgeS005G019082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G019082P01.l.hi = N3.frac (-67365519921) (2199023255552) := by simp only [q11EdgeS005G019082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-67365519921 : Int) * 2199023255552 = (-67365519921 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P01LogValue.hi) = q11EdgeS005G019082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G019082P01.a.lo = N3.frac (19633525001) (274877906944) := by simp only [q11EdgeS005G019082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (19633525001 : Int) * 274877906944 = (19633525001 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G019082P01AtanValue.lo = q11EdgeS005G019082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G019082P01.a.hi = N3.frac (39267050003) (549755813888) := by simp only [q11EdgeS005G019082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (39267050003 : Int) * 549755813888 = (39267050003 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G019082P01AtanValue.hi = q11EdgeS005G019082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G019082P01_exact : edge (q11EdgeS005G019082X - pinnedEdge 1) q11EdgeS005G019082Y = q11EdgeS005G019082P01 := by
  rw [q11EdgeS005G019082P01U_exact]
  exact q11EdgeS005G019082P01AtU_exact

end Li2Lean.P0.Q11Data
end
