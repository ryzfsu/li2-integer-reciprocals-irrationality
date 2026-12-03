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

def q11EdgeS005G019082F01U : Rat := ((653293881443739396629 : Rat) / 336019785482100605000)
def q11EdgeS005G019082F01LogArgument : Rat := ((532451180262036296871534168918668976563641 : Rat) / 112909296235436908513360843341366025000000)
def q11EdgeS005G019082F01AtanArgument : Rat := ((653293881443739396629 : Rat) / 325051203243750000000)
theorem q11EdgeS005G019082F01U_exact : q11EdgeS005G019082X + frequencyEdge 1 = q11EdgeS005G019082F01U := by
  have hBridge1 : q11EdgeS005G019082X = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((149264203220588489129 : Int) * 2 + (3 : Int) * 336019785482100605000) * (336019785482100605000 : Int) = (653293881443739396629 : Int) * 336019785482100605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082X + frequencyEdge 1) = N3.frac (653293881443739396629) (336019785482100605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G019082F01U = N3.frac (653293881443739396629) (336019785482100605000) := by simp only [q11EdgeS005G019082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (653293881443739396629 : Int) * 336019785482100605000 = (653293881443739396629 : Int) * 336019785482100605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G019082X + frequencyEdge 1) = q11EdgeS005G019082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G019082F01LogArgument_exact : q11EdgeS005G019082F01U ^ 2 + q11EdgeS005G019082Y ^ 2 = q11EdgeS005G019082F01LogArgument := by
  have hBridge1 : q11EdgeS005G019082F01U = N3.frac (653293881443739396629) (336019785482100605000) := by simp only [q11EdgeS005G019082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (653293881443739396629 : Int) * (653293881443739396629 : Int) * (112909296235436908513360843341366025000000 : Int) = (426792895531826626349620106418668976563641 : Int) * 336019785482100605000 * 336019785482100605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F01U * q11EdgeS005G019082F01U) = N3.frac (426792895531826626349620106418668976563641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F01U ^ 2) = (q11EdgeS005G019082F01U * q11EdgeS005G019082F01U) := pow_two q11EdgeS005G019082F01U
  have hBridge8 : (q11EdgeS005G019082F01U ^ 2) = N3.frac (426792895531826626349620106418668976563641) (112909296235436908513360843341366025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((426792895531826626349620106418668976563641 : Int) * 4516371849417476340534433733654641 + (4226331389208386820876562500000000 : Int) * 112909296235436908513360843341366025000000) * (112909296235436908513360843341366025000000 : Int) = (532451180262036296871534168918668976563641 : Int) * 112909296235436908513360843341366025000000 * 4516371849417476340534433733654641 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G019082F01U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = N3.frac (532451180262036296871534168918668976563641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082F01LogArgument = N3.frac (532451180262036296871534168918668976563641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (532451180262036296871534168918668976563641 : Int) * 112909296235436908513360843341366025000000 = (532451180262036296871534168918668976563641 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G019082F01U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = q11EdgeS005G019082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G019082F01AtanArgument_exact : q11EdgeS005G019082F01U / q11EdgeS005G019082Y = q11EdgeS005G019082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G019082F01U = N3.frac (653293881443739396629) (336019785482100605000) := by simp only [q11EdgeS005G019082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65010240648750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (653293881443739396629 : Int) * 67203957096420121 * (325051203243750000000 : Int) = (653293881443739396629 : Int) * 336019785482100605000 * (65010240648750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F01U / q11EdgeS005G019082Y) = N3.frac (653293881443739396629) (325051203243750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G019082F01AtanArgument = N3.frac (653293881443739396629) (325051203243750000000) := by simp only [q11EdgeS005G019082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (653293881443739396629 : Int) * 325051203243750000000 = (653293881443739396629 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082F01U / q11EdgeS005G019082Y) = q11EdgeS005G019082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G019082F01LogK : Int := 2
def q11EdgeS005G019082F01LogDown : Rat := ((648126730305 : Rat) / 549755813888)
def q11EdgeS005G019082F01LogUp : Rat := ((1296253460611 : Rat) / 1099511627776)
def q11EdgeS005G019082F01LogY : Rat := ((98370916417 : Rat) / 1197882544193)
theorem q11EdgeS005G019082F01LogK_exact : logRed q11EdgeS005G019082F01LogArgument = q11EdgeS005G019082F01LogK := by
  have hBridge1 : q11EdgeS005G019082F01LogArgument = N3.frac (532451180262036296871534168918668976563641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (112909296235436908513360843341366025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-29850015904730549753397057694103239298039 : Int) * 532451180262036296871534168918668976563641 + (140764992159485803954885589543918283160770 : Int) * 112909296235436908513360843341366025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G019082F01LogArgument.num = (532451180262036296871534168918668976563641 : Int) ∧ q11EdgeS005G019082F01LogArgument.den = (112909296235436908513360843341366025000000 : Nat) := N3.canonical hInt2 (-29850015904730549753397057694103239298039) (140764992159485803954885589543918283160770) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 532451180262036296871534168918668976563641 := by decide +kernel
  have hInt6 : (532451180262036296871534168918668976563641 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 532451180262036296871534168918668976563641 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 112909296235436908513360843341366025000000 := by decide +kernel
  have hInt9 : (112909296235436908513360843341366025000000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 112909296235436908513360843341366025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (451637184941747634053443373365464100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (532451180262036296871534168918668976563641 : Int) * 1 * (451637184941747634053443373365464100000000 : Int) = (532451180262036296871534168918668976563641 : Int) * 112909296235436908513360843341366025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082F01LogArgument / pow2z (2 : Int)) = N3.frac (532451180262036296871534168918668976563641) (451637184941747634053443373365464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (451637184941747634053443373365464100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (532451180262036296871534168918668976563641 : Int) * 3 ≤ (4 : Int) * 451637184941747634053443373365464100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G019082F01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (451637184941747634053443373365464100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 451637184941747634053443373365464100000000 ≤ (532451180262036296871534168918668976563641 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G019082F01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G019082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G019082F01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 532451180262036296871534168918668976563641 : Int) - (Nat.log2 112909296235436908513360843341366025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G019082F01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G019082F01LogDown_exact : rdn (q11EdgeS005G019082F01LogArgument / pow2z q11EdgeS005G019082F01LogK) = q11EdgeS005G019082F01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G019082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G019082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F01LogArgument = N3.frac (532451180262036296871534168918668976563641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (451637184941747634053443373365464100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (532451180262036296871534168918668976563641 : Int) * 1 * (451637184941747634053443373365464100000000 : Int) = (532451180262036296871534168918668976563641 : Int) * 112909296235436908513360843341366025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F01LogArgument / pow2z q11EdgeS005G019082F01LogK) = N3.frac (532451180262036296871534168918668976563641) (451637184941747634053443373365464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (451637184941747634053443373365464100000000 : Nat) := by decide +kernel
  have hInt17 : (1296253460610 : Int) * 451637184941747634053443373365464100000000 ≤ (532451180262036296871534168918668976563641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (532451180262036296871534168918668976563641 : Int) * 1099511627776 < ((1296253460610 : Int)+1) * 451637184941747634053443373365464100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G019082F01LogArgument / pow2z q11EdgeS005G019082F01LogK)) = N3.frac (1296253460610) 1099511627776 := root129_rdn_cert (1296253460610 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082F01LogDown = N3.frac (648126730305) (549755813888) := by simp only [q11EdgeS005G019082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1296253460610 : Int) * 549755813888 = (648126730305 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G019082F01LogArgument / pow2z q11EdgeS005G019082F01LogK)) = q11EdgeS005G019082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082F01LogUp_exact : rup (q11EdgeS005G019082F01LogArgument / pow2z q11EdgeS005G019082F01LogK) = q11EdgeS005G019082F01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G019082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G019082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F01LogArgument = N3.frac (532451180262036296871534168918668976563641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (451637184941747634053443373365464100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (532451180262036296871534168918668976563641 : Int) * 1 * (451637184941747634053443373365464100000000 : Int) = (532451180262036296871534168918668976563641 : Int) * 112909296235436908513360843341366025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F01LogArgument / pow2z q11EdgeS005G019082F01LogK) = N3.frac (532451180262036296871534168918668976563641) (451637184941747634053443373365464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (451637184941747634053443373365464100000000 : Nat) := by decide +kernel
  have hInt17 : ((1296253460611 : Int)-1) * 451637184941747634053443373365464100000000 < (532451180262036296871534168918668976563641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (532451180262036296871534168918668976563641 : Int) * 1099511627776 ≤ (1296253460611 : Int) * 451637184941747634053443373365464100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G019082F01LogArgument / pow2z q11EdgeS005G019082F01LogK)) = N3.frac (1296253460611) 1099511627776 := root129_rup_cert (1296253460611 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082F01LogUp = N3.frac (1296253460611) (1099511627776) := by simp only [q11EdgeS005G019082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1296253460611 : Int) * 1099511627776 = (1296253460611 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G019082F01LogArgument / pow2z q11EdgeS005G019082F01LogK)) = q11EdgeS005G019082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082F01LogY_exact : logCoordinate q11EdgeS005G019082F01LogDown = q11EdgeS005G019082F01LogY := by
  have hBridge1 : q11EdgeS005G019082F01LogDown = N3.frac (648126730305) (549755813888) := by simp only [q11EdgeS005G019082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((648126730305 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (98370916417 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082F01LogDown - (1 : Rat)) = N3.frac (98370916417) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((648126730305 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1197882544193 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082F01LogDown + (1 : Rat)) = N3.frac (1197882544193) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (98370916417 : Int) * 549755813888 * (1197882544193 : Int) = (98370916417 : Int) * 549755813888 * (1197882544193 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G019082F01LogDown - (1 : Rat)) / (q11EdgeS005G019082F01LogDown + (1 : Rat))) = N3.frac (98370916417) (1197882544193) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G019082F01LogDown = ((q11EdgeS005G019082F01LogDown - (1 : Rat)) / (q11EdgeS005G019082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G019082F01LogDown = N3.frac (98370916417) (1197882544193) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G019082F01LogY = N3.frac (98370916417) (1197882544193) := by simp only [q11EdgeS005G019082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (98370916417 : Int) * 1197882544193 = (98370916417 : Int) * 1197882544193 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G019082F01LogDown = q11EdgeS005G019082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G019082F01LogH0 : Rat := ((21126362755602396920224779748031566852915480139568998245693945860043126273518028773623544143898472752172598232639970584749932 : Rat) / 21078786362159054102769054842894951383707356600522207333611106452941444692571884781877084968384334856838030208121209390027785)
def q11EdgeS005G019082F01LogH1 : Rat := ((4916523082507479404273996147950926309319977511355668838746055352571675004463683405955829970053796323 : Rat) / 14689842165510890948456737677310954861559620839834071146405805247362694126955644348440675886753603465)
def q11EdgeS005G019082F01LogH2 : Rat := ((2057389923220971125228338562002105705157714052729348677008539878058916124512 : Rat) / 10237376058567285238955990353691231241362392800729748220212942855963766827785)
def q11EdgeS005G019082F01LogH3 : Rat := ((204916364840245444389700167482476283952081439707119 : Rat) / 1426888966997716149015573201954675733559595075360693)
def q11EdgeS005G019082F01LogH4 : Rat := ((15871240021275724179294740 : Rat) / 142057336378547165204103651)
def q11EdgeS005G019082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082F01LogP1 : Rat := ((9676837196720400117889 : Rat) / 1434922589682294598021249)
def q11EdgeS005G019082F01LogP2 : Rat := ((93641178131831531730101096728342485097816321 : Rat) / 2059002838380542783572255702676299759826255520001)
def q11EdgeS005G019082F01LogP3 : Rat := ((906150435690828273616932809903070741434610791900710019344868266369 : Rat) / 2954509685012203532166230982306271642528829091119696456049911358142501249)
def q11EdgeS005G019082F01LogP4 : Rat := ((8768670241917403874881642271772524850014504301640406505476403936038421630963402653975041 : Rat) / 4239492688459131586856201349873291446337552911929024861877577271966145491184890143850122911040001)
def q11EdgeS005G019082F01LogP5 : Rat := ((84852994362761603252216269933919869817961529044557520431016089771208487243267502675290316928993231010863608449 : Rat) / 6083343827462930476989626217285700255038198153108862145342310664629565567841813789863516585392304431987887505951286981249)
def q11EdgeS005G019082F01LogP6 : Rat := ((821108612102677906773809081747431504998847593612147573561752384824850936389776871714326110505951955881092542384372223170359536444161 : Rat) / 8729127478830910132952825860539218642436131661904875596677742930381726589593751603144844881452420280941618845320168746633376113728878889966560001)
theorem q11EdgeS005G019082F01LogH6_exact : hsum (q11EdgeS005G019082F01LogY ^ 2) 6 0 = q11EdgeS005G019082F01LogH6 := by
  have hBridge1 : q11EdgeS005G019082F01LogY = N3.frac (98370916417) (1197882544193) := by simp only [q11EdgeS005G019082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (98370916417 : Int) * (98370916417 : Int) * (1434922589682294598021249 : Int) = (9676837196720400117889 : Int) * 1197882544193 * 1197882544193 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) = N3.frac (9676837196720400117889) (1434922589682294598021249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F01LogY ^ 2) = (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) := pow_two q11EdgeS005G019082F01LogY
  have hBridge8 : (q11EdgeS005G019082F01LogY ^ 2) = N3.frac (9676837196720400117889) (1434922589682294598021249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G019082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G019082F01LogH5_exact : hsum (q11EdgeS005G019082F01LogY ^ 2) 5 1 = q11EdgeS005G019082F01LogH5 := by
  have hBridge1 : q11EdgeS005G019082F01LogY = N3.frac (98370916417) (1197882544193) := by simp only [q11EdgeS005G019082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (98370916417 : Int) * (98370916417 : Int) * (1434922589682294598021249 : Int) = (9676837196720400117889 : Int) * 1197882544193 * 1197882544193 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) = N3.frac (9676837196720400117889) (1434922589682294598021249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F01LogY ^ 2) = (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) := pow_two q11EdgeS005G019082F01LogY
  have hBridge8 : (q11EdgeS005G019082F01LogY ^ 2) = N3.frac (9676837196720400117889) (1434922589682294598021249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9676837196720400117889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1434922589682294598021249 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F01LogY ^ 2) * q11EdgeS005G019082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082F01LogY ^ 2) * q11EdgeS005G019082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082F01LogY ^ 2) * q11EdgeS005G019082F01LogH6)) = q11EdgeS005G019082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F01LogY ^ 2) 5 0 q11EdgeS005G019082F01LogH6 q11EdgeS005G019082F01LogH5 q11EdgeS005G019082F01LogH6_exact hBridge32
theorem q11EdgeS005G019082F01LogH4_exact : hsum (q11EdgeS005G019082F01LogY ^ 2) 4 2 = q11EdgeS005G019082F01LogH4 := by
  have hBridge1 : q11EdgeS005G019082F01LogY = N3.frac (98370916417) (1197882544193) := by simp only [q11EdgeS005G019082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (98370916417 : Int) * (98370916417 : Int) * (1434922589682294598021249 : Int) = (9676837196720400117889 : Int) * 1197882544193 * 1197882544193 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) = N3.frac (9676837196720400117889) (1434922589682294598021249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F01LogY ^ 2) = (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) := pow_two q11EdgeS005G019082F01LogY
  have hBridge8 : (q11EdgeS005G019082F01LogY ^ 2) = N3.frac (9676837196720400117889) (1434922589682294598021249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F01LogH4 = N3.frac (15871240021275724179294740) (142057336378547165204103651) := by simp only [q11EdgeS005G019082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15784148486505240578233739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9676837196720400117889 : Int) * (1 : Int) * (15784148486505240578233739 : Int) = (9676837196720400117889 : Int) * 1434922589682294598021249 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F01LogY ^ 2) * q11EdgeS005G019082F01LogH5) = N3.frac (9676837196720400117889) (15784148486505240578233739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15784148486505240578233739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (142057336378547165204103651 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15784148486505240578233739 + (9676837196720400117889 : Int) * 9) * (142057336378547165204103651 : Int) = (15871240021275724179294740 : Int) * 9 * 15784148486505240578233739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082F01LogY ^ 2) * q11EdgeS005G019082F01LogH5)) = N3.frac (15871240021275724179294740) (142057336378547165204103651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (142057336378547165204103651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (142057336378547165204103651 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15871240021275724179294740 : Int) * 142057336378547165204103651 = (15871240021275724179294740 : Int) * 142057336378547165204103651 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082F01LogY ^ 2) * q11EdgeS005G019082F01LogH5)) = q11EdgeS005G019082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F01LogY ^ 2) 4 1 q11EdgeS005G019082F01LogH5 q11EdgeS005G019082F01LogH4 q11EdgeS005G019082F01LogH5_exact hBridge32
theorem q11EdgeS005G019082F01LogH3_exact : hsum (q11EdgeS005G019082F01LogY ^ 2) 3 3 = q11EdgeS005G019082F01LogH3 := by
  have hBridge1 : q11EdgeS005G019082F01LogY = N3.frac (98370916417) (1197882544193) := by simp only [q11EdgeS005G019082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (98370916417 : Int) * (98370916417 : Int) * (1434922589682294598021249 : Int) = (9676837196720400117889 : Int) * 1197882544193 * 1197882544193 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) = N3.frac (9676837196720400117889) (1434922589682294598021249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F01LogY ^ 2) = (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) := pow_two q11EdgeS005G019082F01LogY
  have hBridge8 : (q11EdgeS005G019082F01LogY ^ 2) = N3.frac (9676837196720400117889) (1434922589682294598021249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F01LogH3 = N3.frac (204916364840245444389700167482476283952081439707119) (1426888966997716149015573201954675733559595075360693) := by simp only [q11EdgeS005G019082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F01LogH4 = N3.frac (15871240021275724179294740) (142057336378547165204103651) := by simp only [q11EdgeS005G019082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (142057336378547165204103651 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (203841280999673735573653314564953676222799296480099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9676837196720400117889 : Int) * (15871240021275724179294740 : Int) * (203841280999673735573653314564953676222799296480099 : Int) = (153583405795958402292407559646086818468877603860 : Int) * 1434922589682294598021249 * 142057336378547165204103651 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F01LogY ^ 2) * q11EdgeS005G019082F01LogH4) = N3.frac (153583405795958402292407559646086818468877603860) (203841280999673735573653314564953676222799296480099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (203841280999673735573653314564953676222799296480099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1426888966997716149015573201954675733559595075360693 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 203841280999673735573653314564953676222799296480099 + (153583405795958402292407559646086818468877603860 : Int) * 7) * (1426888966997716149015573201954675733559595075360693 : Int) = (204916364840245444389700167482476283952081439707119 : Int) * 7 * 203841280999673735573653314564953676222799296480099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082F01LogY ^ 2) * q11EdgeS005G019082F01LogH4)) = N3.frac (204916364840245444389700167482476283952081439707119) (1426888966997716149015573201954675733559595075360693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1426888966997716149015573201954675733559595075360693 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1426888966997716149015573201954675733559595075360693 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (204916364840245444389700167482476283952081439707119 : Int) * 1426888966997716149015573201954675733559595075360693 = (204916364840245444389700167482476283952081439707119 : Int) * 1426888966997716149015573201954675733559595075360693 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082F01LogY ^ 2) * q11EdgeS005G019082F01LogH4)) = q11EdgeS005G019082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F01LogY ^ 2) 3 2 q11EdgeS005G019082F01LogH4 q11EdgeS005G019082F01LogH3 q11EdgeS005G019082F01LogH4_exact hBridge32
theorem q11EdgeS005G019082F01LogH2_exact : hsum (q11EdgeS005G019082F01LogY ^ 2) 2 4 = q11EdgeS005G019082F01LogH2 := by
  have hBridge1 : q11EdgeS005G019082F01LogY = N3.frac (98370916417) (1197882544193) := by simp only [q11EdgeS005G019082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (98370916417 : Int) * (98370916417 : Int) * (1434922589682294598021249 : Int) = (9676837196720400117889 : Int) * 1197882544193 * 1197882544193 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) = N3.frac (9676837196720400117889) (1434922589682294598021249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F01LogY ^ 2) = (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) := pow_two q11EdgeS005G019082F01LogY
  have hBridge8 : (q11EdgeS005G019082F01LogY ^ 2) = N3.frac (9676837196720400117889) (1434922589682294598021249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F01LogH2 = N3.frac (2057389923220971125228338562002105705157714052729348677008539878058916124512) (10237376058567285238955990353691231241362392800729748220212942855963766827785) := by simp only [q11EdgeS005G019082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F01LogH3 = N3.frac (204916364840245444389700167482476283952081439707119) (1426888966997716149015573201954675733559595075360693) := by simp only [q11EdgeS005G019082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1426888966997716149015573201954675733559595075360693 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2047475211713457047791198070738246248272478560145949644042588571192753365557 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9676837196720400117889 : Int) * (204916364840245444389700167482476283952081439707119 : Int) * (2047475211713457047791198070738246248272478560145949644042588571192753365557 : Int) = (1982942301502815487428098252771891377047098516679806593190261373232551791 : Int) * 1434922589682294598021249 * 1426888966997716149015573201954675733559595075360693 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F01LogY ^ 2) * q11EdgeS005G019082F01LogH3) = N3.frac (1982942301502815487428098252771891377047098516679806593190261373232551791) (2047475211713457047791198070738246248272478560145949644042588571192753365557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2047475211713457047791198070738246248272478560145949644042588571192753365557 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10237376058567285238955990353691231241362392800729748220212942855963766827785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2047475211713457047791198070738246248272478560145949644042588571192753365557 + (1982942301502815487428098252771891377047098516679806593190261373232551791 : Int) * 5) * (10237376058567285238955990353691231241362392800729748220212942855963766827785 : Int) = (2057389923220971125228338562002105705157714052729348677008539878058916124512 : Int) * 5 * 2047475211713457047791198070738246248272478560145949644042588571192753365557 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082F01LogY ^ 2) * q11EdgeS005G019082F01LogH3)) = N3.frac (2057389923220971125228338562002105705157714052729348677008539878058916124512) (10237376058567285238955990353691231241362392800729748220212942855963766827785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10237376058567285238955990353691231241362392800729748220212942855963766827785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10237376058567285238955990353691231241362392800729748220212942855963766827785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2057389923220971125228338562002105705157714052729348677008539878058916124512 : Int) * 10237376058567285238955990353691231241362392800729748220212942855963766827785 = (2057389923220971125228338562002105705157714052729348677008539878058916124512 : Int) * 10237376058567285238955990353691231241362392800729748220212942855963766827785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082F01LogY ^ 2) * q11EdgeS005G019082F01LogH3)) = q11EdgeS005G019082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F01LogY ^ 2) 2 3 q11EdgeS005G019082F01LogH3 q11EdgeS005G019082F01LogH2 q11EdgeS005G019082F01LogH3_exact hBridge32
theorem q11EdgeS005G019082F01LogH1_exact : hsum (q11EdgeS005G019082F01LogY ^ 2) 1 5 = q11EdgeS005G019082F01LogH1 := by
  have hBridge1 : q11EdgeS005G019082F01LogY = N3.frac (98370916417) (1197882544193) := by simp only [q11EdgeS005G019082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (98370916417 : Int) * (98370916417 : Int) * (1434922589682294598021249 : Int) = (9676837196720400117889 : Int) * 1197882544193 * 1197882544193 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) = N3.frac (9676837196720400117889) (1434922589682294598021249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F01LogY ^ 2) = (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) := pow_two q11EdgeS005G019082F01LogY
  have hBridge8 : (q11EdgeS005G019082F01LogY ^ 2) = N3.frac (9676837196720400117889) (1434922589682294598021249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F01LogH1 = N3.frac (4916523082507479404273996147950926309319977511355668838746055352571675004463683405955829970053796323) (14689842165510890948456737677310954861559620839834071146405805247362694126955644348440675886753603465) := by simp only [q11EdgeS005G019082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F01LogH2 = N3.frac (2057389923220971125228338562002105705157714052729348677008539878058916124512) (10237376058567285238955990353691231241362392800729748220212942855963766827785) := by simp only [q11EdgeS005G019082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10237376058567285238955990353691231241362392800729748220212942855963766827785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14689842165510890948456737677310954861559620839834071146405805247362694126955644348440675886753603465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9676837196720400117889 : Int) * (2057389923220971125228338562002105705157714052729348677008539878058916124512 : Int) * (14689842165510890948456737677310954861559620839834071146405805247362694126955644348440675886753603465 : Int) = (19909027337182421455083588847274688800103898077645123277453603450776962145135289808938007802595168 : Int) * 1434922589682294598021249 * 10237376058567285238955990353691231241362392800729748220212942855963766827785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F01LogY ^ 2) * q11EdgeS005G019082F01LogH2) = N3.frac (19909027337182421455083588847274688800103898077645123277453603450776962145135289808938007802595168) (14689842165510890948456737677310954861559620839834071146405805247362694126955644348440675886753603465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14689842165510890948456737677310954861559620839834071146405805247362694126955644348440675886753603465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14689842165510890948456737677310954861559620839834071146405805247362694126955644348440675886753603465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14689842165510890948456737677310954861559620839834071146405805247362694126955644348440675886753603465 + (19909027337182421455083588847274688800103898077645123277453603450776962145135289808938007802595168 : Int) * 3) * (14689842165510890948456737677310954861559620839834071146405805247362694126955644348440675886753603465 : Int) = (4916523082507479404273996147950926309319977511355668838746055352571675004463683405955829970053796323 : Int) * 3 * 14689842165510890948456737677310954861559620839834071146405805247362694126955644348440675886753603465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082F01LogY ^ 2) * q11EdgeS005G019082F01LogH2)) = N3.frac (4916523082507479404273996147950926309319977511355668838746055352571675004463683405955829970053796323) (14689842165510890948456737677310954861559620839834071146405805247362694126955644348440675886753603465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14689842165510890948456737677310954861559620839834071146405805247362694126955644348440675886753603465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14689842165510890948456737677310954861559620839834071146405805247362694126955644348440675886753603465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4916523082507479404273996147950926309319977511355668838746055352571675004463683405955829970053796323 : Int) * 14689842165510890948456737677310954861559620839834071146405805247362694126955644348440675886753603465 = (4916523082507479404273996147950926309319977511355668838746055352571675004463683405955829970053796323 : Int) * 14689842165510890948456737677310954861559620839834071146405805247362694126955644348440675886753603465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082F01LogY ^ 2) * q11EdgeS005G019082F01LogH2)) = q11EdgeS005G019082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F01LogY ^ 2) 1 4 q11EdgeS005G019082F01LogH2 q11EdgeS005G019082F01LogH1 q11EdgeS005G019082F01LogH2_exact hBridge32
theorem q11EdgeS005G019082F01LogH0_exact : hsum (q11EdgeS005G019082F01LogY ^ 2) 0 6 = q11EdgeS005G019082F01LogH0 := by
  have hBridge1 : q11EdgeS005G019082F01LogY = N3.frac (98370916417) (1197882544193) := by simp only [q11EdgeS005G019082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (98370916417 : Int) * (98370916417 : Int) * (1434922589682294598021249 : Int) = (9676837196720400117889 : Int) * 1197882544193 * 1197882544193 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) = N3.frac (9676837196720400117889) (1434922589682294598021249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F01LogY ^ 2) = (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) := pow_two q11EdgeS005G019082F01LogY
  have hBridge8 : (q11EdgeS005G019082F01LogY ^ 2) = N3.frac (9676837196720400117889) (1434922589682294598021249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F01LogH0 = N3.frac (21126362755602396920224779748031566852915480139568998245693945860043126273518028773623544143898472752172598232639970584749932) (21078786362159054102769054842894951383707356600522207333611106452941444692571884781877084968384334856838030208121209390027785) := by simp only [q11EdgeS005G019082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F01LogH1 = N3.frac (4916523082507479404273996147950926309319977511355668838746055352571675004463683405955829970053796323) (14689842165510890948456737677310954861559620839834071146405805247362694126955644348440675886753603465) := by simp only [q11EdgeS005G019082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14689842165510890948456737677310954861559620839834071146405805247362694126955644348440675886753603465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21078786362159054102769054842894951383707356600522207333611106452941444692571884781877084968384334856838030208121209390027785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9676837196720400117889 : Int) * (4916523082507479404273996147950926309319977511355668838746055352571675004463683405955829970053796323 : Int) * (21078786362159054102769054842894951383707356600522207333611106452941444692571884781877084968384334856838030208121209390027785 : Int) = (47576393443342817455724905136615469208123539046790912082839407101681580946143991746459175514137895334568024518761194722147 : Int) * 1434922589682294598021249 * 14689842165510890948456737677310954861559620839834071146405805247362694126955644348440675886753603465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F01LogY ^ 2) * q11EdgeS005G019082F01LogH1) = N3.frac (47576393443342817455724905136615469208123539046790912082839407101681580946143991746459175514137895334568024518761194722147) (21078786362159054102769054842894951383707356600522207333611106452941444692571884781877084968384334856838030208121209390027785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21078786362159054102769054842894951383707356600522207333611106452941444692571884781877084968384334856838030208121209390027785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21078786362159054102769054842894951383707356600522207333611106452941444692571884781877084968384334856838030208121209390027785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 21078786362159054102769054842894951383707356600522207333611106452941444692571884781877084968384334856838030208121209390027785 + (47576393443342817455724905136615469208123539046790912082839407101681580946143991746459175514137895334568024518761194722147 : Int) * 1) * (21078786362159054102769054842894951383707356600522207333611106452941444692571884781877084968384334856838030208121209390027785 : Int) = (21126362755602396920224779748031566852915480139568998245693945860043126273518028773623544143898472752172598232639970584749932 : Int) * 1 * 21078786362159054102769054842894951383707356600522207333611106452941444692571884781877084968384334856838030208121209390027785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082F01LogY ^ 2) * q11EdgeS005G019082F01LogH1)) = N3.frac (21126362755602396920224779748031566852915480139568998245693945860043126273518028773623544143898472752172598232639970584749932) (21078786362159054102769054842894951383707356600522207333611106452941444692571884781877084968384334856838030208121209390027785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21078786362159054102769054842894951383707356600522207333611106452941444692571884781877084968384334856838030208121209390027785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21078786362159054102769054842894951383707356600522207333611106452941444692571884781877084968384334856838030208121209390027785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21126362755602396920224779748031566852915480139568998245693945860043126273518028773623544143898472752172598232639970584749932 : Int) * 21078786362159054102769054842894951383707356600522207333611106452941444692571884781877084968384334856838030208121209390027785 = (21126362755602396920224779748031566852915480139568998245693945860043126273518028773623544143898472752172598232639970584749932 : Int) * 21078786362159054102769054842894951383707356600522207333611106452941444692571884781877084968384334856838030208121209390027785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082F01LogY ^ 2) * q11EdgeS005G019082F01LogH1)) = q11EdgeS005G019082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F01LogY ^ 2) 0 5 q11EdgeS005G019082F01LogH1 q11EdgeS005G019082F01LogH0 q11EdgeS005G019082F01LogH1_exact hBridge32
theorem q11EdgeS005G019082F01LogP0_exact : (q11EdgeS005G019082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G019082F01LogP0 := by
  have hBridge1 : q11EdgeS005G019082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G019082F01LogP1_exact : (q11EdgeS005G019082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G019082F01LogP1 := by
  have hBridge1 : q11EdgeS005G019082F01LogP1 = N3.frac (9676837196720400117889) (1434922589682294598021249) := by simp only [q11EdgeS005G019082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F01LogY = N3.frac (98370916417) (1197882544193) := by simp only [q11EdgeS005G019082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (98370916417 : Int) * (98370916417 : Int) * (1434922589682294598021249 : Int) = (9676837196720400117889 : Int) * 1197882544193 * 1197882544193 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) = N3.frac (9676837196720400117889) (1434922589682294598021249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F01LogY ^ 2) = (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) := pow_two q11EdgeS005G019082F01LogY
  have hBridge10 : (q11EdgeS005G019082F01LogY ^ 2) = N3.frac (9676837196720400117889) (1434922589682294598021249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (9676837196720400117889 : Int) * (1434922589682294598021249 : Int) = (9676837196720400117889 : Int) * 1 * 1434922589682294598021249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F01LogP0 * (q11EdgeS005G019082F01LogY ^ 2)) = N3.frac (9676837196720400117889) (1434922589682294598021249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9676837196720400117889 : Int) * 1434922589682294598021249 = (9676837196720400117889 : Int) * 1434922589682294598021249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F01LogP0 * (q11EdgeS005G019082F01LogY ^ 2)) = q11EdgeS005G019082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F01LogY ^ 2) 0 q11EdgeS005G019082F01LogP0 q11EdgeS005G019082F01LogP1 q11EdgeS005G019082F01LogP0_exact hBridge19
theorem q11EdgeS005G019082F01LogP2_exact : (q11EdgeS005G019082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G019082F01LogP2 := by
  have hBridge1 : q11EdgeS005G019082F01LogP2 = N3.frac (93641178131831531730101096728342485097816321) (2059002838380542783572255702676299759826255520001) := by simp only [q11EdgeS005G019082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F01LogP1 = N3.frac (9676837196720400117889) (1434922589682294598021249) := by simp only [q11EdgeS005G019082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F01LogY = N3.frac (98370916417) (1197882544193) := by simp only [q11EdgeS005G019082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (98370916417 : Int) * (98370916417 : Int) * (1434922589682294598021249 : Int) = (9676837196720400117889 : Int) * 1197882544193 * 1197882544193 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) = N3.frac (9676837196720400117889) (1434922589682294598021249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F01LogY ^ 2) = (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) := pow_two q11EdgeS005G019082F01LogY
  have hBridge10 : (q11EdgeS005G019082F01LogY ^ 2) = N3.frac (9676837196720400117889) (1434922589682294598021249) := hBridge9.trans hBridge8
  have hInt11 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2059002838380542783572255702676299759826255520001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9676837196720400117889 : Int) * (9676837196720400117889 : Int) * (2059002838380542783572255702676299759826255520001 : Int) = (93641178131831531730101096728342485097816321 : Int) * 1434922589682294598021249 * 1434922589682294598021249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F01LogP1 * (q11EdgeS005G019082F01LogY ^ 2)) = N3.frac (93641178131831531730101096728342485097816321) (2059002838380542783572255702676299759826255520001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2059002838380542783572255702676299759826255520001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2059002838380542783572255702676299759826255520001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (93641178131831531730101096728342485097816321 : Int) * 2059002838380542783572255702676299759826255520001 = (93641178131831531730101096728342485097816321 : Int) * 2059002838380542783572255702676299759826255520001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F01LogP1 * (q11EdgeS005G019082F01LogY ^ 2)) = q11EdgeS005G019082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F01LogY ^ 2) 1 q11EdgeS005G019082F01LogP1 q11EdgeS005G019082F01LogP2 q11EdgeS005G019082F01LogP1_exact hBridge19
theorem q11EdgeS005G019082F01LogP3_exact : (q11EdgeS005G019082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G019082F01LogP3 := by
  have hBridge1 : q11EdgeS005G019082F01LogP3 = N3.frac (906150435690828273616932809903070741434610791900710019344868266369) (2954509685012203532166230982306271642528829091119696456049911358142501249) := by simp only [q11EdgeS005G019082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F01LogP2 = N3.frac (93641178131831531730101096728342485097816321) (2059002838380542783572255702676299759826255520001) := by simp only [q11EdgeS005G019082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F01LogY = N3.frac (98370916417) (1197882544193) := by simp only [q11EdgeS005G019082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (98370916417 : Int) * (98370916417 : Int) * (1434922589682294598021249 : Int) = (9676837196720400117889 : Int) * 1197882544193 * 1197882544193 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) = N3.frac (9676837196720400117889) (1434922589682294598021249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F01LogY ^ 2) = (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) := pow_two q11EdgeS005G019082F01LogY
  have hBridge10 : (q11EdgeS005G019082F01LogY ^ 2) = N3.frac (9676837196720400117889) (1434922589682294598021249) := hBridge9.trans hBridge8
  have hInt11 : (2059002838380542783572255702676299759826255520001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2954509685012203532166230982306271642528829091119696456049911358142501249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (93641178131831531730101096728342485097816321 : Int) * (9676837196720400117889 : Int) * (2954509685012203532166230982306271642528829091119696456049911358142501249 : Int) = (906150435690828273616932809903070741434610791900710019344868266369 : Int) * 2059002838380542783572255702676299759826255520001 * 1434922589682294598021249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F01LogP2 * (q11EdgeS005G019082F01LogY ^ 2)) = N3.frac (906150435690828273616932809903070741434610791900710019344868266369) (2954509685012203532166230982306271642528829091119696456049911358142501249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2954509685012203532166230982306271642528829091119696456049911358142501249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2954509685012203532166230982306271642528829091119696456049911358142501249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (906150435690828273616932809903070741434610791900710019344868266369 : Int) * 2954509685012203532166230982306271642528829091119696456049911358142501249 = (906150435690828273616932809903070741434610791900710019344868266369 : Int) * 2954509685012203532166230982306271642528829091119696456049911358142501249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F01LogP2 * (q11EdgeS005G019082F01LogY ^ 2)) = q11EdgeS005G019082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F01LogY ^ 2) 2 q11EdgeS005G019082F01LogP2 q11EdgeS005G019082F01LogP3 q11EdgeS005G019082F01LogP2_exact hBridge19
theorem q11EdgeS005G019082F01LogP4_exact : (q11EdgeS005G019082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G019082F01LogP4 := by
  have hBridge1 : q11EdgeS005G019082F01LogP4 = N3.frac (8768670241917403874881642271772524850014504301640406505476403936038421630963402653975041) (4239492688459131586856201349873291446337552911929024861877577271966145491184890143850122911040001) := by simp only [q11EdgeS005G019082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F01LogP3 = N3.frac (906150435690828273616932809903070741434610791900710019344868266369) (2954509685012203532166230982306271642528829091119696456049911358142501249) := by simp only [q11EdgeS005G019082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F01LogY = N3.frac (98370916417) (1197882544193) := by simp only [q11EdgeS005G019082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (98370916417 : Int) * (98370916417 : Int) * (1434922589682294598021249 : Int) = (9676837196720400117889 : Int) * 1197882544193 * 1197882544193 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) = N3.frac (9676837196720400117889) (1434922589682294598021249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F01LogY ^ 2) = (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) := pow_two q11EdgeS005G019082F01LogY
  have hBridge10 : (q11EdgeS005G019082F01LogY ^ 2) = N3.frac (9676837196720400117889) (1434922589682294598021249) := hBridge9.trans hBridge8
  have hInt11 : (2954509685012203532166230982306271642528829091119696456049911358142501249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4239492688459131586856201349873291446337552911929024861877577271966145491184890143850122911040001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (906150435690828273616932809903070741434610791900710019344868266369 : Int) * (9676837196720400117889 : Int) * (4239492688459131586856201349873291446337552911929024861877577271966145491184890143850122911040001 : Int) = (8768670241917403874881642271772524850014504301640406505476403936038421630963402653975041 : Int) * 2954509685012203532166230982306271642528829091119696456049911358142501249 * 1434922589682294598021249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F01LogP3 * (q11EdgeS005G019082F01LogY ^ 2)) = N3.frac (8768670241917403874881642271772524850014504301640406505476403936038421630963402653975041) (4239492688459131586856201349873291446337552911929024861877577271966145491184890143850122911040001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4239492688459131586856201349873291446337552911929024861877577271966145491184890143850122911040001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4239492688459131586856201349873291446337552911929024861877577271966145491184890143850122911040001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8768670241917403874881642271772524850014504301640406505476403936038421630963402653975041 : Int) * 4239492688459131586856201349873291446337552911929024861877577271966145491184890143850122911040001 = (8768670241917403874881642271772524850014504301640406505476403936038421630963402653975041 : Int) * 4239492688459131586856201349873291446337552911929024861877577271966145491184890143850122911040001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F01LogP3 * (q11EdgeS005G019082F01LogY ^ 2)) = q11EdgeS005G019082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F01LogY ^ 2) 3 q11EdgeS005G019082F01LogP3 q11EdgeS005G019082F01LogP4 q11EdgeS005G019082F01LogP3_exact hBridge19
theorem q11EdgeS005G019082F01LogP5_exact : (q11EdgeS005G019082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G019082F01LogP5 := by
  have hBridge1 : q11EdgeS005G019082F01LogP5 = N3.frac (84852994362761603252216269933919869817961529044557520431016089771208487243267502675290316928993231010863608449) (6083343827462930476989626217285700255038198153108862145342310664629565567841813789863516585392304431987887505951286981249) := by simp only [q11EdgeS005G019082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F01LogP4 = N3.frac (8768670241917403874881642271772524850014504301640406505476403936038421630963402653975041) (4239492688459131586856201349873291446337552911929024861877577271966145491184890143850122911040001) := by simp only [q11EdgeS005G019082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F01LogY = N3.frac (98370916417) (1197882544193) := by simp only [q11EdgeS005G019082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (98370916417 : Int) * (98370916417 : Int) * (1434922589682294598021249 : Int) = (9676837196720400117889 : Int) * 1197882544193 * 1197882544193 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) = N3.frac (9676837196720400117889) (1434922589682294598021249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F01LogY ^ 2) = (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) := pow_two q11EdgeS005G019082F01LogY
  have hBridge10 : (q11EdgeS005G019082F01LogY ^ 2) = N3.frac (9676837196720400117889) (1434922589682294598021249) := hBridge9.trans hBridge8
  have hInt11 : (4239492688459131586856201349873291446337552911929024861877577271966145491184890143850122911040001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6083343827462930476989626217285700255038198153108862145342310664629565567841813789863516585392304431987887505951286981249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8768670241917403874881642271772524850014504301640406505476403936038421630963402653975041 : Int) * (9676837196720400117889 : Int) * (6083343827462930476989626217285700255038198153108862145342310664629565567841813789863516585392304431987887505951286981249 : Int) = (84852994362761603252216269933919869817961529044557520431016089771208487243267502675290316928993231010863608449 : Int) * 4239492688459131586856201349873291446337552911929024861877577271966145491184890143850122911040001 * 1434922589682294598021249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F01LogP4 * (q11EdgeS005G019082F01LogY ^ 2)) = N3.frac (84852994362761603252216269933919869817961529044557520431016089771208487243267502675290316928993231010863608449) (6083343827462930476989626217285700255038198153108862145342310664629565567841813789863516585392304431987887505951286981249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6083343827462930476989626217285700255038198153108862145342310664629565567841813789863516585392304431987887505951286981249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6083343827462930476989626217285700255038198153108862145342310664629565567841813789863516585392304431987887505951286981249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (84852994362761603252216269933919869817961529044557520431016089771208487243267502675290316928993231010863608449 : Int) * 6083343827462930476989626217285700255038198153108862145342310664629565567841813789863516585392304431987887505951286981249 = (84852994362761603252216269933919869817961529044557520431016089771208487243267502675290316928993231010863608449 : Int) * 6083343827462930476989626217285700255038198153108862145342310664629565567841813789863516585392304431987887505951286981249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F01LogP4 * (q11EdgeS005G019082F01LogY ^ 2)) = q11EdgeS005G019082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F01LogY ^ 2) 4 q11EdgeS005G019082F01LogP4 q11EdgeS005G019082F01LogP5 q11EdgeS005G019082F01LogP4_exact hBridge19
theorem q11EdgeS005G019082F01LogP6_exact : (q11EdgeS005G019082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G019082F01LogP6 := by
  have hBridge1 : q11EdgeS005G019082F01LogP6 = N3.frac (821108612102677906773809081747431504998847593612147573561752384824850936389776871714326110505951955881092542384372223170359536444161) (8729127478830910132952825860539218642436131661904875596677742930381726589593751603144844881452420280941618845320168746633376113728878889966560001) := by simp only [q11EdgeS005G019082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F01LogP5 = N3.frac (84852994362761603252216269933919869817961529044557520431016089771208487243267502675290316928993231010863608449) (6083343827462930476989626217285700255038198153108862145342310664629565567841813789863516585392304431987887505951286981249) := by simp only [q11EdgeS005G019082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F01LogY = N3.frac (98370916417) (1197882544193) := by simp only [q11EdgeS005G019082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (98370916417 : Int) * (98370916417 : Int) * (1434922589682294598021249 : Int) = (9676837196720400117889 : Int) * 1197882544193 * 1197882544193 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) = N3.frac (9676837196720400117889) (1434922589682294598021249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F01LogY ^ 2) = (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) := pow_two q11EdgeS005G019082F01LogY
  have hBridge10 : (q11EdgeS005G019082F01LogY ^ 2) = N3.frac (9676837196720400117889) (1434922589682294598021249) := hBridge9.trans hBridge8
  have hInt11 : (6083343827462930476989626217285700255038198153108862145342310664629565567841813789863516585392304431987887505951286981249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8729127478830910132952825860539218642436131661904875596677742930381726589593751603144844881452420280941618845320168746633376113728878889966560001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (84852994362761603252216269933919869817961529044557520431016089771208487243267502675290316928993231010863608449 : Int) * (9676837196720400117889 : Int) * (8729127478830910132952825860539218642436131661904875596677742930381726589593751603144844881452420280941618845320168746633376113728878889966560001 : Int) = (821108612102677906773809081747431504998847593612147573561752384824850936389776871714326110505951955881092542384372223170359536444161 : Int) * 6083343827462930476989626217285700255038198153108862145342310664629565567841813789863516585392304431987887505951286981249 * 1434922589682294598021249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F01LogP5 * (q11EdgeS005G019082F01LogY ^ 2)) = N3.frac (821108612102677906773809081747431504998847593612147573561752384824850936389776871714326110505951955881092542384372223170359536444161) (8729127478830910132952825860539218642436131661904875596677742930381726589593751603144844881452420280941618845320168746633376113728878889966560001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8729127478830910132952825860539218642436131661904875596677742930381726589593751603144844881452420280941618845320168746633376113728878889966560001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8729127478830910132952825860539218642436131661904875596677742930381726589593751603144844881452420280941618845320168746633376113728878889966560001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (821108612102677906773809081747431504998847593612147573561752384824850936389776871714326110505951955881092542384372223170359536444161 : Int) * 8729127478830910132952825860539218642436131661904875596677742930381726589593751603144844881452420280941618845320168746633376113728878889966560001 = (821108612102677906773809081747431504998847593612147573561752384824850936389776871714326110505951955881092542384372223170359536444161 : Int) * 8729127478830910132952825860539218642436131661904875596677742930381726589593751603144844881452420280941618845320168746633376113728878889966560001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F01LogP5 * (q11EdgeS005G019082F01LogY ^ 2)) = q11EdgeS005G019082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F01LogY ^ 2) 5 q11EdgeS005G019082F01LogP5 q11EdgeS005G019082F01LogP6 q11EdgeS005G019082F01LogP5_exact hBridge19
def q11EdgeS005G019082F01LogPositive : QI := ⟨((852619812899 : Rat) / 549755813888), ((213154953225 : Rat) / 137438953472)⟩
theorem q11EdgeS005G019082F01LogPositive_exact : logPos q11EdgeS005G019082F01LogArgument q11EdgeS005G019082F01LogK = q11EdgeS005G019082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G019082F01LogArgument q11EdgeS005G019082F01LogK q11EdgeS005G019082F01LogDown q11EdgeS005G019082F01LogUp q11EdgeS005G019082F01LogY q11EdgeS005G019082F01LogH0 q11EdgeS005G019082F01LogP6 q11EdgeS005G019082F01LogPositive
    q11EdgeS005G019082F01LogDown_exact q11EdgeS005G019082F01LogUp_exact q11EdgeS005G019082F01LogY_exact q11EdgeS005G019082F01LogH0_exact q11EdgeS005G019082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F01LogDown = N3.frac (648126730305) (549755813888) := by simp only [q11EdgeS005G019082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082F01LogUp = N3.frac (1296253460611) (1099511627776) := by simp only [q11EdgeS005G019082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082F01LogY = N3.frac (98370916417) (1197882544193) := by simp only [q11EdgeS005G019082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G019082F01LogH0 = N3.frac (21126362755602396920224779748031566852915480139568998245693945860043126273518028773623544143898472752172598232639970584749932) (21078786362159054102769054842894951383707356600522207333611106452941444692571884781877084968384334856838030208121209390027785) := by simp only [q11EdgeS005G019082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082F01LogP6 = N3.frac (821108612102677906773809081747431504998847593612147573561752384824850936389776871714326110505951955881092542384372223170359536444161) (8729127478830910132952825860539218642436131661904875596677742930381726589593751603144844881452420280941618845320168746633376113728878889966560001) := by simp only [q11EdgeS005G019082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (648126730305 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G019082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1197882544193 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1197882544193 ≤ (98370916417 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G019082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21078786362159054102769054842894951383707356600522207333611106452941444692571884781877084968384334856838030208121209390027785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (25249910236003798829155330301516952272950414093204253273182314919891257596791006071056181400134664006955192049022823594650564738760402505 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (98370916417 : Int) * (21126362755602396920224779748031566852915480139568998245693945860043126273518028773623544143898472752172598232639970584749932 : Int) * (25249910236003798829155330301516952272950414093204253273182314919891257596791006071056181400134664006955192049022823594650564738760402505 : Int) = (2078219664826585185924290025445847583165696429574965420831578778361225554667618689032722675202746483637922615900748467645774175618433644 : Int) * 1197882544193 * 21078786362159054102769054842894951383707356600522207333611106452941444692571884781877084968384334856838030208121209390027785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogH0) = N3.frac (2078219664826585185924290025445847583165696429574965420831578778361225554667618689032722675202746483637922615900748467645774175618433644) (25249910236003798829155330301516952272950414093204253273182314919891257596791006071056181400134664006955192049022823594650564738760402505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (25249910236003798829155330301516952272950414093204253273182314919891257596791006071056181400134664006955192049022823594650564738760402505 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25249910236003798829155330301516952272950414093204253273182314919891257596791006071056181400134664006955192049022823594650564738760402505 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2078219664826585185924290025445847583165696429574965420831578778361225554667618689032722675202746483637922615900748467645774175618433644 : Int) * (25249910236003798829155330301516952272950414093204253273182314919891257596791006071056181400134664006955192049022823594650564738760402505 : Int) = (4156439329653170371848580050891695166331392859149930841663157556722451109335237378065445350405492967275845231801496935291548351236867288 : Int) * 1 * 25249910236003798829155330301516952272950414093204253273182314919891257596791006071056181400134664006955192049022823594650564738760402505 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogH0)) = N3.frac (4156439329653170371848580050891695166331392859149930841663157556722451109335237378065445350405492967275845231801496935291548351236867288) (25249910236003798829155330301516952272950414093204253273182314919891257596791006071056181400134664006955192049022823594650564738760402505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (8729127478830910132952825860539218642436131661904875596677742930381726589593751603144844881452420280941618845320168746633376113728878889966560001 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10456469432926998379311274929471603830257688950671733676499493639782481923818680328670819246486558683211858212132198669873272582522624360930712594690068624193 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (98370916417 : Int) * (821108612102677906773809081747431504998847593612147573561752384824850936389776871714326110505951955881092542384372223170359536444161 : Int) * (10456469432926998379311274929471603830257688950671733676499493639782481923818680328670819246486558683211858212132198669873272582522624360930712594690068624193 : Int) = (80773206650431402989118891305292104882674154312542152074712502835655830648082924380689705318061705432996626077535109852507908711387427118691137 : Int) * 1197882544193 * 8729127478830910132952825860539218642436131661904875596677742930381726589593751603144844881452420280941618845320168746633376113728878889966560001 := by decide +kernel
  have hBridge31 : (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogP6) = N3.frac (80773206650431402989118891305292104882674154312542152074712502835655830648082924380689705318061705432996626077535109852507908711387427118691137) (10456469432926998379311274929471603830257688950671733676499493639782481923818680328670819246486558683211858212132198669873272582522624360930712594690068624193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1197882544193 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (98370916417 : Int) * (98370916417 : Int) * (1434922589682294598021249 : Int) = (9676837196720400117889 : Int) * 1197882544193 * 1197882544193 := by decide +kernel
  have hBridge36 : (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) = N3.frac (9676837196720400117889) (1434922589682294598021249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G019082F01LogY ^ 2) = (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogY) := pow_two q11EdgeS005G019082F01LogY
  have hBridge38 : (q11EdgeS005G019082F01LogY ^ 2) = N3.frac (9676837196720400117889) (1434922589682294598021249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1434922589682294598021249 - (9676837196720400117889 : Int) * 1) * (1434922589682294598021249 : Int) = (1425245752485574197903360 : Int) * 1 * 1434922589682294598021249 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G019082F01LogY ^ 2)) = N3.frac (1425245752485574197903360) (1434922589682294598021249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (10456469432926998379311274929471603830257688950671733676499493639782481923818680328670819246486558683211858212132198669873272582522624360930712594690068624193 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1434922589682294598021249 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (10385953048919606535958323889352654197040099092636037574416396645439640297389149487877039453476391218893570885680137070946369930554000810142868728475832811520 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1425245752485574197903360 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (80773206650431402989118891305292104882674154312542152074712502835655830648082924380689705318061705432996626077535109852507908711387427118691137 : Int) * 1434922589682294598021249 * (10385953048919606535958323889352654197040099092636037574416396645439640297389149487877039453476391218893570885680137070946369930554000810142868728475832811520 : Int) = (80773206650431402989118891305292104882674154312542152074712502835655830648082924380689705318061705432996626077535109852507908711387427118691137 : Int) * 10456469432926998379311274929471603830257688950671733676499493639782481923818680328670819246486558683211858212132198669873272582522624360930712594690068624193 * (1425245752485574197903360 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogP6) / ((1 : Rat) - (q11EdgeS005G019082F01LogY ^ 2))) = N3.frac (80773206650431402989118891305292104882674154312542152074712502835655830648082924380689705318061705432996626077535109852507908711387427118691137) (10385953048919606535958323889352654197040099092636037574416396645439640297389149487877039453476391218893570885680137070946369930554000810142868728475832811520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (10385953048919606535958323889352654197040099092636037574416396645439640297389149487877039453476391218893570885680137070946369930554000810142868728475832811520 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5192976524459803267979161944676327098520049546318018787208198322719820148694574743938519726738195609446785442840068535473184965277000405071434364237916405760 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (80773206650431402989118891305292104882674154312542152074712502835655830648082924380689705318061705432996626077535109852507908711387427118691137 : Int) * (5192976524459803267979161944676327098520049546318018787208198322719820148694574743938519726738195609446785442840068535473184965277000405071434364237916405760 : Int) = (80773206650431402989118891305292104882674154312542152074712502835655830648082924380689705318061705432996626077535109852507908711387427118691137 : Int) * 1 * 10385953048919606535958323889352654197040099092636037574416396645439640297389149487877039453476391218893570885680137070946369930554000810142868728475832811520 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogP6) / ((1 : Rat) - (q11EdgeS005G019082F01LogY ^ 2)))) = N3.frac (80773206650431402989118891305292104882674154312542152074712502835655830648082924380689705318061705432996626077535109852507908711387427118691137) (5192976524459803267979161944676327098520049546318018787208198322719820148694574743938519726738195609446785442840068535473184965277000405071434364237916405760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G019082F01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G019082F01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G019082F01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G019082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1296253460611 : Int) * 549755813888 - (648126730305 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G019082F01LogUp - q11EdgeS005G019082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1296253460610 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (648126730305 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1296253460610 : Int) = (1 : Int) * 1099511627776 * (648126730305 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G019082F01LogUp - q11EdgeS005G019082F01LogDown) / q11EdgeS005G019082F01LogDown) = N3.frac (1) (1296253460610) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (25249910236003798829155330301516952272950414093204253273182314919891257596791006071056181400134664006955192049022823594650564738760402505 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (5192976524459803267979161944676327098520049546318018787208198322719820148694574743938519726738195609446785442840068535473184965277000405071434364237916405760 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (399859192383404851634395469740077186586043815066487446615031270849426151449482255283266018958841061927402479098685277231435242326329031190500446046319563243520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((4156439329653170371848580050891695166331392859149930841663157556722451109335237378065445350405492967275845231801496935291548351236867288 : Int) * 5192976524459803267979161944676327098520049546318018787208198322719820148694574743938519726738195609446785442840068535473184965277000405071434364237916405760 - (80773206650431402989118891305292104882674154312542152074712502835655830648082924380689705318061705432996626077535109852507908711387427118691137 : Int) * 25249910236003798829155330301516952272950414093204253273182314919891257596791006071056181400134664006955192049022823594650564738760402505) * (399859192383404851634395469740077186586043815066487446615031270849426151449482255283266018958841061927402479098685277231435242326329031190500446046319563243520 : Int) = (65821638889462318234640879331029682276567696795482284446835586997769979213087774242455703075280180297085009388136778894368657079378066568954217442995240441203 : Int) * 25249910236003798829155330301516952272950414093204253273182314919891257596791006071056181400134664006955192049022823594650564738760402505 * 5192976524459803267979161944676327098520049546318018787208198322719820148694574743938519726738195609446785442840068535473184965277000405071434364237916405760 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogP6) / ((1 : Rat) - (q11EdgeS005G019082F01LogY ^ 2))))) = N3.frac (65821638889462318234640879331029682276567696795482284446835586997769979213087774242455703075280180297085009388136778894368657079378066568954217442995240441203) (399859192383404851634395469740077186586043815066487446615031270849426151449482255283266018958841061927402479098685277231435242326329031190500446046319563243520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G019082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (399859192383404851634395469740077186586043815066487446615031270849426151449482255283266018958841061927402479098685277231435242326329031190500446046319563243520 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (38133544195499882853927180265433996828655606753014321004393698773329367775867677238775827308544260208835838231915023539680027229912665480661434750205952000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((65821638889462318234640879331029682276567696795482284446835586997769979213087774242455703075280180297085009388136778894368657079378066568954217442995240441203 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 399859192383404851634395469740077186586043815066487446615031270849426151449482255283266018958841061927402479098685277231435242326329031190500446046319563243520) * (38133544195499882853927180265433996828655606753014321004393698773329367775867677238775827308544260208835838231915023539680027229912665480661434750205952000000000000000000000 : Int) = (59141557935002325063395959828381581395356088061505045751829281658588578289207092975833060884061180545798672564505628703628173246013464525169223774521024893600838361368771843 : Int) * 399859192383404851634395469740077186586043815066487446615031270849426151449482255283266018958841061927402479098685277231435242326329031190500446046319563243520 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogP6) / ((1 : Rat) - (q11EdgeS005G019082F01LogY ^ 2))))) + ((q11EdgeS005G019082F01LogK : Rat) * L2.lo)) = N3.frac (59141557935002325063395959828381581395356088061505045751829281658588578289207092975833060884061180545798672564505628703628173246013464525169223774521024893600838361368771843) (38133544195499882853927180265433996828655606753014321004393698773329367775867677238775827308544260208835838231915023539680027229912665480661434750205952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (25249910236003798829155330301516952272950414093204253273182314919891257596791006071056181400134664006955192049022823594650564738760402505 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (5192976524459803267979161944676327098520049546318018787208198322719820148694574743938519726738195609446785442840068535473184965277000405071434364237916405760 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (399859192383404851634395469740077186586043815066487446615031270849426151449482255283266018958841061927402479098685277231435242326329031190500446046319563243520 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((4156439329653170371848580050891695166331392859149930841663157556722451109335237378065445350405492967275845231801496935291548351236867288 : Int) * 5192976524459803267979161944676327098520049546318018787208198322719820148694574743938519726738195609446785442840068535473184965277000405071434364237916405760 + (80773206650431402989118891305292104882674154312542152074712502835655830648082924380689705318061705432996626077535109852507908711387427118691137 : Int) * 25249910236003798829155330301516952272950414093204253273182314919891257596791006071056181400134664006955192049022823594650564738760402505) * (399859192383404851634395469740077186586043815066487446615031270849426151449482255283266018958841061927402479098685277231435242326329031190500446046319563243520 : Int) = (65821638889474757308465045767090006585828711779634216266599718489189484938524465240375507845634806511703990890773460374784597486295352786895771106771518876301 : Int) * 25249910236003798829155330301516952272950414093204253273182314919891257596791006071056181400134664006955192049022823594650564738760402505 * 5192976524459803267979161944676327098520049546318018787208198322719820148694574743938519726738195609446785442840068535473184965277000405071434364237916405760 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogP6) / ((1 : Rat) - (q11EdgeS005G019082F01LogY ^ 2))))) = N3.frac (65821638889474757308465045767090006585828711779634216266599718489189484938524465240375507845634806511703990890773460374784597486295352786895771106771518876301) (399859192383404851634395469740077186586043815066487446615031270849426151449482255283266018958841061927402479098685277231435242326329031190500446046319563243520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (399859192383404851634395469740077186586043815066487446615031270849426151449482255283266018958841061927402479098685277231435242326329031190500446046319563243520 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1296253460610 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (399859192383404851634395469740077186586043815066487446615031270849426151449482255283266018958841061927402479098685277231435242326329031190500446046319563243520 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((65821638889474757308465045767090006585828711779634216266599718489189484938524465240375507845634806511703990890773460374784597486295352786895771106771518876301 : Int) * 1296253460610 + (1 : Int) * 399859192383404851634395469740077186586043815066487446615031270849426151449482255283266018958841061927402479098685277231435242326329031190500446046319563243520) * (399859192383404851634395469740077186586043815066487446615031270849426151449482255283266018958841061927402479098685277231435242326329031190500446046319563243520 : Int) = (65821638889783230307407117113445164587461687791586329742752521372478854528359859547943945678515514070935199770861128616954772792525685476249461310757357742733 : Int) * 399859192383404851634395469740077186586043815066487446615031270849426151449482255283266018958841061927402479098685277231435242326329031190500446046319563243520 * 1296253460610 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogP6) / ((1 : Rat) - (q11EdgeS005G019082F01LogY ^ 2))))) + ((q11EdgeS005G019082F01LogUp - q11EdgeS005G019082F01LogDown) / q11EdgeS005G019082F01LogDown)) = N3.frac (65821638889783230307407117113445164587461687791586329742752521372478854528359859547943945678515514070935199770861128616954772792525685476249461310757357742733) (399859192383404851634395469740077186586043815066487446615031270849426151449482255283266018958841061927402479098685277231435242326329031190500446046319563243520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G019082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (399859192383404851634395469740077186586043815066487446615031270849426151449482255283266018958841061927402479098685277231435242326329031190500446046319563243520 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (38133544195499882853927180265433996828655606753014321004393698773329367775867677238775827308544260208835838231915023539680027229912665480661434750205952000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((65821638889783230307407117113445164587461687791586329742752521372478854528359859547943945678515514070935199770861128616954772792525685476249461310757357742733 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 399859192383404851634395469740077186586043815066487446615031270849426151449482255283266018958841061927402479098685277231435242326329031190500446046319563243520) * (38133544195499882853927180265433996828655606753014321004393698773329367775867677238775827308544260208835838231915023539680027229912665480661434750205952000000000000000000000 : Int) = (59141557935032929623634412374232553763039764012087950535944979710502969826730567463823163166216627388413487553656823452167231995340646289939551757653842673514836096591839997 : Int) * 399859192383404851634395469740077186586043815066487446615031270849426151449482255283266018958841061927402479098685277231435242326329031190500446046319563243520 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogP6) / ((1 : Rat) - (q11EdgeS005G019082F01LogY ^ 2))))) + ((q11EdgeS005G019082F01LogUp - q11EdgeS005G019082F01LogDown) / q11EdgeS005G019082F01LogDown)) + ((q11EdgeS005G019082F01LogK : Rat) * L2.hi)) = N3.frac (59141557935032929623634412374232553763039764012087950535944979710502969826730567463823163166216627388413487553656823452167231995340646289939551757653842673514836096591839997) (38133544195499882853927180265433996828655606753014321004393698773329367775867677238775827308544260208835838231915023539680027229912665480661434750205952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (38133544195499882853927180265433996828655606753014321004393698773329367775867677238775827308544260208835838231915023539680027229912665480661434750205952000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1705239625798 : Int) * 38133544195499882853927180265433996828655606753014321004393698773329367775867677238775827308544260208835838231915023539680027229912665480661434750205952000000000000000000000 ≤ (59141557935002325063395959828381581395356088061505045751829281658588578289207092975833060884061180545798672564505628703628173246013464525169223774521024893600838361368771843 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (59141557935002325063395959828381581395356088061505045751829281658588578289207092975833060884061180545798672564505628703628173246013464525169223774521024893600838361368771843 : Int) * 1099511627776 < ((1705239625798 : Int)+1) * 38133544195499882853927180265433996828655606753014321004393698773329367775867677238775827308544260208835838231915023539680027229912665480661434750205952000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogP6) / ((1 : Rat) - (q11EdgeS005G019082F01LogY ^ 2))))) + ((q11EdgeS005G019082F01LogK : Rat) * L2.lo))) = N3.frac (1705239625798) 1099511627776 := root129_rdn_cert (1705239625798 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (38133544195499882853927180265433996828655606753014321004393698773329367775867677238775827308544260208835838231915023539680027229912665480661434750205952000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1705239625800 : Int)-1) * 38133544195499882853927180265433996828655606753014321004393698773329367775867677238775827308544260208835838231915023539680027229912665480661434750205952000000000000000000000 < (59141557935032929623634412374232553763039764012087950535944979710502969826730567463823163166216627388413487553656823452167231995340646289939551757653842673514836096591839997 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (59141557935032929623634412374232553763039764012087950535944979710502969826730567463823163166216627388413487553656823452167231995340646289939551757653842673514836096591839997 : Int) * 1099511627776 ≤ (1705239625800 : Int) * 38133544195499882853927180265433996828655606753014321004393698773329367775867677238775827308544260208835838231915023539680027229912665480661434750205952000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogP6) / ((1 : Rat) - (q11EdgeS005G019082F01LogY ^ 2))))) + ((q11EdgeS005G019082F01LogUp - q11EdgeS005G019082F01LogDown) / q11EdgeS005G019082F01LogDown)) + ((q11EdgeS005G019082F01LogK : Rat) * L2.hi))) = N3.frac (1705239625800) 1099511627776 := root129_rup_cert (1705239625800 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G019082F01LogPositive.lo = N3.frac (852619812899) (549755813888) := by simp only [q11EdgeS005G019082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G019082F01LogPositive.hi = N3.frac (213154953225) (137438953472) := by simp only [q11EdgeS005G019082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1705239625798 : Int) * 549755813888 = (852619812899 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogP6) / ((1 : Rat) - (q11EdgeS005G019082F01LogY ^ 2))))) + ((q11EdgeS005G019082F01LogK : Rat) * L2.lo))) = q11EdgeS005G019082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1705239625800 : Int) * 137438953472 = (213154953225 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082F01LogY * q11EdgeS005G019082F01LogP6) / ((1 : Rat) - (q11EdgeS005G019082F01LogY ^ 2))))) + ((q11EdgeS005G019082F01LogUp - q11EdgeS005G019082F01LogDown) / q11EdgeS005G019082F01LogDown)) + ((q11EdgeS005G019082F01LogK : Rat) * L2.hi))) = q11EdgeS005G019082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G019082F01LogValue : QI := ⟨((852619812899 : Rat) / 549755813888), ((213154953225 : Rat) / 137438953472)⟩
theorem q11EdgeS005G019082F01LogValue_exact : logI q11EdgeS005G019082F01LogArgument = q11EdgeS005G019082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G019082F01LogArgument q11EdgeS005G019082F01LogK q11EdgeS005G019082F01LogPositive q11EdgeS005G019082F01LogValue q11EdgeS005G019082F01LogK_exact q11EdgeS005G019082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F01LogArgument = N3.frac (532451180262036296871534168918668976563641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 112909296235436908513360843341366025000000 < (532451180262036296871534168918668976563641 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G019082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082F01LogPositive.lo = N3.frac (852619812899) (549755813888) := by simp only [q11EdgeS005G019082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G019082F01LogPositive.hi = N3.frac (213154953225) (137438953472) := by simp only [q11EdgeS005G019082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G019082F01LogValue.lo = N3.frac (852619812899) (549755813888) := by simp only [q11EdgeS005G019082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G019082F01LogValue.hi = N3.frac (213154953225) (137438953472) := by simp only [q11EdgeS005G019082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (852619812899 : Int) * 549755813888 = (852619812899 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082F01LogPositive.lo = q11EdgeS005G019082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (213154953225 : Int) * 137438953472 = (213154953225 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G019082F01LogPositive.hi = q11EdgeS005G019082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G019082F01AtanMagnitude : Rat := ((653293881443739396629 : Rat) / 325051203243750000000)
def q11EdgeS005G019082F01AtanReduced : Rat := ((325051203243750000000 : Rat) / 653293881443739396629)
def q11EdgeS005G019082F01AtanRatio : Rat := ((-3191474956239396629 : Rat) / 1631638966131228793258)
def q11EdgeS005G019082F01AtanDown : Rat := ((-2150637425 : Rat) / 1099511627776)
def q11EdgeS005G019082F01AtanUp : Rat := ((-134414839 : Rat) / 68719476736)
def q11EdgeS005G019082F01AtanIndex : Nat := 2
theorem q11EdgeS005G019082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G019082F01AtanArgument = q11EdgeS005G019082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G019082F01AtanArgument = N3.frac (653293881443739396629) (325051203243750000000) := by simp only [q11EdgeS005G019082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 325051203243750000000 ≤ (653293881443739396629 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G019082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082F01AtanMagnitude = N3.frac (653293881443739396629) (325051203243750000000) := by simp only [q11EdgeS005G019082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (653293881443739396629 : Int) * 325051203243750000000 = (653293881443739396629 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082F01AtanArgument = q11EdgeS005G019082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G019082F01AtanMagnitude = q11EdgeS005G019082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G019082F01AtanMagnitude = N3.frac (653293881443739396629) (325051203243750000000) := by simp only [q11EdgeS005G019082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 325051203243750000000 < (653293881443739396629 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G019082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (653293881443739396629 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (653293881443739396629 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 325051203243750000000 * (653293881443739396629 : Int) = (325051203243750000000 : Int) * 1 * (653293881443739396629 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G019082F01AtanMagnitude) = N3.frac (325051203243750000000) (653293881443739396629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G019082F01AtanReduced = N3.frac (325051203243750000000) (653293881443739396629) := by simp only [q11EdgeS005G019082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (653293881443739396629 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (653293881443739396629 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (325051203243750000000 : Int) * 653293881443739396629 = (325051203243750000000 : Int) * 653293881443739396629 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G019082F01AtanMagnitude) = q11EdgeS005G019082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G019082F01AtanIndex_exact : atIdx q11EdgeS005G019082F01AtanReduced = q11EdgeS005G019082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G019082F01AtanReduced = N3.frac (325051203243750000000) (653293881443739396629) := by simp only [q11EdgeS005G019082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (653293881443739396629 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 653293881443739396629 ≤ (325051203243750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (653293881443739396629 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 653293881443739396629 ≤ (325051203243750000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (653293881443739396629 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (325051203243750000000 : Int) * 8 < (5 : Int) * 653293881443739396629 := by decide +kernel
  have hBridge37 : q11EdgeS005G019082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G019082F01AtanIndex]
theorem q11EdgeS005G019082F01AtanRatio_exact : (q11EdgeS005G019082F01AtanReduced - (q11EdgeS005G019082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G019082F01AtanReduced * ((q11EdgeS005G019082F01AtanIndex : Rat) / 4)) = q11EdgeS005G019082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G019082F01AtanReduced = N3.frac (325051203243750000000) (653293881443739396629) := by simp only [q11EdgeS005G019082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G019082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G019082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G019082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G019082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (653293881443739396629 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1306587762887478793258 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((325051203243750000000 : Int) * 2 - (1 : Int) * 653293881443739396629) * (1306587762887478793258 : Int) = (-3191474956239396629 : Int) * 653293881443739396629 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G019082F01AtanReduced - ((q11EdgeS005G019082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3191474956239396629) (1306587762887478793258) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (653293881443739396629 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (653293881443739396629 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (325051203243750000000 : Int) * (1 : Int) * (653293881443739396629 : Int) = (162525601621875000000 : Int) * 653293881443739396629 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082F01AtanReduced * ((q11EdgeS005G019082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (162525601621875000000) (653293881443739396629) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (653293881443739396629 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (653293881443739396629 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 653293881443739396629 + (162525601621875000000 : Int) * 1) * (653293881443739396629 : Int) = (815819483065614396629 : Int) * 1 * 653293881443739396629 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G019082F01AtanReduced * ((q11EdgeS005G019082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (815819483065614396629) (653293881443739396629) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1306587762887478793258 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (653293881443739396629 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1631638966131228793258 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (815819483065614396629 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-3191474956239396629 : Int) * 653293881443739396629 * (1631638966131228793258 : Int) = (-3191474956239396629 : Int) * 1306587762887478793258 * (815819483065614396629 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G019082F01AtanReduced - ((q11EdgeS005G019082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082F01AtanReduced * ((q11EdgeS005G019082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3191474956239396629) (1631638966131228793258) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G019082F01AtanRatio = N3.frac (-3191474956239396629) (1631638966131228793258) := by simp only [q11EdgeS005G019082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1631638966131228793258 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1631638966131228793258 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-3191474956239396629 : Int) * 1631638966131228793258 = (-3191474956239396629 : Int) * 1631638966131228793258 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G019082F01AtanReduced - ((q11EdgeS005G019082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082F01AtanReduced * ((q11EdgeS005G019082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G019082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G019082F01AtanDown_exact : rdn q11EdgeS005G019082F01AtanRatio = q11EdgeS005G019082F01AtanDown := by
  have hBridge1 : q11EdgeS005G019082F01AtanRatio = N3.frac (-3191474956239396629) (1631638966131228793258) := by simp only [q11EdgeS005G019082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1631638966131228793258 : Nat) := by decide +kernel
  have hInt3 : (-2150637425 : Int) * 1631638966131228793258 ≤ (-3191474956239396629 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3191474956239396629 : Int) * 1099511627776 < ((-2150637425 : Int)+1) * 1631638966131228793258 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G019082F01AtanRatio) = N3.frac (-2150637425) 1099511627776 := root129_rdn_cert (-2150637425 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082F01AtanDown = N3.frac (-2150637425) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-2150637425 : Int) * 1099511627776 = (-2150637425 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G019082F01AtanRatio) = q11EdgeS005G019082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G019082F01AtanUp_exact : rup q11EdgeS005G019082F01AtanRatio = q11EdgeS005G019082F01AtanUp := by
  have hBridge1 : q11EdgeS005G019082F01AtanRatio = N3.frac (-3191474956239396629) (1631638966131228793258) := by simp only [q11EdgeS005G019082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1631638966131228793258 : Nat) := by decide +kernel
  have hInt3 : ((-2150637424 : Int)-1) * 1631638966131228793258 < (-3191474956239396629 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3191474956239396629 : Int) * 1099511627776 ≤ (-2150637424 : Int) * 1631638966131228793258 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G019082F01AtanRatio) = N3.frac (-2150637424) 1099511627776 := root129_rup_cert (-2150637424 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082F01AtanUp = N3.frac (-134414839) (68719476736) := by simp only [q11EdgeS005G019082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-2150637424 : Int) * 68719476736 = (-134414839 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G019082F01AtanRatio) = q11EdgeS005G019082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G019082F01AtanH0 : Rat := ((1789496883365239685480957376181274415887527953487463309762301209343186567642584514914813574236919319752189533979195164860193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G019082F01AtanH1 : Rat := ((493411872648586793190467342751796833011646205914284548651369647814507326102168509880499795139594431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G019082F01AtanH2 : Rat := ((1224421669801475029303547374400556488728048475303333668071006942897788657893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G019082F01AtanH3 : Rat := ((144688231545934518697361394981685775337286706383999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G019082F01AtanH4 : Rat := ((13298142388588916626092311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G019082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082F01AtanP1 : Rat := ((4625241333810630625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G019082F01AtanP2 : Rat := ((21392857395990341434748368260187890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G019082F01AtanP3 : Rat := ((98947128276250981034228198302539796545319475519775390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G019082F01AtanP4 : Rat := ((457654347565178652197843855955667056641434020224851962860238427886962890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G019082F01AtanP5 : Rat := ((2116761804956600843475426695114045274570165149153499313138490066083592478002934360504150390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G019082F01AtanP6 : Rat := ((9790534194116866437353304359675083666777244623703984565926773576006258276212699172178536537256300449371337890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G019082F01AtanH6_exact : hsum (-q11EdgeS005G019082F01AtanDown ^ 2) 6 0 = q11EdgeS005G019082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G019082F01AtanDown = N3.frac (-2150637425) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2150637425 : Int) * (-2150637425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4625241333810630625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F01AtanDown ^ 2) = (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) := pow_two q11EdgeS005G019082F01AtanDown
  have hBridge8 : (q11EdgeS005G019082F01AtanDown ^ 2) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F01AtanDown ^ 2)) = N3.frac (-4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G019082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G019082F01AtanH5_exact : hsum (-q11EdgeS005G019082F01AtanDown ^ 2) 5 1 = q11EdgeS005G019082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G019082F01AtanDown = N3.frac (-2150637425) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2150637425 : Int) * (-2150637425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4625241333810630625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F01AtanDown ^ 2) = (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) := pow_two q11EdgeS005G019082F01AtanDown
  have hBridge8 : (q11EdgeS005G019082F01AtanDown ^ 2) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F01AtanDown ^ 2)) = N3.frac (-4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4625241333810630625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F01AtanDown ^ 2)) * q11EdgeS005G019082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082F01AtanDown ^ 2)) * q11EdgeS005G019082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082F01AtanDown ^ 2)) * q11EdgeS005G019082F01AtanH6)) = q11EdgeS005G019082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F01AtanDown ^ 2) 5 0 q11EdgeS005G019082F01AtanH6 q11EdgeS005G019082F01AtanH5 q11EdgeS005G019082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7938171326b37f97 : q11EdgeS005G019082F01AtanH4 = N3.frac (13298142388588916626092311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G019082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F01AtanH4_exact : hsum (-q11EdgeS005G019082F01AtanDown ^ 2) 4 2 = q11EdgeS005G019082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G019082F01AtanDown = N3.frac (-2150637425) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2150637425 : Int) * (-2150637425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4625241333810630625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F01AtanDown ^ 2) = (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) := pow_two q11EdgeS005G019082F01AtanDown
  have hBridge8 : (q11EdgeS005G019082F01AtanDown ^ 2) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F01AtanDown ^ 2)) = N3.frac (-4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F01AtanH4 = N3.frac (13298142388588916626092311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7938171326b37f97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4625241333810630625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4625241333810630625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F01AtanDown ^ 2)) * q11EdgeS005G019082F01AtanH5) = N3.frac (-4625241333810630625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4625241333810630625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298142388588916626092311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082F01AtanDown ^ 2)) * q11EdgeS005G019082F01AtanH5)) = N3.frac (13298142388588916626092311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298142388588916626092311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298142388588916626092311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082F01AtanDown ^ 2)) * q11EdgeS005G019082F01AtanH5)) = q11EdgeS005G019082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F01AtanDown ^ 2) 4 1 q11EdgeS005G019082F01AtanH5 q11EdgeS005G019082F01AtanH4 q11EdgeS005G019082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a519b7de5d5fb8b3 : q11EdgeS005G019082F01AtanH3 = N3.frac (144688231545934518697361394981685775337286706383999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G019082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F01AtanH3_exact : hsum (-q11EdgeS005G019082F01AtanDown ^ 2) 3 3 = q11EdgeS005G019082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G019082F01AtanDown = N3.frac (-2150637425) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2150637425 : Int) * (-2150637425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4625241333810630625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F01AtanDown ^ 2) = (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) := pow_two q11EdgeS005G019082F01AtanDown
  have hBridge8 : (q11EdgeS005G019082F01AtanDown ^ 2) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F01AtanDown ^ 2)) = N3.frac (-4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F01AtanH3 = N3.frac (144688231545934518697361394981685775337286706383999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a519b7de5d5fb8b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F01AtanH4 = N3.frac (13298142388588916626092311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7938171326b37f97
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4625241333810630625 : Int) * (13298142388588916626092311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-61507117838600686200493889463372664373624375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F01AtanDown ^ 2)) * q11EdgeS005G019082F01AtanH4) = N3.frac (-61507117838600686200493889463372664373624375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-61507117838600686200493889463372664373624375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688231545934518697361394981685775337286706383999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082F01AtanDown ^ 2)) * q11EdgeS005G019082F01AtanH4)) = N3.frac (144688231545934518697361394981685775337286706383999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688231545934518697361394981685775337286706383999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688231545934518697361394981685775337286706383999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082F01AtanDown ^ 2)) * q11EdgeS005G019082F01AtanH4)) = q11EdgeS005G019082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F01AtanDown ^ 2) 3 2 q11EdgeS005G019082F01AtanH4 q11EdgeS005G019082F01AtanH3 q11EdgeS005G019082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2ec54822805514e9 : q11EdgeS005G019082F01AtanH2 = N3.frac (1224421669801475029303547374400556488728048475303333668071006942897788657893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G019082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F01AtanH2_exact : hsum (-q11EdgeS005G019082F01AtanDown ^ 2) 2 4 = q11EdgeS005G019082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G019082F01AtanDown = N3.frac (-2150637425) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2150637425 : Int) * (-2150637425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4625241333810630625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F01AtanDown ^ 2) = (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) := pow_two q11EdgeS005G019082F01AtanDown
  have hBridge8 : (q11EdgeS005G019082F01AtanDown ^ 2) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F01AtanDown ^ 2)) = N3.frac (-4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F01AtanH2 = N3.frac (1224421669801475029303547374400556488728048475303333668071006942897788657893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ec54822805514e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F01AtanH3 = N3.frac (144688231545934518697361394981685775337286706383999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a519b7de5d5fb8b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4625241333810630625 : Int) * (144688231545934518697361394981685775337286706383999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-669217989062219535558722857208548079573046294053981453230919599369375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F01AtanDown ^ 2)) * q11EdgeS005G019082F01AtanH3) = N3.frac (-669217989062219535558722857208548079573046294053981453230919599369375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-669217989062219535558722857208548079573046294053981453230919599369375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224421669801475029303547374400556488728048475303333668071006942897788657893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082F01AtanDown ^ 2)) * q11EdgeS005G019082F01AtanH3)) = N3.frac (1224421669801475029303547374400556488728048475303333668071006942897788657893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224421669801475029303547374400556488728048475303333668071006942897788657893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224421669801475029303547374400556488728048475303333668071006942897788657893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082F01AtanDown ^ 2)) * q11EdgeS005G019082F01AtanH3)) = q11EdgeS005G019082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F01AtanDown ^ 2) 2 3 q11EdgeS005G019082F01AtanH3 q11EdgeS005G019082F01AtanH2 q11EdgeS005G019082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_93d0b53ce3ab7c41 : q11EdgeS005G019082F01AtanH1 = N3.frac (493411872648586793190467342751796833011646205914284548651369647814507326102168509880499795139594431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G019082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F01AtanH1_exact : hsum (-q11EdgeS005G019082F01AtanDown ^ 2) 1 5 = q11EdgeS005G019082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G019082F01AtanDown = N3.frac (-2150637425) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2150637425 : Int) * (-2150637425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4625241333810630625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F01AtanDown ^ 2) = (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) := pow_two q11EdgeS005G019082F01AtanDown
  have hBridge8 : (q11EdgeS005G019082F01AtanDown ^ 2) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F01AtanDown ^ 2)) = N3.frac (-4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F01AtanH1 = N3.frac (493411872648586793190467342751796833011646205914284548651369647814507326102168509880499795139594431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_93d0b53ce3ab7c41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F01AtanH2 = N3.frac (1224421669801475029303547374400556488728048475303333668071006942897788657893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ec54822805514e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4625241333810630625 : Int) * (1224421669801475029303547374400556488728048475303333668071006942897788657893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1132649143435842782671373369705461578538750102241206396963592425430553159457174804446942754625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F01AtanDown ^ 2)) * q11EdgeS005G019082F01AtanH2) = N3.frac (-1132649143435842782671373369705461578538750102241206396963592425430553159457174804446942754625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1132649143435842782671373369705461578538750102241206396963592425430553159457174804446942754625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493411872648586793190467342751796833011646205914284548651369647814507326102168509880499795139594431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082F01AtanDown ^ 2)) * q11EdgeS005G019082F01AtanH2)) = N3.frac (493411872648586793190467342751796833011646205914284548651369647814507326102168509880499795139594431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493411872648586793190467342751796833011646205914284548651369647814507326102168509880499795139594431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493411872648586793190467342751796833011646205914284548651369647814507326102168509880499795139594431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082F01AtanDown ^ 2)) * q11EdgeS005G019082F01AtanH2)) = q11EdgeS005G019082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F01AtanDown ^ 2) 1 4 q11EdgeS005G019082F01AtanH2 q11EdgeS005G019082F01AtanH1 q11EdgeS005G019082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4b1f206a5b206152 : q11EdgeS005G019082F01AtanH0 = N3.frac (1789496883365239685480957376181274415887527953487463309762301209343186567642584514914813574236919319752189533979195164860193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G019082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F01AtanH0_exact : hsum (-q11EdgeS005G019082F01AtanDown ^ 2) 0 6 = q11EdgeS005G019082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G019082F01AtanDown = N3.frac (-2150637425) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2150637425 : Int) * (-2150637425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4625241333810630625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F01AtanDown ^ 2) = (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) := pow_two q11EdgeS005G019082F01AtanDown
  have hBridge8 : (q11EdgeS005G019082F01AtanDown ^ 2) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F01AtanDown ^ 2)) = N3.frac (-4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F01AtanH0 = N3.frac (1789496883365239685480957376181274415887527953487463309762301209343186567642584514914813574236919319752189533979195164860193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4b1f206a5b206152
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F01AtanH1 = N3.frac (493411872648586793190467342751796833011646205914284548651369647814507326102168509880499795139594431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_93d0b53ce3ab7c41
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4625241333810630625 : Int) * (493411872648586793190467342751796833011646205914284548651369647814507326102168509880499795139594431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2282148987967150594610016812813022958160943188584629345724739482234415086432963530655586216197432891364197918848049375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F01AtanDown ^ 2)) * q11EdgeS005G019082F01AtanH1) = N3.frac (-2282148987967150594610016812813022958160943188584629345724739482234415086432963530655586216197432891364197918848049375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2282148987967150594610016812813022958160943188584629345724739482234415086432963530655586216197432891364197918848049375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789496883365239685480957376181274415887527953487463309762301209343186567642584514914813574236919319752189533979195164860193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082F01AtanDown ^ 2)) * q11EdgeS005G019082F01AtanH1)) = N3.frac (1789496883365239685480957376181274415887527953487463309762301209343186567642584514914813574236919319752189533979195164860193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789496883365239685480957376181274415887527953487463309762301209343186567642584514914813574236919319752189533979195164860193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789496883365239685480957376181274415887527953487463309762301209343186567642584514914813574236919319752189533979195164860193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082F01AtanDown ^ 2)) * q11EdgeS005G019082F01AtanH1)) = q11EdgeS005G019082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F01AtanDown ^ 2) 0 5 q11EdgeS005G019082F01AtanH1 q11EdgeS005G019082F01AtanH0 q11EdgeS005G019082F01AtanH1_exact hBridge33
theorem q11EdgeS005G019082F01AtanP0_exact : (q11EdgeS005G019082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G019082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G019082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ddc7e87853360f8d : q11EdgeS005G019082F01AtanP1 = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G019082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F01AtanP1_exact : (q11EdgeS005G019082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G019082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G019082F01AtanP1 = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ddc7e87853360f8d
  have hBridge2 : q11EdgeS005G019082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F01AtanDown = N3.frac (-2150637425) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2150637425 : Int) * (-2150637425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4625241333810630625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F01AtanDown ^ 2) = (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) := pow_two q11EdgeS005G019082F01AtanDown
  have hBridge10 : (q11EdgeS005G019082F01AtanDown ^ 2) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4625241333810630625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4625241333810630625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F01AtanP0 * (q11EdgeS005G019082F01AtanDown ^ 2)) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4625241333810630625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4625241333810630625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F01AtanP0 * (q11EdgeS005G019082F01AtanDown ^ 2)) = q11EdgeS005G019082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F01AtanDown ^ 2) 0 q11EdgeS005G019082F01AtanP0 q11EdgeS005G019082F01AtanP1 q11EdgeS005G019082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_517aebcc21b37f00 : q11EdgeS005G019082F01AtanP2 = N3.frac (21392857395990341434748368260187890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G019082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F01AtanP2_exact : (q11EdgeS005G019082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G019082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G019082F01AtanP2 = N3.frac (21392857395990341434748368260187890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_517aebcc21b37f00
  have hBridge2 : q11EdgeS005G019082F01AtanP1 = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ddc7e87853360f8d
  have hBridge3 : q11EdgeS005G019082F01AtanDown = N3.frac (-2150637425) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2150637425 : Int) * (-2150637425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4625241333810630625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F01AtanDown ^ 2) = (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) := pow_two q11EdgeS005G019082F01AtanDown
  have hBridge10 : (q11EdgeS005G019082F01AtanDown ^ 2) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4625241333810630625 : Int) * (4625241333810630625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (21392857395990341434748368260187890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F01AtanP1 * (q11EdgeS005G019082F01AtanDown ^ 2)) = N3.frac (21392857395990341434748368260187890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21392857395990341434748368260187890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (21392857395990341434748368260187890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F01AtanP1 * (q11EdgeS005G019082F01AtanDown ^ 2)) = q11EdgeS005G019082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F01AtanDown ^ 2) 1 q11EdgeS005G019082F01AtanP1 q11EdgeS005G019082F01AtanP2 q11EdgeS005G019082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5a8a4a68b3fec49c : q11EdgeS005G019082F01AtanP3 = N3.frac (98947128276250981034228198302539796545319475519775390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G019082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F01AtanP3_exact : (q11EdgeS005G019082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G019082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G019082F01AtanP3 = N3.frac (98947128276250981034228198302539796545319475519775390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5a8a4a68b3fec49c
  have hBridge2 : q11EdgeS005G019082F01AtanP2 = N3.frac (21392857395990341434748368260187890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_517aebcc21b37f00
  have hBridge3 : q11EdgeS005G019082F01AtanDown = N3.frac (-2150637425) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2150637425 : Int) * (-2150637425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4625241333810630625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F01AtanDown ^ 2) = (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) := pow_two q11EdgeS005G019082F01AtanDown
  have hBridge10 : (q11EdgeS005G019082F01AtanDown ^ 2) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21392857395990341434748368260187890625 : Int) * (4625241333810630625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (98947128276250981034228198302539796545319475519775390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F01AtanP2 * (q11EdgeS005G019082F01AtanDown ^ 2)) = N3.frac (98947128276250981034228198302539796545319475519775390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98947128276250981034228198302539796545319475519775390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (98947128276250981034228198302539796545319475519775390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F01AtanP2 * (q11EdgeS005G019082F01AtanDown ^ 2)) = q11EdgeS005G019082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F01AtanDown ^ 2) 2 q11EdgeS005G019082F01AtanP2 q11EdgeS005G019082F01AtanP3 q11EdgeS005G019082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_32711c383618b210 : q11EdgeS005G019082F01AtanP4 = N3.frac (457654347565178652197843855955667056641434020224851962860238427886962890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G019082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F01AtanP4_exact : (q11EdgeS005G019082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G019082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G019082F01AtanP4 = N3.frac (457654347565178652197843855955667056641434020224851962860238427886962890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_32711c383618b210
  have hBridge2 : q11EdgeS005G019082F01AtanP3 = N3.frac (98947128276250981034228198302539796545319475519775390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5a8a4a68b3fec49c
  have hBridge3 : q11EdgeS005G019082F01AtanDown = N3.frac (-2150637425) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2150637425 : Int) * (-2150637425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4625241333810630625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F01AtanDown ^ 2) = (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) := pow_two q11EdgeS005G019082F01AtanDown
  have hBridge10 : (q11EdgeS005G019082F01AtanDown ^ 2) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98947128276250981034228198302539796545319475519775390625 : Int) * (4625241333810630625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (457654347565178652197843855955667056641434020224851962860238427886962890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F01AtanP3 * (q11EdgeS005G019082F01AtanDown ^ 2)) = N3.frac (457654347565178652197843855955667056641434020224851962860238427886962890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (457654347565178652197843855955667056641434020224851962860238427886962890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (457654347565178652197843855955667056641434020224851962860238427886962890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F01AtanP3 * (q11EdgeS005G019082F01AtanDown ^ 2)) = q11EdgeS005G019082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F01AtanDown ^ 2) 3 q11EdgeS005G019082F01AtanP3 q11EdgeS005G019082F01AtanP4 q11EdgeS005G019082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ff6987b4451d1b35 : q11EdgeS005G019082F01AtanP5 = N3.frac (2116761804956600843475426695114045274570165149153499313138490066083592478002934360504150390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G019082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F01AtanP5_exact : (q11EdgeS005G019082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G019082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G019082F01AtanP5 = N3.frac (2116761804956600843475426695114045274570165149153499313138490066083592478002934360504150390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff6987b4451d1b35
  have hBridge2 : q11EdgeS005G019082F01AtanP4 = N3.frac (457654347565178652197843855955667056641434020224851962860238427886962890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_32711c383618b210
  have hBridge3 : q11EdgeS005G019082F01AtanDown = N3.frac (-2150637425) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2150637425 : Int) * (-2150637425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4625241333810630625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F01AtanDown ^ 2) = (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) := pow_two q11EdgeS005G019082F01AtanDown
  have hBridge10 : (q11EdgeS005G019082F01AtanDown ^ 2) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (457654347565178652197843855955667056641434020224851962860238427886962890625 : Int) * (4625241333810630625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2116761804956600843475426695114045274570165149153499313138490066083592478002934360504150390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F01AtanP4 * (q11EdgeS005G019082F01AtanDown ^ 2)) = N3.frac (2116761804956600843475426695114045274570165149153499313138490066083592478002934360504150390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2116761804956600843475426695114045274570165149153499313138490066083592478002934360504150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2116761804956600843475426695114045274570165149153499313138490066083592478002934360504150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F01AtanP4 * (q11EdgeS005G019082F01AtanDown ^ 2)) = q11EdgeS005G019082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F01AtanDown ^ 2) 4 q11EdgeS005G019082F01AtanP4 q11EdgeS005G019082F01AtanP5 q11EdgeS005G019082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4a123f7f3be7e848 : q11EdgeS005G019082F01AtanP6 = N3.frac (9790534194116866437353304359675083666777244623703984565926773576006258276212699172178536537256300449371337890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G019082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F01AtanP6_exact : (q11EdgeS005G019082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G019082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G019082F01AtanP6 = N3.frac (9790534194116866437353304359675083666777244623703984565926773576006258276212699172178536537256300449371337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4a123f7f3be7e848
  have hBridge2 : q11EdgeS005G019082F01AtanP5 = N3.frac (2116761804956600843475426695114045274570165149153499313138490066083592478002934360504150390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff6987b4451d1b35
  have hBridge3 : q11EdgeS005G019082F01AtanDown = N3.frac (-2150637425) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2150637425 : Int) * (-2150637425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4625241333810630625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F01AtanDown ^ 2) = (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanDown) := pow_two q11EdgeS005G019082F01AtanDown
  have hBridge10 : (q11EdgeS005G019082F01AtanDown ^ 2) = N3.frac (4625241333810630625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2116761804956600843475426695114045274570165149153499313138490066083592478002934360504150390625 : Int) * (4625241333810630625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9790534194116866437353304359675083666777244623703984565926773576006258276212699172178536537256300449371337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F01AtanP5 * (q11EdgeS005G019082F01AtanDown ^ 2)) = N3.frac (9790534194116866437353304359675083666777244623703984565926773576006258276212699172178536537256300449371337890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9790534194116866437353304359675083666777244623703984565926773576006258276212699172178536537256300449371337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9790534194116866437353304359675083666777244623703984565926773576006258276212699172178536537256300449371337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F01AtanP5 * (q11EdgeS005G019082F01AtanDown ^ 2)) = q11EdgeS005G019082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F01AtanDown ^ 2) 5 q11EdgeS005G019082F01AtanP5 q11EdgeS005G019082F01AtanP6 q11EdgeS005G019082F01AtanP5_exact hBridge19
def q11EdgeS005G019082F01AtanSeries : QI := ⟨((-60484089981633299817624062607461132842209398305595977568410202422961905976425417745339582272815110224673628588767245872043231043605341136891569887811351084325 : Rat) / (9009 * 2 ^ 520)), ((-60484089953509467127827288594944294215540264483719228417911532905478218471723647150998091662315572526819088328509278513770748945857353365225513725914228982491 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G019082F01AtanShifted : QI := ⟨((6807637366241037652982314480379989986602914741824760201198484459840112382925557683769334384349123523160609751809541866375875375575290470655042457633158847654516349877962413463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1361527473250889628290928462241213982627113434087621535335683147692641312675325229537817946690239655897899596442079718928820372483337638322053706385339373531365586461039157781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G019082F01AtanPositive : QI := ⟨((3270747122441209757703665263331865708758773128698763776241873317641882118161615100983903242849737814399435768757490899953225470608608780759367048010383615297331397485390044651 : Rat) / (859165191650390625 * 2 ^ 520)), ((16353735612219459277064379087451749325593890137053965958595097187314509697980281398677216736780288110988425524842721404413784685227704596451366410006010800254012161616815319657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G019082F01AtanValue : QI := ⟨((1219473523573 : Rat) / 1099511627776), ((1219473523575 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bf80a19dfb564eb7 : q11EdgeS005G019082F01AtanSeries.lo = N3.frac (-60484089981633299817624062607461132842209398305595977568410202422961905976425417745339582272815110224673628588767245872043231043605341136891569887811351084325) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba56b7249aaa8c98 : q11EdgeS005G019082F01AtanSeries.hi = N3.frac (-60484089953509467127827288594944294215540264483719228417911532905478218471723647150998091662315572526819088328509278513770748945857353365225513725914228982491) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F01AtanSeries_exact : atser q11EdgeS005G019082F01AtanRatio = q11EdgeS005G019082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G019082F01AtanRatio q11EdgeS005G019082F01AtanDown q11EdgeS005G019082F01AtanUp q11EdgeS005G019082F01AtanH0 q11EdgeS005G019082F01AtanP6 q11EdgeS005G019082F01AtanSeries
    q11EdgeS005G019082F01AtanDown_exact q11EdgeS005G019082F01AtanUp_exact q11EdgeS005G019082F01AtanH0_exact q11EdgeS005G019082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F01AtanDown = N3.frac (-2150637425) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082F01AtanUp = N3.frac (-134414839) (68719476736) := by simp only [q11EdgeS005G019082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082F01AtanH0 = N3.frac (1789496883365239685480957376181274415887527953487463309762301209343186567642584514914813574236919319752189533979195164860193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4b1f206a5b206152
  have hBridge7 : q11EdgeS005G019082F01AtanP6 = N3.frac (9790534194116866437353304359675083666777244623703984565926773576006258276212699172178536537256300449371337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4a123f7f3be7e848
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-2150637425 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-2150637425 : Int) * (1789496883365239685480957376181274415887527953487463309762301209343186567642584514914813574236919319752189533979195164860193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-3848558969286144411690576058045252343002732207503797862289172834936216701129436281501268759651934505764600537468966292927375958523025 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanH0) = N3.frac (-3848558969286144411690576058045252343002732207503797862289172834936216701129436281501268759651934505764600537468966292927375958523025) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G019082F01AtanDown) = N3.frac (2150637425) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2150637425) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2150637425 : Int) * (9790534194116866437353304359675083666777244623703984565926773576006258276212699172178536537256300449371337890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (21055889248609947783898434303332895773777371426117831329104499062060141083039018099953679458753306563462316989898681640625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G019082F01AtanDown) * q11EdgeS005G019082F01AtanP6) = N3.frac (21055889248609947783898434303332895773777371426117831329104499062060141083039018099953679458753306563462316989898681640625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (21055889248609947783898434303332895773777371426117831329104499062060141083039018099953679458753306563462316989898681640625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (21055889248609947783898434303332895773777371426117831329104499062060141083039018099953679458753306563462316989898681640625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G019082F01AtanDown) * q11EdgeS005G019082F01AtanP6) / (13 : Rat)) = N3.frac (21055889248609947783898434303332895773777371426117831329104499062060141083039018099953679458753306563462316989898681640625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-3848558969286144411690576058045252343002732207503797862289172834936216701129436281501268759651934505764600537468966292927375958523025 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (21055889248609947783898434303332895773777371426117831329104499062060141083039018099953679458753306563462316989898681640625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-60484089981633299817624062607461132842209398305595977568410202422961905976425417745339582272815110224673628588767245872043231043605341136891569887811351084325 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanH0) - (((-q11EdgeS005G019082F01AtanDown) * q11EdgeS005G019082F01AtanP6) / (13 : Rat))) = N3.frac (-60484089981633299817624062607461132842209398305595977568410202422961905976425417745339582272815110224673628588767245872043231043605341136891569887811351084325) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-3848558969286144411690576058045252343002732207503797862289172834936216701129436281501268759651934505764600537468966292927375958523025 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (21055889248609947783898434303332895773777371426117831329104499062060141083039018099953679458753306563462316989898681640625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-60484089981633299817624062607461103658746899732208349085180258003568363520988621146025360133979410209318087496688159336243501211522444178120221888238597178075 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanH0) + (((-q11EdgeS005G019082F01AtanDown) * q11EdgeS005G019082F01AtanP6) / (13 : Rat))) = N3.frac (-60484089981633299817624062607461103658746899732208349085180258003568363520988621146025360133979410209318087496688159336243501211522444178120221888238597178075) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-134414839 : Int) * 1099511627776 - (-2150637425 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G019082F01AtanUp - q11EdgeS005G019082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-60484089981633299817624062607461103658746899732208349085180258003568363520988621146025360133979410209318087496688159336243501211522444178120221888238597178075 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-60484089953509467127827288594944294215540264483719228417911532905478218471723647150998091662315572526819088328509278513770748945857353365225513725914228982491 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanH0) + (((-q11EdgeS005G019082F01AtanDown) * q11EdgeS005G019082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G019082F01AtanUp - q11EdgeS005G019082F01AtanDown)) = N3.frac (-60484089953509467127827288594944294215540264483719228417911532905478218471723647150998091662315572526819088328509278513770748945857353365225513725914228982491) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G019082F01AtanSeries.lo = N3.frac (-60484089981633299817624062607461132842209398305595977568410202422961905976425417745339582272815110224673628588767245872043231043605341136891569887811351084325) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf80a19dfb564eb7
  have hBridge53 : q11EdgeS005G019082F01AtanSeries.hi = N3.frac (-60484089953509467127827288594944294215540264483719228417911532905478218471723647150998091662315572526819088328509278513770748945857353365225513725914228982491) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba56b7249aaa8c98
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-60484089981633299817624062607461132842209398305595977568410202422961905976425417745339582272815110224673628588767245872043231043605341136891569887811351084325 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-60484089981633299817624062607461132842209398305595977568410202422961905976425417745339582272815110224673628588767245872043231043605341136891569887811351084325 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanH0) - (((-q11EdgeS005G019082F01AtanDown) * q11EdgeS005G019082F01AtanP6) / (13 : Rat))) = q11EdgeS005G019082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-60484089953509467127827288594944294215540264483719228417911532905478218471723647150998091662315572526819088328509278513770748945857353365225513725914228982491 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-60484089953509467127827288594944294215540264483719228417911532905478218471723647150998091662315572526819088328509278513770748945857353365225513725914228982491 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G019082F01AtanDown * q11EdgeS005G019082F01AtanH0) + (((-q11EdgeS005G019082F01AtanDown) * q11EdgeS005G019082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G019082F01AtanUp - q11EdgeS005G019082F01AtanDown)) = q11EdgeS005G019082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5efabb9233c8e0cd : q11EdgeS005G019082F01AtanShifted.lo = N3.frac (6807637366241037652982314480379989986602914741824760201198484459840112382925557683769334384349123523160609751809541866375875375575290470655042457633158847654516349877962413463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09e6962cd7602d10 : q11EdgeS005G019082F01AtanShifted.hi = N3.frac (1361527473250889628290928462241213982627113434087621535335683147692641312675325229537817946690239655897899596442079718928820372483337638322053706385339373531365586461039157781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F01AtanShifted_exact : atanS q11EdgeS005G019082F01AtanReduced = q11EdgeS005G019082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G019082F01AtanReduced q11EdgeS005G019082F01AtanRatio q11EdgeS005G019082F01AtanIndex q11EdgeS005G019082F01AtanSeries q11EdgeS005G019082F01AtanShifted
    q11EdgeS005G019082F01AtanIndex_exact q11EdgeS005G019082F01AtanRatio_exact q11EdgeS005G019082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082F01AtanSeries.lo = N3.frac (-60484089981633299817624062607461132842209398305595977568410202422961905976425417745339582272815110224673628588767245872043231043605341136891569887811351084325) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf80a19dfb564eb7
  have hBridge9 : q11EdgeS005G019082F01AtanSeries.hi = N3.frac (-60484089953509467127827288594944294215540264483719228417911532905478218471723647150998091662315572526819088328509278513770748945857353365225513725914228982491) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba56b7249aaa8c98
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-60484089981633299817624062607461132842209398305595977568410202422961905976425417745339582272815110224673628588767245872043231043605341136891569887811351084325 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6807637366241037652982314480379989986602914741824760201198484459840112382925557683769334384349123523160609751809541866375875375575290470655042457633158847654516349877962413463 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G019082F01AtanSeries.lo) = N3.frac (6807637366241037652982314480379989986602914741824760201198484459840112382925557683769334384349123523160609751809541866375875375575290470655042457633158847654516349877962413463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-60484089953509467127827288594944294215540264483719228417911532905478218471723647150998091662315572526819088328509278513770748945857353365225513725914228982491 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1361527473250889628290928462241213982627113434087621535335683147692641312675325229537817946690239655897899596442079718928820372483337638322053706385339373531365586461039157781 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G019082F01AtanSeries.hi) = N3.frac (1361527473250889628290928462241213982627113434087621535335683147692641312675325229537817946690239655897899596442079718928820372483337638322053706385339373531365586461039157781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G019082F01AtanShifted.lo = N3.frac (6807637366241037652982314480379989986602914741824760201198484459840112382925557683769334384349123523160609751809541866375875375575290470655042457633158847654516349877962413463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5efabb9233c8e0cd
  have hBridge21 : q11EdgeS005G019082F01AtanShifted.hi = N3.frac (1361527473250889628290928462241213982627113434087621535335683147692641312675325229537817946690239655897899596442079718928820372483337638322053706385339373531365586461039157781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09e6962cd7602d10
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6807637366241037652982314480379989986602914741824760201198484459840112382925557683769334384349123523160609751809541866375875375575290470655042457633158847654516349877962413463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6807637366241037652982314480379989986602914741824760201198484459840112382925557683769334384349123523160609751809541866375875375575290470655042457633158847654516349877962413463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G019082F01AtanSeries.lo) = q11EdgeS005G019082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1361527473250889628290928462241213982627113434087621535335683147692641312675325229537817946690239655897899596442079718928820372483337638322053706385339373531365586461039157781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1361527473250889628290928462241213982627113434087621535335683147692641312675325229537817946690239655897899596442079718928820372483337638322053706385339373531365586461039157781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G019082F01AtanSeries.hi) = q11EdgeS005G019082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G019082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a63f6df1bfa93a18 : q11EdgeS005G019082F01AtanPositive.lo = N3.frac (3270747122441209757703665263331865708758773128698763776241873317641882118161615100983903242849737814399435768757490899953225470608608780759367048010383615297331397485390044651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01b8050057372904 : q11EdgeS005G019082F01AtanPositive.hi = N3.frac (16353735612219459277064379087451749325593890137053965958595097187314509697980281398677216736780288110988425524842721404413784685227704596451366410006010800254012161616815319657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F01AtanPositive_exact : atanP q11EdgeS005G019082F01AtanMagnitude = q11EdgeS005G019082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G019082F01AtanMagnitude q11EdgeS005G019082F01AtanReduced q11EdgeS005G019082F01AtanShifted q11EdgeS005G019082F01AtanPositive
    q11EdgeS005G019082F01AtanReduced_exact q11EdgeS005G019082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F01AtanMagnitude = N3.frac (653293881443739396629) (325051203243750000000) := by simp only [q11EdgeS005G019082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 325051203243750000000 < (653293881443739396629 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G019082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G019082F01AtanShifted.lo = N3.frac (6807637366241037652982314480379989986602914741824760201198484459840112382925557683769334384349123523160609751809541866375875375575290470655042457633158847654516349877962413463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5efabb9233c8e0cd
  have hBridge24 : q11EdgeS005G019082F01AtanShifted.hi = N3.frac (1361527473250889628290928462241213982627113434087621535335683147692641312675325229537817946690239655897899596442079718928820372483337638322053706385339373531365586461039157781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09e6962cd7602d10
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1361527473250889628290928462241213982627113434087621535335683147692641312675325229537817946690239655897899596442079718928820372483337638322053706385339373531365586461039157781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3270747122441209757703665263331865708758773128698763776241873317641882118161615100983903242849737814399435768757490899953225470608608780759367048010383615297331397485390044651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G019082F01AtanShifted.hi) = N3.frac (3270747122441209757703665263331865708758773128698763776241873317641882118161615100983903242849737814399435768757490899953225470608608780759367048010383615297331397485390044651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6807637366241037652982314480379989986602914741824760201198484459840112382925557683769334384349123523160609751809541866375875375575290470655042457633158847654516349877962413463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16353735612219459277064379087451749325593890137053965958595097187314509697980281398677216736780288110988425524842721404413784685227704596451366410006010800254012161616815319657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G019082F01AtanShifted.lo) = N3.frac (16353735612219459277064379087451749325593890137053965958595097187314509697980281398677216736780288110988425524842721404413784685227704596451366410006010800254012161616815319657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G019082F01AtanPositive.lo = N3.frac (3270747122441209757703665263331865708758773128698763776241873317641882118161615100983903242849737814399435768757490899953225470608608780759367048010383615297331397485390044651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a63f6df1bfa93a18
  have hBridge46 : q11EdgeS005G019082F01AtanPositive.hi = N3.frac (16353735612219459277064379087451749325593890137053965958595097187314509697980281398677216736780288110988425524842721404413784685227704596451366410006010800254012161616815319657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01b8050057372904
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3270747122441209757703665263331865708758773128698763776241873317641882118161615100983903242849737814399435768757490899953225470608608780759367048010383615297331397485390044651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3270747122441209757703665263331865708758773128698763776241873317641882118161615100983903242849737814399435768757490899953225470608608780759367048010383615297331397485390044651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G019082F01AtanShifted.hi) = q11EdgeS005G019082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16353735612219459277064379087451749325593890137053965958595097187314509697980281398677216736780288110988425524842721404413784685227704596451366410006010800254012161616815319657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16353735612219459277064379087451749325593890137053965958595097187314509697980281398677216736780288110988425524842721404413784685227704596451366410006010800254012161616815319657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G019082F01AtanShifted.lo) = q11EdgeS005G019082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G019082F01AtanValue_exact : atanI q11EdgeS005G019082F01AtanArgument = q11EdgeS005G019082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G019082F01AtanArgument q11EdgeS005G019082F01AtanMagnitude q11EdgeS005G019082F01AtanPositive q11EdgeS005G019082F01AtanValue
    q11EdgeS005G019082F01AtanMagnitude_exact q11EdgeS005G019082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F01AtanArgument = N3.frac (653293881443739396629) (325051203243750000000) := by simp only [q11EdgeS005G019082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 325051203243750000000 ≤ (653293881443739396629 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G019082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082F01AtanPositive.lo = N3.frac (3270747122441209757703665263331865708758773128698763776241873317641882118161615100983903242849737814399435768757490899953225470608608780759367048010383615297331397485390044651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a63f6df1bfa93a18
  have hBridge10 : q11EdgeS005G019082F01AtanPositive.hi = N3.frac (16353735612219459277064379087451749325593890137053965958595097187314509697980281398677216736780288110988425524842721404413784685227704596451366410006010800254012161616815319657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01b8050057372904
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1219473523573 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3270747122441209757703665263331865708758773128698763776241873317641882118161615100983903242849737814399435768757490899953225470608608780759367048010383615297331397485390044651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 539527857466387100938897705243248407481431247761841657764624768562049626734342764335237227026243121270152589455521821196024008421638208542327380483891474874081172486331826176 rfl
  have hInt13 : (3270747122441209757703665263331865708758773128698763776241873317641882118161615100983903242849737814399435768757490899953225470608608780759367048010383615297331397485390044651 : Int) * 1099511627776 < ((1219473523573 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2409469741187247109755984892628735668750541571518355411080872424955757310446628542159100799150163933907081224274997046776179818000549942059416290021377363525918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS005G019082F01AtanPositive.lo) = N3.frac (1219473523573) 1099511627776 := root129_rdn_cert (1219473523573 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1219473523575 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16353735612219459277064379087451749325593890137053965958595097187314509697980281398677216736780288110988425524842721404413784685227704596451366410006010800254012161616815319657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2697639384605650004789678737331767887234634560761912601654846103937592037917076152648719761672111633098609625911707821536933308824463388057112452575323886205000089241839992831 rfl
  have hInt17 : (16353735612219459277064379087451749325593890137053965958595097187314509697980281398677216736780288110988425524842721404413784685227704596451366410006010800254012161616815319657 : Int) * 1099511627776 ≤ (1219473523575 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12047348608662521048684734252028152493925229535639072742572639863651442647987780379822970369209923642787559442740886518324085823286477364951605899951020305794999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS005G019082F01AtanPositive.hi) = N3.frac (1219473523575) 1099511627776 := root129_rup_cert (1219473523575 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G019082F01AtanValue.lo = N3.frac (1219473523573) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G019082F01AtanValue.hi = N3.frac (1219473523575) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1219473523573 : Int) * 1099511627776 = (1219473523573 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G019082F01AtanPositive.lo) = q11EdgeS005G019082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1219473523575 : Int) * 1099511627776 = (1219473523575 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G019082F01AtanPositive.hi) = q11EdgeS005G019082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G019082F01 : EV := ⟨⟨((699656491317 : Rat) / 1099511627776), ((349828245661 : Rat) / 549755813888)⟩, ⟨((852619812899 : Rat) / 1099511627776), ((213154953225 : Rat) / 274877906944)⟩, ⟨((1219473523573 : Rat) / 1099511627776), ((1219473523575 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G019082F01AtU_exact : edge q11EdgeS005G019082F01U q11EdgeS005G019082Y = q11EdgeS005G019082F01 := by
  refine q11Edge082_exact q11EdgeS005G019082F01U q11EdgeS005G019082Y q11EdgeS005G019082F01LogArgument q11EdgeS005G019082F01AtanArgument q11EdgeS005G019082F01LogValue q11EdgeS005G019082F01AtanValue q11EdgeS005G019082F01
    q11EdgeS005G019082F01LogArgument_exact q11EdgeS005G019082F01AtanArgument_exact q11EdgeS005G019082F01LogValue_exact q11EdgeS005G019082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F01U = N3.frac (653293881443739396629) (336019785482100605000) := by simp only [q11EdgeS005G019082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 336019785482100605000 ≤ (653293881443739396629 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G019082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (67203957096420121 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 67203957096420121 ≤ (65010240648750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G019082F01LogValue.lo = N3.frac (852619812899) (549755813888) := by simp only [q11EdgeS005G019082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G019082F01LogValue.hi = N3.frac (213154953225) (137438953472) := by simp only [q11EdgeS005G019082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (852619812899 : Int) * (1099511627776 : Int) = (852619812899 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F01LogValue.lo) = N3.frac (852619812899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (213154953225 : Int) * (274877906944 : Int) = (213154953225 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F01LogValue.hi) = N3.frac (213154953225) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G019082F01AtanValue.lo = N3.frac (1219473523573) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G019082F01AtanValue.hi = N3.frac (1219473523575) (1099511627776) := by simp only [q11EdgeS005G019082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((852619812899 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-246891814877 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F01LogValue.lo) - (1 : Rat)) = N3.frac (-246891814877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (653293881443739396629 : Int) * (-246891814877 : Int) * (369457661300366769115344404480000 : Int) = (-161292912037684492603158745849633 : Int) * 336019785482100605000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F01LogValue.lo) - (1 : Rat))) = N3.frac (-161292912037684492603158745849633) (369457661300366769115344404480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (65010240648750000 : Int) * (1219473523573 : Int) * (4618220766254584613941805056 : Int) = (4954891702016239746123984375 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G019082Y * q11EdgeS005G019082F01AtanValue.lo) = N3.frac (4954891702016239746123984375) (4618220766254584613941805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-161292912037684492603158745849633 : Int) * 4618220766254584613941805056 + (4954891702016239746123984375 : Int) * 369457661300366769115344404480000) * (369457661300366769115344404480000 : Int) = (235098424123614687086760004150367 : Int) * 369457661300366769115344404480000 * 4618220766254584613941805056 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F01AtanValue.lo)) = N3.frac (235098424123614687086760004150367) (369457661300366769115344404480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((213154953225 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-61722953719 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F01LogValue.hi) - (1 : Rat)) = N3.frac (-61722953719) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (92364415325091692278836101120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (653293881443739396629 : Int) * (-61722953719 : Int) * (92364415325091692278836101120000 : Int) = (-40323228009257799680428751613251 : Int) * 336019785482100605000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F01LogValue.hi) - (1 : Rat))) = N3.frac (-40323228009257799680428751613251) (92364415325091692278836101120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (65010240648750000 : Int) * (1219473523575 : Int) * (4618220766254584613941805056 : Int) = (4954891702024366026205078125 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G019082Y * q11EdgeS005G019082F01AtanValue.hi) = N3.frac (4954891702024366026205078125) (4618220766254584613941805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (92364415325091692278836101120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (92364415325091692278836101120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-40323228009257799680428751613251 : Int) * 4618220766254584613941805056 + (4954891702024366026205078125 : Int) * 92364415325091692278836101120000) * (92364415325091692278836101120000 : Int) = (58774606031229520843672810886749 : Int) * 92364415325091692278836101120000 * 4618220766254584613941805056 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F01AtanValue.hi)) = N3.frac (58774606031229520843672810886749) (92364415325091692278836101120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (369457661300366769115344404480000 : Nat) := by decide +kernel
  have hInt79 : (699656491317 : Int) * 369457661300366769115344404480000 ≤ (235098424123614687086760004150367 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (235098424123614687086760004150367 : Int) * 1099511627776 < ((699656491317 : Int)+1) * 369457661300366769115344404480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F01AtanValue.lo))) = N3.frac (699656491317) 1099511627776 := root129_rdn_cert (699656491317 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (92364415325091692278836101120000 : Nat) := by decide +kernel
  have hInt83 : ((699656491322 : Int)-1) * 92364415325091692278836101120000 < (58774606031229520843672810886749 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (58774606031229520843672810886749 : Int) * 1099511627776 ≤ (699656491322 : Int) * 92364415325091692278836101120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F01AtanValue.hi))) = N3.frac (699656491322) 1099511627776 := root129_rup_cert (699656491322 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G019082F01.g.lo = N3.frac (699656491317) (1099511627776) := by simp only [q11EdgeS005G019082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (699656491317 : Int) * 1099511627776 = (699656491317 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F01AtanValue.lo))) = q11EdgeS005G019082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G019082F01.g.hi = N3.frac (349828245661) (549755813888) := by simp only [q11EdgeS005G019082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (699656491322 : Int) * 549755813888 = (349828245661 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F01AtanValue.hi))) = q11EdgeS005G019082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G019082F01.l.lo = N3.frac (852619812899) (1099511627776) := by simp only [q11EdgeS005G019082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (852619812899 : Int) * 1099511627776 = (852619812899 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F01LogValue.lo) = q11EdgeS005G019082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G019082F01.l.hi = N3.frac (213154953225) (274877906944) := by simp only [q11EdgeS005G019082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (213154953225 : Int) * 274877906944 = (213154953225 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F01LogValue.hi) = q11EdgeS005G019082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G019082F01.a.lo = N3.frac (1219473523573) (1099511627776) := by simp only [q11EdgeS005G019082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1219473523573 : Int) * 1099511627776 = (1219473523573 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G019082F01AtanValue.lo = q11EdgeS005G019082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G019082F01.a.hi = N3.frac (1219473523575) (1099511627776) := by simp only [q11EdgeS005G019082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1219473523575 : Int) * 1099511627776 = (1219473523575 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G019082F01AtanValue.hi = q11EdgeS005G019082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G019082F01_exact : edge (q11EdgeS005G019082X + frequencyEdge 1) q11EdgeS005G019082Y = q11EdgeS005G019082F01 := by
  rw [q11EdgeS005G019082F01U_exact]
  exact q11EdgeS005G019082F01AtU_exact

end Li2Lean.P0.Q11Data
end
