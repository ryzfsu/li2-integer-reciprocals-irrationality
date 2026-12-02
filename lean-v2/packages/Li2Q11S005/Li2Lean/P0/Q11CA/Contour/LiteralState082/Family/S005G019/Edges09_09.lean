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

def q11EdgeS005G019082F00U : Rat := ((317274095961638791629 : Rat) / 336019785482100605000)
def q11EdgeS005G019082F00LogArgument : Rat := ((206321136698484851108632329575683280473641 : Rat) / 112909296235436908513360843341366025000000)
def q11EdgeS005G019082F00AtanArgument : Rat := ((105758031987212930543 : Rat) / 108350401081250000000)
theorem q11EdgeS005G019082F00U_exact : q11EdgeS005G019082X + frequencyEdge 0 = q11EdgeS005G019082F00U := by
  have hBridge1 : q11EdgeS005G019082X = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((149264203220588489129 : Int) * 2 + (1 : Int) * 336019785482100605000) * (336019785482100605000 : Int) = (317274095961638791629 : Int) * 336019785482100605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082X + frequencyEdge 0) = N3.frac (317274095961638791629) (336019785482100605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G019082F00U = N3.frac (317274095961638791629) (336019785482100605000) := by simp only [q11EdgeS005G019082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (317274095961638791629 : Int) * 336019785482100605000 = (317274095961638791629 : Int) * 336019785482100605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G019082X + frequencyEdge 0) = q11EdgeS005G019082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G019082F00LogArgument_exact : q11EdgeS005G019082F00U ^ 2 + q11EdgeS005G019082Y ^ 2 = q11EdgeS005G019082F00LogArgument := by
  have hBridge1 : q11EdgeS005G019082F00U = N3.frac (317274095961638791629) (336019785482100605000) := by simp only [q11EdgeS005G019082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (317274095961638791629 : Int) * (317274095961638791629 : Int) * (112909296235436908513360843341366025000000 : Int) = (100662851968275180586718267075683280473641 : Int) * 336019785482100605000 * 336019785482100605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F00U * q11EdgeS005G019082F00U) = N3.frac (100662851968275180586718267075683280473641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F00U ^ 2) = (q11EdgeS005G019082F00U * q11EdgeS005G019082F00U) := pow_two q11EdgeS005G019082F00U
  have hBridge8 : (q11EdgeS005G019082F00U ^ 2) = N3.frac (100662851968275180586718267075683280473641) (112909296235436908513360843341366025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((100662851968275180586718267075683280473641 : Int) * 4516371849417476340534433733654641 + (4226331389208386820876562500000000 : Int) * 112909296235436908513360843341366025000000) * (112909296235436908513360843341366025000000 : Int) = (206321136698484851108632329575683280473641 : Int) * 112909296235436908513360843341366025000000 * 4516371849417476340534433733654641 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G019082F00U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = N3.frac (206321136698484851108632329575683280473641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082F00LogArgument = N3.frac (206321136698484851108632329575683280473641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (206321136698484851108632329575683280473641 : Int) * 112909296235436908513360843341366025000000 = (206321136698484851108632329575683280473641 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G019082F00U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = q11EdgeS005G019082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G019082F00AtanArgument_exact : q11EdgeS005G019082F00U / q11EdgeS005G019082Y = q11EdgeS005G019082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G019082F00U = N3.frac (317274095961638791629) (336019785482100605000) := by simp only [q11EdgeS005G019082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65010240648750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (317274095961638791629 : Int) * 67203957096420121 * (108350401081250000000 : Int) = (105758031987212930543 : Int) * 336019785482100605000 * (65010240648750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F00U / q11EdgeS005G019082Y) = N3.frac (105758031987212930543) (108350401081250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G019082F00AtanArgument = N3.frac (105758031987212930543) (108350401081250000000) := by simp only [q11EdgeS005G019082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (105758031987212930543 : Int) * 108350401081250000000 = (105758031987212930543 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082F00U / q11EdgeS005G019082Y) = q11EdgeS005G019082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G019082F00LogK : Int := 1
def q11EdgeS005G019082F00LogDown : Rat := ((1004578437823 : Rat) / 1099511627776)
def q11EdgeS005G019082F00LogUp : Rat := ((15696538091 : Rat) / 17179869184)
def q11EdgeS005G019082F00LogY : Rat := ((-94933189953 : Rat) / 2104090065599)
theorem q11EdgeS005G019082F00LogK_exact : logRed q11EdgeS005G019082F00LogArgument = q11EdgeS005G019082F00LogK := by
  have hBridge1 : q11EdgeS005G019082F00LogArgument = N3.frac (206321136698484851108632329575683280473641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (112909296235436908513360843341366025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-30672491678637703043119768435521351408039 : Int) * 206321136698484851108632329575683280473641 + (56048381838422682755514755243498767504327 : Int) * 112909296235436908513360843341366025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G019082F00LogArgument.num = (206321136698484851108632329575683280473641 : Int) ∧ q11EdgeS005G019082F00LogArgument.den = (112909296235436908513360843341366025000000 : Nat) := N3.canonical hInt2 (-30672491678637703043119768435521351408039) (56048381838422682755514755243498767504327) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 206321136698484851108632329575683280473641 := by decide +kernel
  have hInt6 : (206321136698484851108632329575683280473641 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 206321136698484851108632329575683280473641 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 112909296235436908513360843341366025000000 := by decide +kernel
  have hInt9 : (112909296235436908513360843341366025000000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 112909296235436908513360843341366025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (225818592470873817026721686682732050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (206321136698484851108632329575683280473641 : Int) * 1 * (225818592470873817026721686682732050000000 : Int) = (206321136698484851108632329575683280473641 : Int) * 112909296235436908513360843341366025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082F00LogArgument / pow2z (1 : Int)) = N3.frac (206321136698484851108632329575683280473641) (225818592470873817026721686682732050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (225818592470873817026721686682732050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (206321136698484851108632329575683280473641 : Int) * 3 ≤ (4 : Int) * 225818592470873817026721686682732050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G019082F00LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (225818592470873817026721686682732050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 225818592470873817026721686682732050000000 ≤ (206321136698484851108632329575683280473641 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G019082F00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G019082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G019082F00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 206321136698484851108632329575683280473641 : Int) - (Nat.log2 112909296235436908513360843341366025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G019082F00LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G019082F00LogDown_exact : rdn (q11EdgeS005G019082F00LogArgument / pow2z q11EdgeS005G019082F00LogK) = q11EdgeS005G019082F00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082F00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G019082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G019082F00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F00LogArgument = N3.frac (206321136698484851108632329575683280473641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (225818592470873817026721686682732050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (206321136698484851108632329575683280473641 : Int) * 1 * (225818592470873817026721686682732050000000 : Int) = (206321136698484851108632329575683280473641 : Int) * 112909296235436908513360843341366025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F00LogArgument / pow2z q11EdgeS005G019082F00LogK) = N3.frac (206321136698484851108632329575683280473641) (225818592470873817026721686682732050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (225818592470873817026721686682732050000000 : Nat) := by decide +kernel
  have hInt17 : (1004578437823 : Int) * 225818592470873817026721686682732050000000 ≤ (206321136698484851108632329575683280473641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (206321136698484851108632329575683280473641 : Int) * 1099511627776 < ((1004578437823 : Int)+1) * 225818592470873817026721686682732050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G019082F00LogArgument / pow2z q11EdgeS005G019082F00LogK)) = N3.frac (1004578437823) 1099511627776 := root129_rdn_cert (1004578437823 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082F00LogDown = N3.frac (1004578437823) (1099511627776) := by simp only [q11EdgeS005G019082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1004578437823 : Int) * 1099511627776 = (1004578437823 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G019082F00LogArgument / pow2z q11EdgeS005G019082F00LogK)) = q11EdgeS005G019082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082F00LogUp_exact : rup (q11EdgeS005G019082F00LogArgument / pow2z q11EdgeS005G019082F00LogK) = q11EdgeS005G019082F00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082F00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G019082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G019082F00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F00LogArgument = N3.frac (206321136698484851108632329575683280473641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (225818592470873817026721686682732050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (206321136698484851108632329575683280473641 : Int) * 1 * (225818592470873817026721686682732050000000 : Int) = (206321136698484851108632329575683280473641 : Int) * 112909296235436908513360843341366025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F00LogArgument / pow2z q11EdgeS005G019082F00LogK) = N3.frac (206321136698484851108632329575683280473641) (225818592470873817026721686682732050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (225818592470873817026721686682732050000000 : Nat) := by decide +kernel
  have hInt17 : ((1004578437824 : Int)-1) * 225818592470873817026721686682732050000000 < (206321136698484851108632329575683280473641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (206321136698484851108632329575683280473641 : Int) * 1099511627776 ≤ (1004578437824 : Int) * 225818592470873817026721686682732050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G019082F00LogArgument / pow2z q11EdgeS005G019082F00LogK)) = N3.frac (1004578437824) 1099511627776 := root129_rup_cert (1004578437824 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082F00LogUp = N3.frac (15696538091) (17179869184) := by simp only [q11EdgeS005G019082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1004578437824 : Int) * 17179869184 = (15696538091 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G019082F00LogArgument / pow2z q11EdgeS005G019082F00LogK)) = q11EdgeS005G019082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082F00LogY_exact : logCoordinate q11EdgeS005G019082F00LogDown = q11EdgeS005G019082F00LogY := by
  have hBridge1 : q11EdgeS005G019082F00LogDown = N3.frac (1004578437823) (1099511627776) := by simp only [q11EdgeS005G019082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1004578437823 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-94933189953 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082F00LogDown - (1 : Rat)) = N3.frac (-94933189953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1004578437823 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2104090065599 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082F00LogDown + (1 : Rat)) = N3.frac (2104090065599) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-94933189953 : Int) * 1099511627776 * (2104090065599 : Int) = (-94933189953 : Int) * 1099511627776 * (2104090065599 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G019082F00LogDown - (1 : Rat)) / (q11EdgeS005G019082F00LogDown + (1 : Rat))) = N3.frac (-94933189953) (2104090065599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G019082F00LogDown = ((q11EdgeS005G019082F00LogDown - (1 : Rat)) / (q11EdgeS005G019082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G019082F00LogDown = N3.frac (-94933189953) (2104090065599) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G019082F00LogY = N3.frac (-94933189953) (2104090065599) := by simp only [q11EdgeS005G019082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-94933189953 : Int) * 2104090065599 = (-94933189953 : Int) * 2104090065599 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G019082F00LogDown = q11EdgeS005G019082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G019082F00LogH0 : Rat := ((93605399656133084537185892697292644512942089750705463859736916299148315177048503379359190837770726808148749873069000289478036 : Rat) / 93541848554031077193287719502593051028853331082305467162526525740215499356347767825502716894056928718470525446796735679920055)
def q11EdgeS005G019082F00LogH1 : Rat := ((21154764380328863165769104563472048090532269467541049714411976096248296050420755343255607671359432727 : Rat) / 63386759652304854301994712466032108129246188115434739310767903533091289937110463196219600078796608165)
def q11EdgeS005G019082F00LogH2 : Rat := ((955896051684677380082035501143673965810975632456259783156838203324489650336 : Rat) / 4772529754005447212490199732673774985824887191776258462054631393462950352055)
def q11EdgeS005G019082F00LogH3 : Rat := ((215942540508489893335279652492615061230562586585655 : Rat) / 1509204281568984428267710893252811162161995484115277)
def q11EdgeS005G019082F00LogH4 : Rat := ((48780255840668316776796692 : Rat) / 438292305411088008199651299)
def q11EdgeS005G019082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082F00LogP1 : Rat := ((9012310554652380142209 : Rat) / 4427195004152404123228801)
def q11EdgeS005G019082F00LogP2 : Rat := ((81221741533498691798125982997520635063399681 : Rat) / 19600055604792005561918323288997547560545395897601)
def q11EdgeS005G019082F00LogP3 : Rat := ((731995558489597855929530552282756665922279832193605949621785235329 : Rat) / 86773268254644494772549086048614090651361585305022881128266025335690006401)
def q11EdgeS005G019082F00LogP4 : Rat := ((6596971297734466422753279903101865328086049778712703492161564690511689103854389550901761 : Rat) / 384162179710938510921180075551709746237855685548089329156169112321765393558245231492240000477555201)
def q11EdgeS005G019082F00LogP5 : Rat := ((59453954055311141104702712693237558489903355683811805812705972218623451860633685839368583302731768485368530049 : Rat) / 1700760882800565039877958536410782745979151474223735766591391377094827261024504869554594852619216885790373189941758830544001)
def q11EdgeS005G019082F00LogP6 : Rat := ((535817497648498275733186711123322633873230702669496130947320035040017145530589074781124501611980800057574411962735623315139909738241 : Rat) / 7529600083592494044089820491669681844189466198076365623845519405827857953558468255089379355063278478956285637105500176098793181249432447503420972801)
theorem q11EdgeS005G019082F00LogH6_exact : hsum (q11EdgeS005G019082F00LogY ^ 2) 6 0 = q11EdgeS005G019082F00LogH6 := by
  have hBridge1 : q11EdgeS005G019082F00LogY = N3.frac (-94933189953) (2104090065599) := by simp only [q11EdgeS005G019082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-94933189953 : Int) * (-94933189953 : Int) * (4427195004152404123228801 : Int) = (9012310554652380142209 : Int) * 2104090065599 * 2104090065599 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) = N3.frac (9012310554652380142209) (4427195004152404123228801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F00LogY ^ 2) = (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) := pow_two q11EdgeS005G019082F00LogY
  have hBridge8 : (q11EdgeS005G019082F00LogY ^ 2) = N3.frac (9012310554652380142209) (4427195004152404123228801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G019082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G019082F00LogH5_exact : hsum (q11EdgeS005G019082F00LogY ^ 2) 5 1 = q11EdgeS005G019082F00LogH5 := by
  have hBridge1 : q11EdgeS005G019082F00LogY = N3.frac (-94933189953) (2104090065599) := by simp only [q11EdgeS005G019082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-94933189953 : Int) * (-94933189953 : Int) * (4427195004152404123228801 : Int) = (9012310554652380142209 : Int) * 2104090065599 * 2104090065599 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) = N3.frac (9012310554652380142209) (4427195004152404123228801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F00LogY ^ 2) = (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) := pow_two q11EdgeS005G019082F00LogY
  have hBridge8 : (q11EdgeS005G019082F00LogY ^ 2) = N3.frac (9012310554652380142209) (4427195004152404123228801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9012310554652380142209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4427195004152404123228801 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F00LogY ^ 2) * q11EdgeS005G019082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082F00LogY ^ 2) * q11EdgeS005G019082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082F00LogY ^ 2) * q11EdgeS005G019082F00LogH6)) = q11EdgeS005G019082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F00LogY ^ 2) 5 0 q11EdgeS005G019082F00LogH6 q11EdgeS005G019082F00LogH5 q11EdgeS005G019082F00LogH6_exact hBridge32
theorem q11EdgeS005G019082F00LogH4_exact : hsum (q11EdgeS005G019082F00LogY ^ 2) 4 2 = q11EdgeS005G019082F00LogH4 := by
  have hBridge1 : q11EdgeS005G019082F00LogY = N3.frac (-94933189953) (2104090065599) := by simp only [q11EdgeS005G019082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-94933189953 : Int) * (-94933189953 : Int) * (4427195004152404123228801 : Int) = (9012310554652380142209 : Int) * 2104090065599 * 2104090065599 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) = N3.frac (9012310554652380142209) (4427195004152404123228801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F00LogY ^ 2) = (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) := pow_two q11EdgeS005G019082F00LogY
  have hBridge8 : (q11EdgeS005G019082F00LogY ^ 2) = N3.frac (9012310554652380142209) (4427195004152404123228801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F00LogH4 = N3.frac (48780255840668316776796692) (438292305411088008199651299) := by simp only [q11EdgeS005G019082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48699145045676445355516811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9012310554652380142209 : Int) * (1 : Int) * (48699145045676445355516811 : Int) = (9012310554652380142209 : Int) * 4427195004152404123228801 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F00LogY ^ 2) * q11EdgeS005G019082F00LogH5) = N3.frac (9012310554652380142209) (48699145045676445355516811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48699145045676445355516811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (438292305411088008199651299 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48699145045676445355516811 + (9012310554652380142209 : Int) * 9) * (438292305411088008199651299 : Int) = (48780255840668316776796692 : Int) * 9 * 48699145045676445355516811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082F00LogY ^ 2) * q11EdgeS005G019082F00LogH5)) = N3.frac (48780255840668316776796692) (438292305411088008199651299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (438292305411088008199651299 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (438292305411088008199651299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48780255840668316776796692 : Int) * 438292305411088008199651299 = (48780255840668316776796692 : Int) * 438292305411088008199651299 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082F00LogY ^ 2) * q11EdgeS005G019082F00LogH5)) = q11EdgeS005G019082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F00LogY ^ 2) 4 1 q11EdgeS005G019082F00LogH5 q11EdgeS005G019082F00LogH4 q11EdgeS005G019082F00LogH5_exact hBridge32
theorem q11EdgeS005G019082F00LogH3_exact : hsum (q11EdgeS005G019082F00LogY ^ 2) 3 3 = q11EdgeS005G019082F00LogH3 := by
  have hBridge1 : q11EdgeS005G019082F00LogY = N3.frac (-94933189953) (2104090065599) := by simp only [q11EdgeS005G019082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-94933189953 : Int) * (-94933189953 : Int) * (4427195004152404123228801 : Int) = (9012310554652380142209 : Int) * 2104090065599 * 2104090065599 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) = N3.frac (9012310554652380142209) (4427195004152404123228801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F00LogY ^ 2) = (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) := pow_two q11EdgeS005G019082F00LogY
  have hBridge8 : (q11EdgeS005G019082F00LogY ^ 2) = N3.frac (9012310554652380142209) (4427195004152404123228801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F00LogH3 = N3.frac (215942540508489893335279652492615061230562586585655) (1509204281568984428267710893252811162161995484115277) := by simp only [q11EdgeS005G019082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F00LogH4 = N3.frac (48780255840668316776796692) (438292305411088008199651299) := by simp only [q11EdgeS005G019082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (438292305411088008199651299 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (215600611652712061181101556178973023165999354873611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9012310554652380142209 : Int) * (48780255840668316776796692 : Int) * (215600611652712061181101556178973023165999354873611 : Int) = (48846979396833164882585187663148294937604530292 : Int) * 4427195004152404123228801 * 438292305411088008199651299 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F00LogY ^ 2) * q11EdgeS005G019082F00LogH4) = N3.frac (48846979396833164882585187663148294937604530292) (215600611652712061181101556178973023165999354873611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (215600611652712061181101556178973023165999354873611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1509204281568984428267710893252811162161995484115277 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 215600611652712061181101556178973023165999354873611 + (48846979396833164882585187663148294937604530292 : Int) * 7) * (1509204281568984428267710893252811162161995484115277 : Int) = (215942540508489893335279652492615061230562586585655 : Int) * 7 * 215600611652712061181101556178973023165999354873611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082F00LogY ^ 2) * q11EdgeS005G019082F00LogH4)) = N3.frac (215942540508489893335279652492615061230562586585655) (1509204281568984428267710893252811162161995484115277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1509204281568984428267710893252811162161995484115277 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1509204281568984428267710893252811162161995484115277 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (215942540508489893335279652492615061230562586585655 : Int) * 1509204281568984428267710893252811162161995484115277 = (215942540508489893335279652492615061230562586585655 : Int) * 1509204281568984428267710893252811162161995484115277 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082F00LogY ^ 2) * q11EdgeS005G019082F00LogH4)) = q11EdgeS005G019082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F00LogY ^ 2) 3 2 q11EdgeS005G019082F00LogH4 q11EdgeS005G019082F00LogH3 q11EdgeS005G019082F00LogH4_exact hBridge32
theorem q11EdgeS005G019082F00LogH2_exact : hsum (q11EdgeS005G019082F00LogY ^ 2) 2 4 = q11EdgeS005G019082F00LogH2 := by
  have hBridge1 : q11EdgeS005G019082F00LogY = N3.frac (-94933189953) (2104090065599) := by simp only [q11EdgeS005G019082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-94933189953 : Int) * (-94933189953 : Int) * (4427195004152404123228801 : Int) = (9012310554652380142209 : Int) * 2104090065599 * 2104090065599 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) = N3.frac (9012310554652380142209) (4427195004152404123228801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F00LogY ^ 2) = (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) := pow_two q11EdgeS005G019082F00LogY
  have hBridge8 : (q11EdgeS005G019082F00LogY ^ 2) = N3.frac (9012310554652380142209) (4427195004152404123228801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F00LogH2 = N3.frac (955896051684677380082035501143673965810975632456259783156838203324489650336) (4772529754005447212490199732673774985824887191776258462054631393462950352055) := by simp only [q11EdgeS005G019082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F00LogH3 = N3.frac (215942540508489893335279652492615061230562586585655) (1509204281568984428267710893252811162161995484115277) := by simp only [q11EdgeS005G019082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1509204281568984428267710893252811162161995484115277 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (954505950801089442498039946534754997164977438355251692410926278692590070411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9012310554652380142209 : Int) * (215942540508489893335279652492615061230562586585655 : Int) * (954505950801089442498039946534754997164977438355251692410926278692590070411 : Int) = (278020176717587516799110921783793729199638820201618149182384926379915985 : Int) * 4427195004152404123228801 * 1509204281568984428267710893252811162161995484115277 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F00LogY ^ 2) * q11EdgeS005G019082F00LogH3) = N3.frac (278020176717587516799110921783793729199638820201618149182384926379915985) (954505950801089442498039946534754997164977438355251692410926278692590070411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (954505950801089442498039946534754997164977438355251692410926278692590070411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4772529754005447212490199732673774985824887191776258462054631393462950352055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 954505950801089442498039946534754997164977438355251692410926278692590070411 + (278020176717587516799110921783793729199638820201618149182384926379915985 : Int) * 5) * (4772529754005447212490199732673774985824887191776258462054631393462950352055 : Int) = (955896051684677380082035501143673965810975632456259783156838203324489650336 : Int) * 5 * 954505950801089442498039946534754997164977438355251692410926278692590070411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082F00LogY ^ 2) * q11EdgeS005G019082F00LogH3)) = N3.frac (955896051684677380082035501143673965810975632456259783156838203324489650336) (4772529754005447212490199732673774985824887191776258462054631393462950352055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4772529754005447212490199732673774985824887191776258462054631393462950352055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4772529754005447212490199732673774985824887191776258462054631393462950352055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (955896051684677380082035501143673965810975632456259783156838203324489650336 : Int) * 4772529754005447212490199732673774985824887191776258462054631393462950352055 = (955896051684677380082035501143673965810975632456259783156838203324489650336 : Int) * 4772529754005447212490199732673774985824887191776258462054631393462950352055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082F00LogY ^ 2) * q11EdgeS005G019082F00LogH3)) = q11EdgeS005G019082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F00LogY ^ 2) 2 3 q11EdgeS005G019082F00LogH3 q11EdgeS005G019082F00LogH2 q11EdgeS005G019082F00LogH3_exact hBridge32
theorem q11EdgeS005G019082F00LogH1_exact : hsum (q11EdgeS005G019082F00LogY ^ 2) 1 5 = q11EdgeS005G019082F00LogH1 := by
  have hBridge1 : q11EdgeS005G019082F00LogY = N3.frac (-94933189953) (2104090065599) := by simp only [q11EdgeS005G019082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-94933189953 : Int) * (-94933189953 : Int) * (4427195004152404123228801 : Int) = (9012310554652380142209 : Int) * 2104090065599 * 2104090065599 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) = N3.frac (9012310554652380142209) (4427195004152404123228801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F00LogY ^ 2) = (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) := pow_two q11EdgeS005G019082F00LogY
  have hBridge8 : (q11EdgeS005G019082F00LogY ^ 2) = N3.frac (9012310554652380142209) (4427195004152404123228801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F00LogH1 = N3.frac (21154764380328863165769104563472048090532269467541049714411976096248296050420755343255607671359432727) (63386759652304854301994712466032108129246188115434739310767903533091289937110463196219600078796608165) := by simp only [q11EdgeS005G019082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F00LogH2 = N3.frac (955896051684677380082035501143673965810975632456259783156838203324489650336) (4772529754005447212490199732673774985824887191776258462054631393462950352055) := by simp only [q11EdgeS005G019082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4772529754005447212490199732673774985824887191776258462054631393462950352055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21128919884101618100664904155344036043082062705144913103589301177697096645703487732073200026265536055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9012310554652380142209 : Int) * (955896051684677380082035501143673965810975632456259783156838203324489650336 : Int) * (21128919884101618100664904155344036043082062705144913103589301177697096645703487732073200026265536055 : Int) = (8614832075748355034733469376004015816735587465378870274224972850399801572422537060802548364632224 : Int) * 4427195004152404123228801 * 4772529754005447212490199732673774985824887191776258462054631393462950352055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F00LogY ^ 2) * q11EdgeS005G019082F00LogH2) = N3.frac (8614832075748355034733469376004015816735587465378870274224972850399801572422537060802548364632224) (21128919884101618100664904155344036043082062705144913103589301177697096645703487732073200026265536055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21128919884101618100664904155344036043082062705144913103589301177697096645703487732073200026265536055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (63386759652304854301994712466032108129246188115434739310767903533091289937110463196219600078796608165 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 21128919884101618100664904155344036043082062705144913103589301177697096645703487732073200026265536055 + (8614832075748355034733469376004015816735587465378870274224972850399801572422537060802548364632224 : Int) * 3) * (63386759652304854301994712466032108129246188115434739310767903533091289937110463196219600078796608165 : Int) = (21154764380328863165769104563472048090532269467541049714411976096248296050420755343255607671359432727 : Int) * 3 * 21128919884101618100664904155344036043082062705144913103589301177697096645703487732073200026265536055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082F00LogY ^ 2) * q11EdgeS005G019082F00LogH2)) = N3.frac (21154764380328863165769104563472048090532269467541049714411976096248296050420755343255607671359432727) (63386759652304854301994712466032108129246188115434739310767903533091289937110463196219600078796608165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63386759652304854301994712466032108129246188115434739310767903533091289937110463196219600078796608165 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (63386759652304854301994712466032108129246188115434739310767903533091289937110463196219600078796608165 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21154764380328863165769104563472048090532269467541049714411976096248296050420755343255607671359432727 : Int) * 63386759652304854301994712466032108129246188115434739310767903533091289937110463196219600078796608165 = (21154764380328863165769104563472048090532269467541049714411976096248296050420755343255607671359432727 : Int) * 63386759652304854301994712466032108129246188115434739310767903533091289937110463196219600078796608165 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082F00LogY ^ 2) * q11EdgeS005G019082F00LogH2)) = q11EdgeS005G019082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F00LogY ^ 2) 1 4 q11EdgeS005G019082F00LogH2 q11EdgeS005G019082F00LogH1 q11EdgeS005G019082F00LogH2_exact hBridge32
theorem q11EdgeS005G019082F00LogH0_exact : hsum (q11EdgeS005G019082F00LogY ^ 2) 0 6 = q11EdgeS005G019082F00LogH0 := by
  have hBridge1 : q11EdgeS005G019082F00LogY = N3.frac (-94933189953) (2104090065599) := by simp only [q11EdgeS005G019082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-94933189953 : Int) * (-94933189953 : Int) * (4427195004152404123228801 : Int) = (9012310554652380142209 : Int) * 2104090065599 * 2104090065599 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) = N3.frac (9012310554652380142209) (4427195004152404123228801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F00LogY ^ 2) = (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) := pow_two q11EdgeS005G019082F00LogY
  have hBridge8 : (q11EdgeS005G019082F00LogY ^ 2) = N3.frac (9012310554652380142209) (4427195004152404123228801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F00LogH0 = N3.frac (93605399656133084537185892697292644512942089750705463859736916299148315177048503379359190837770726808148749873069000289478036) (93541848554031077193287719502593051028853331082305467162526525740215499356347767825502716894056928718470525446796735679920055) := by simp only [q11EdgeS005G019082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F00LogH1 = N3.frac (21154764380328863165769104563472048090532269467541049714411976096248296050420755343255607671359432727) (63386759652304854301994712466032108129246188115434739310767903533091289937110463196219600078796608165) := by simp only [q11EdgeS005G019082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (63386759652304854301994712466032108129246188115434739310767903533091289937110463196219600078796608165 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (93541848554031077193287719502593051028853331082305467162526525740215499356347767825502716894056928718470525446796735679920055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9012310554652380142209 : Int) * (21154764380328863165769104563472048090532269467541049714411976096248296050420755343255607671359432727 : Int) * (93541848554031077193287719502593051028853331082305467162526525740215499356347767825502716894056928718470525446796735679920055 : Int) = (63551102102007343898173194699593484088758668399996697210390558932815820700735553856473943713798089678224426272264609557981 : Int) * 4427195004152404123228801 * 63386759652304854301994712466032108129246188115434739310767903533091289937110463196219600078796608165 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F00LogY ^ 2) * q11EdgeS005G019082F00LogH1) = N3.frac (63551102102007343898173194699593484088758668399996697210390558932815820700735553856473943713798089678224426272264609557981) (93541848554031077193287719502593051028853331082305467162526525740215499356347767825502716894056928718470525446796735679920055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (93541848554031077193287719502593051028853331082305467162526525740215499356347767825502716894056928718470525446796735679920055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (93541848554031077193287719502593051028853331082305467162526525740215499356347767825502716894056928718470525446796735679920055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 93541848554031077193287719502593051028853331082305467162526525740215499356347767825502716894056928718470525446796735679920055 + (63551102102007343898173194699593484088758668399996697210390558932815820700735553856473943713798089678224426272264609557981 : Int) * 1) * (93541848554031077193287719502593051028853331082305467162526525740215499356347767825502716894056928718470525446796735679920055 : Int) = (93605399656133084537185892697292644512942089750705463859736916299148315177048503379359190837770726808148749873069000289478036 : Int) * 1 * 93541848554031077193287719502593051028853331082305467162526525740215499356347767825502716894056928718470525446796735679920055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082F00LogY ^ 2) * q11EdgeS005G019082F00LogH1)) = N3.frac (93605399656133084537185892697292644512942089750705463859736916299148315177048503379359190837770726808148749873069000289478036) (93541848554031077193287719502593051028853331082305467162526525740215499356347767825502716894056928718470525446796735679920055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93541848554031077193287719502593051028853331082305467162526525740215499356347767825502716894056928718470525446796735679920055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (93541848554031077193287719502593051028853331082305467162526525740215499356347767825502716894056928718470525446796735679920055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (93605399656133084537185892697292644512942089750705463859736916299148315177048503379359190837770726808148749873069000289478036 : Int) * 93541848554031077193287719502593051028853331082305467162526525740215499356347767825502716894056928718470525446796735679920055 = (93605399656133084537185892697292644512942089750705463859736916299148315177048503379359190837770726808148749873069000289478036 : Int) * 93541848554031077193287719502593051028853331082305467162526525740215499356347767825502716894056928718470525446796735679920055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082F00LogY ^ 2) * q11EdgeS005G019082F00LogH1)) = q11EdgeS005G019082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F00LogY ^ 2) 0 5 q11EdgeS005G019082F00LogH1 q11EdgeS005G019082F00LogH0 q11EdgeS005G019082F00LogH1_exact hBridge32
theorem q11EdgeS005G019082F00LogP0_exact : (q11EdgeS005G019082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G019082F00LogP0 := by
  have hBridge1 : q11EdgeS005G019082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G019082F00LogP1_exact : (q11EdgeS005G019082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G019082F00LogP1 := by
  have hBridge1 : q11EdgeS005G019082F00LogP1 = N3.frac (9012310554652380142209) (4427195004152404123228801) := by simp only [q11EdgeS005G019082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F00LogY = N3.frac (-94933189953) (2104090065599) := by simp only [q11EdgeS005G019082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-94933189953 : Int) * (-94933189953 : Int) * (4427195004152404123228801 : Int) = (9012310554652380142209 : Int) * 2104090065599 * 2104090065599 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) = N3.frac (9012310554652380142209) (4427195004152404123228801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F00LogY ^ 2) = (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) := pow_two q11EdgeS005G019082F00LogY
  have hBridge10 : (q11EdgeS005G019082F00LogY ^ 2) = N3.frac (9012310554652380142209) (4427195004152404123228801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (9012310554652380142209 : Int) * (4427195004152404123228801 : Int) = (9012310554652380142209 : Int) * 1 * 4427195004152404123228801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F00LogP0 * (q11EdgeS005G019082F00LogY ^ 2)) = N3.frac (9012310554652380142209) (4427195004152404123228801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9012310554652380142209 : Int) * 4427195004152404123228801 = (9012310554652380142209 : Int) * 4427195004152404123228801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F00LogP0 * (q11EdgeS005G019082F00LogY ^ 2)) = q11EdgeS005G019082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F00LogY ^ 2) 0 q11EdgeS005G019082F00LogP0 q11EdgeS005G019082F00LogP1 q11EdgeS005G019082F00LogP0_exact hBridge19
theorem q11EdgeS005G019082F00LogP2_exact : (q11EdgeS005G019082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G019082F00LogP2 := by
  have hBridge1 : q11EdgeS005G019082F00LogP2 = N3.frac (81221741533498691798125982997520635063399681) (19600055604792005561918323288997547560545395897601) := by simp only [q11EdgeS005G019082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F00LogP1 = N3.frac (9012310554652380142209) (4427195004152404123228801) := by simp only [q11EdgeS005G019082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F00LogY = N3.frac (-94933189953) (2104090065599) := by simp only [q11EdgeS005G019082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-94933189953 : Int) * (-94933189953 : Int) * (4427195004152404123228801 : Int) = (9012310554652380142209 : Int) * 2104090065599 * 2104090065599 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) = N3.frac (9012310554652380142209) (4427195004152404123228801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F00LogY ^ 2) = (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) := pow_two q11EdgeS005G019082F00LogY
  have hBridge10 : (q11EdgeS005G019082F00LogY ^ 2) = N3.frac (9012310554652380142209) (4427195004152404123228801) := hBridge9.trans hBridge8
  have hInt11 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19600055604792005561918323288997547560545395897601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9012310554652380142209 : Int) * (9012310554652380142209 : Int) * (19600055604792005561918323288997547560545395897601 : Int) = (81221741533498691798125982997520635063399681 : Int) * 4427195004152404123228801 * 4427195004152404123228801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F00LogP1 * (q11EdgeS005G019082F00LogY ^ 2)) = N3.frac (81221741533498691798125982997520635063399681) (19600055604792005561918323288997547560545395897601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19600055604792005561918323288997547560545395897601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19600055604792005561918323288997547560545395897601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (81221741533498691798125982997520635063399681 : Int) * 19600055604792005561918323288997547560545395897601 = (81221741533498691798125982997520635063399681 : Int) * 19600055604792005561918323288997547560545395897601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F00LogP1 * (q11EdgeS005G019082F00LogY ^ 2)) = q11EdgeS005G019082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F00LogY ^ 2) 1 q11EdgeS005G019082F00LogP1 q11EdgeS005G019082F00LogP2 q11EdgeS005G019082F00LogP1_exact hBridge19
theorem q11EdgeS005G019082F00LogP3_exact : (q11EdgeS005G019082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G019082F00LogP3 := by
  have hBridge1 : q11EdgeS005G019082F00LogP3 = N3.frac (731995558489597855929530552282756665922279832193605949621785235329) (86773268254644494772549086048614090651361585305022881128266025335690006401) := by simp only [q11EdgeS005G019082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F00LogP2 = N3.frac (81221741533498691798125982997520635063399681) (19600055604792005561918323288997547560545395897601) := by simp only [q11EdgeS005G019082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F00LogY = N3.frac (-94933189953) (2104090065599) := by simp only [q11EdgeS005G019082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-94933189953 : Int) * (-94933189953 : Int) * (4427195004152404123228801 : Int) = (9012310554652380142209 : Int) * 2104090065599 * 2104090065599 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) = N3.frac (9012310554652380142209) (4427195004152404123228801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F00LogY ^ 2) = (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) := pow_two q11EdgeS005G019082F00LogY
  have hBridge10 : (q11EdgeS005G019082F00LogY ^ 2) = N3.frac (9012310554652380142209) (4427195004152404123228801) := hBridge9.trans hBridge8
  have hInt11 : (19600055604792005561918323288997547560545395897601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (86773268254644494772549086048614090651361585305022881128266025335690006401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (81221741533498691798125982997520635063399681 : Int) * (9012310554652380142209 : Int) * (86773268254644494772549086048614090651361585305022881128266025335690006401 : Int) = (731995558489597855929530552282756665922279832193605949621785235329 : Int) * 19600055604792005561918323288997547560545395897601 * 4427195004152404123228801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F00LogP2 * (q11EdgeS005G019082F00LogY ^ 2)) = N3.frac (731995558489597855929530552282756665922279832193605949621785235329) (86773268254644494772549086048614090651361585305022881128266025335690006401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86773268254644494772549086048614090651361585305022881128266025335690006401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (86773268254644494772549086048614090651361585305022881128266025335690006401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (731995558489597855929530552282756665922279832193605949621785235329 : Int) * 86773268254644494772549086048614090651361585305022881128266025335690006401 = (731995558489597855929530552282756665922279832193605949621785235329 : Int) * 86773268254644494772549086048614090651361585305022881128266025335690006401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F00LogP2 * (q11EdgeS005G019082F00LogY ^ 2)) = q11EdgeS005G019082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F00LogY ^ 2) 2 q11EdgeS005G019082F00LogP2 q11EdgeS005G019082F00LogP3 q11EdgeS005G019082F00LogP2_exact hBridge19
theorem q11EdgeS005G019082F00LogP4_exact : (q11EdgeS005G019082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G019082F00LogP4 := by
  have hBridge1 : q11EdgeS005G019082F00LogP4 = N3.frac (6596971297734466422753279903101865328086049778712703492161564690511689103854389550901761) (384162179710938510921180075551709746237855685548089329156169112321765393558245231492240000477555201) := by simp only [q11EdgeS005G019082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F00LogP3 = N3.frac (731995558489597855929530552282756665922279832193605949621785235329) (86773268254644494772549086048614090651361585305022881128266025335690006401) := by simp only [q11EdgeS005G019082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F00LogY = N3.frac (-94933189953) (2104090065599) := by simp only [q11EdgeS005G019082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-94933189953 : Int) * (-94933189953 : Int) * (4427195004152404123228801 : Int) = (9012310554652380142209 : Int) * 2104090065599 * 2104090065599 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) = N3.frac (9012310554652380142209) (4427195004152404123228801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F00LogY ^ 2) = (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) := pow_two q11EdgeS005G019082F00LogY
  have hBridge10 : (q11EdgeS005G019082F00LogY ^ 2) = N3.frac (9012310554652380142209) (4427195004152404123228801) := hBridge9.trans hBridge8
  have hInt11 : (86773268254644494772549086048614090651361585305022881128266025335690006401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (384162179710938510921180075551709746237855685548089329156169112321765393558245231492240000477555201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (731995558489597855929530552282756665922279832193605949621785235329 : Int) * (9012310554652380142209 : Int) * (384162179710938510921180075551709746237855685548089329156169112321765393558245231492240000477555201 : Int) = (6596971297734466422753279903101865328086049778712703492161564690511689103854389550901761 : Int) * 86773268254644494772549086048614090651361585305022881128266025335690006401 * 4427195004152404123228801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F00LogP3 * (q11EdgeS005G019082F00LogY ^ 2)) = N3.frac (6596971297734466422753279903101865328086049778712703492161564690511689103854389550901761) (384162179710938510921180075551709746237855685548089329156169112321765393558245231492240000477555201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (384162179710938510921180075551709746237855685548089329156169112321765393558245231492240000477555201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (384162179710938510921180075551709746237855685548089329156169112321765393558245231492240000477555201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6596971297734466422753279903101865328086049778712703492161564690511689103854389550901761 : Int) * 384162179710938510921180075551709746237855685548089329156169112321765393558245231492240000477555201 = (6596971297734466422753279903101865328086049778712703492161564690511689103854389550901761 : Int) * 384162179710938510921180075551709746237855685548089329156169112321765393558245231492240000477555201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F00LogP3 * (q11EdgeS005G019082F00LogY ^ 2)) = q11EdgeS005G019082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F00LogY ^ 2) 3 q11EdgeS005G019082F00LogP3 q11EdgeS005G019082F00LogP4 q11EdgeS005G019082F00LogP3_exact hBridge19
theorem q11EdgeS005G019082F00LogP5_exact : (q11EdgeS005G019082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G019082F00LogP5 := by
  have hBridge1 : q11EdgeS005G019082F00LogP5 = N3.frac (59453954055311141104702712693237558489903355683811805812705972218623451860633685839368583302731768485368530049) (1700760882800565039877958536410782745979151474223735766591391377094827261024504869554594852619216885790373189941758830544001) := by simp only [q11EdgeS005G019082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F00LogP4 = N3.frac (6596971297734466422753279903101865328086049778712703492161564690511689103854389550901761) (384162179710938510921180075551709746237855685548089329156169112321765393558245231492240000477555201) := by simp only [q11EdgeS005G019082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F00LogY = N3.frac (-94933189953) (2104090065599) := by simp only [q11EdgeS005G019082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-94933189953 : Int) * (-94933189953 : Int) * (4427195004152404123228801 : Int) = (9012310554652380142209 : Int) * 2104090065599 * 2104090065599 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) = N3.frac (9012310554652380142209) (4427195004152404123228801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F00LogY ^ 2) = (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) := pow_two q11EdgeS005G019082F00LogY
  have hBridge10 : (q11EdgeS005G019082F00LogY ^ 2) = N3.frac (9012310554652380142209) (4427195004152404123228801) := hBridge9.trans hBridge8
  have hInt11 : (384162179710938510921180075551709746237855685548089329156169112321765393558245231492240000477555201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1700760882800565039877958536410782745979151474223735766591391377094827261024504869554594852619216885790373189941758830544001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6596971297734466422753279903101865328086049778712703492161564690511689103854389550901761 : Int) * (9012310554652380142209 : Int) * (1700760882800565039877958536410782745979151474223735766591391377094827261024504869554594852619216885790373189941758830544001 : Int) = (59453954055311141104702712693237558489903355683811805812705972218623451860633685839368583302731768485368530049 : Int) * 384162179710938510921180075551709746237855685548089329156169112321765393558245231492240000477555201 * 4427195004152404123228801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F00LogP4 * (q11EdgeS005G019082F00LogY ^ 2)) = N3.frac (59453954055311141104702712693237558489903355683811805812705972218623451860633685839368583302731768485368530049) (1700760882800565039877958536410782745979151474223735766591391377094827261024504869554594852619216885790373189941758830544001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1700760882800565039877958536410782745979151474223735766591391377094827261024504869554594852619216885790373189941758830544001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1700760882800565039877958536410782745979151474223735766591391377094827261024504869554594852619216885790373189941758830544001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (59453954055311141104702712693237558489903355683811805812705972218623451860633685839368583302731768485368530049 : Int) * 1700760882800565039877958536410782745979151474223735766591391377094827261024504869554594852619216885790373189941758830544001 = (59453954055311141104702712693237558489903355683811805812705972218623451860633685839368583302731768485368530049 : Int) * 1700760882800565039877958536410782745979151474223735766591391377094827261024504869554594852619216885790373189941758830544001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F00LogP4 * (q11EdgeS005G019082F00LogY ^ 2)) = q11EdgeS005G019082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F00LogY ^ 2) 4 q11EdgeS005G019082F00LogP4 q11EdgeS005G019082F00LogP5 q11EdgeS005G019082F00LogP4_exact hBridge19
theorem q11EdgeS005G019082F00LogP6_exact : (q11EdgeS005G019082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G019082F00LogP6 := by
  have hBridge1 : q11EdgeS005G019082F00LogP6 = N3.frac (535817497648498275733186711123322633873230702669496130947320035040017145530589074781124501611980800057574411962735623315139909738241) (7529600083592494044089820491669681844189466198076365623845519405827857953558468255089379355063278478956285637105500176098793181249432447503420972801) := by simp only [q11EdgeS005G019082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F00LogP5 = N3.frac (59453954055311141104702712693237558489903355683811805812705972218623451860633685839368583302731768485368530049) (1700760882800565039877958536410782745979151474223735766591391377094827261024504869554594852619216885790373189941758830544001) := by simp only [q11EdgeS005G019082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F00LogY = N3.frac (-94933189953) (2104090065599) := by simp only [q11EdgeS005G019082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-94933189953 : Int) * (-94933189953 : Int) * (4427195004152404123228801 : Int) = (9012310554652380142209 : Int) * 2104090065599 * 2104090065599 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) = N3.frac (9012310554652380142209) (4427195004152404123228801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F00LogY ^ 2) = (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) := pow_two q11EdgeS005G019082F00LogY
  have hBridge10 : (q11EdgeS005G019082F00LogY ^ 2) = N3.frac (9012310554652380142209) (4427195004152404123228801) := hBridge9.trans hBridge8
  have hInt11 : (1700760882800565039877958536410782745979151474223735766591391377094827261024504869554594852619216885790373189941758830544001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7529600083592494044089820491669681844189466198076365623845519405827857953558468255089379355063278478956285637105500176098793181249432447503420972801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (59453954055311141104702712693237558489903355683811805812705972218623451860633685839368583302731768485368530049 : Int) * (9012310554652380142209 : Int) * (7529600083592494044089820491669681844189466198076365623845519405827857953558468255089379355063278478956285637105500176098793181249432447503420972801 : Int) = (535817497648498275733186711123322633873230702669496130947320035040017145530589074781124501611980800057574411962735623315139909738241 : Int) * 1700760882800565039877958536410782745979151474223735766591391377094827261024504869554594852619216885790373189941758830544001 * 4427195004152404123228801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F00LogP5 * (q11EdgeS005G019082F00LogY ^ 2)) = N3.frac (535817497648498275733186711123322633873230702669496130947320035040017145530589074781124501611980800057574411962735623315139909738241) (7529600083592494044089820491669681844189466198076365623845519405827857953558468255089379355063278478956285637105500176098793181249432447503420972801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7529600083592494044089820491669681844189466198076365623845519405827857953558468255089379355063278478956285637105500176098793181249432447503420972801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7529600083592494044089820491669681844189466198076365623845519405827857953558468255089379355063278478956285637105500176098793181249432447503420972801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (535817497648498275733186711123322633873230702669496130947320035040017145530589074781124501611980800057574411962735623315139909738241 : Int) * 7529600083592494044089820491669681844189466198076365623845519405827857953558468255089379355063278478956285637105500176098793181249432447503420972801 = (535817497648498275733186711123322633873230702669496130947320035040017145530589074781124501611980800057574411962735623315139909738241 : Int) * 7529600083592494044089820491669681844189466198076365623845519405827857953558468255089379355063278478956285637105500176098793181249432447503420972801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F00LogP5 * (q11EdgeS005G019082F00LogY ^ 2)) = q11EdgeS005G019082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F00LogY ^ 2) 5 q11EdgeS005G019082F00LogP5 q11EdgeS005G019082F00LogP6 q11EdgeS005G019082F00LogP5_exact hBridge19
def q11EdgeS005G019082F00LogPositive : QI := ⟨((331419777143 : Rat) / 549755813888), ((41427472143 : Rat) / 68719476736)⟩
theorem q11EdgeS005G019082F00LogPositive_exact : logPos q11EdgeS005G019082F00LogArgument q11EdgeS005G019082F00LogK = q11EdgeS005G019082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G019082F00LogArgument q11EdgeS005G019082F00LogK q11EdgeS005G019082F00LogDown q11EdgeS005G019082F00LogUp q11EdgeS005G019082F00LogY q11EdgeS005G019082F00LogH0 q11EdgeS005G019082F00LogP6 q11EdgeS005G019082F00LogPositive
    q11EdgeS005G019082F00LogDown_exact q11EdgeS005G019082F00LogUp_exact q11EdgeS005G019082F00LogY_exact q11EdgeS005G019082F00LogH0_exact q11EdgeS005G019082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F00LogDown = N3.frac (1004578437823) (1099511627776) := by simp only [q11EdgeS005G019082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082F00LogUp = N3.frac (15696538091) (17179869184) := by simp only [q11EdgeS005G019082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082F00LogY = N3.frac (-94933189953) (2104090065599) := by simp only [q11EdgeS005G019082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G019082F00LogH0 = N3.frac (93605399656133084537185892697292644512942089750705463859736916299148315177048503379359190837770726808148749873069000289478036) (93541848554031077193287719502593051028853331082305467162526525740215499356347767825502716894056928718470525446796735679920055) := by simp only [q11EdgeS005G019082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082F00LogP6 = N3.frac (535817497648498275733186711123322633873230702669496130947320035040017145530589074781124501611980800057574411962735623315139909738241) (7529600083592494044089820491669681844189466198076365623845519405827857953558468255089379355063278478956285637105500176098793181249432447503420972801) := by simp only [q11EdgeS005G019082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1004578437823 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G019082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2104090065599 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-94933189953 : Int) * 1 < (0 : Int) * 2104090065599 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G019082F00LogY) = N3.frac (94933189953) (2104090065599) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-94933189953) (2104090065599))
  have hInt18 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (93541848554031077193287719502593051028853331082305467162526525740215499356347767825502716894056928718470525446796735679920055 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (196820474260302972507509390530692124389901559838717776070156777939307592073094317081019233174768968680487114890298542361182052392025687945 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-94933189953 : Int) * (93605399656133084537185892697292644512942089750705463859736916299148315177048503379359190837770726808148749873069000289478036 : Int) * (196820474260302972507509390530692124389901559838717776070156777939307592073094317081019233174768968680487114890298542361182052392025687945 : Int) = (-8886259186182162995816475443503958150376834573192496216351381223633508776822658397207068483218465615140854659979544043556830378809372308 : Int) * 2104090065599 * 93541848554031077193287719502593051028853331082305467162526525740215499356347767825502716894056928718470525446796735679920055 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogH0) = N3.frac (-8886259186182162995816475443503958150376834573192496216351381223633508776822658397207068483218465615140854659979544043556830378809372308) (196820474260302972507509390530692124389901559838717776070156777939307592073094317081019233174768968680487114890298542361182052392025687945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (196820474260302972507509390530692124389901559838717776070156777939307592073094317081019233174768968680487114890298542361182052392025687945 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (196820474260302972507509390530692124389901559838717776070156777939307592073094317081019233174768968680487114890298542361182052392025687945 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-8886259186182162995816475443503958150376834573192496216351381223633508776822658397207068483218465615140854659979544043556830378809372308 : Int) * (196820474260302972507509390530692124389901559838717776070156777939307592073094317081019233174768968680487114890298542361182052392025687945 : Int) = (-17772518372364325991632950887007916300753669146384992432702762447267017553645316794414136966436931230281709319959088087113660757618744616 : Int) * 1 * 196820474260302972507509390530692124389901559838717776070156777939307592073094317081019233174768968680487114890298542361182052392025687945 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogH0)) = N3.frac (-17772518372364325991632950887007916300753669146384992432702762447267017553645316794414136966436931230281709319959088087113660757618744616) (196820474260302972507509390530692124389901559838717776070156777939307592073094317081019233174768968680487114890298542361182052392025687945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7529600083592494044089820491669681844189466198076365623845519405827857953558468255089379355063278478956285637105500176098793181249432447503420972801 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15842956733820366676812967196565395304580073229695293273088627485250565144404491366332971272803289927583135987230693374011415796639852215248992158437768484772799 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (94933189953 : Int) * (535817497648498275733186711123322633873230702669496130947320035040017145530589074781124501611980800057574411962735623315139909738241 : Int) * (15842956733820366676812967196565395304580073229695293273088627485250565144404491366332971272803289927583135987230693374011415796639852215248992158437768484772799 : Int) = (50866864284406017635371584393085725609991682418314940378020494722736563633032257608183014210472627992454624987290656485696032631951707361092673 : Int) * 2104090065599 * 7529600083592494044089820491669681844189466198076365623845519405827857953558468255089379355063278478956285637105500176098793181249432447503420972801 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G019082F00LogY) * q11EdgeS005G019082F00LogP6) = N3.frac (50866864284406017635371584393085725609991682418314940378020494722736563633032257608183014210472627992454624987290656485696032631951707361092673) (15842956733820366676812967196565395304580073229695293273088627485250565144404491366332971272803289927583135987230693374011415796639852215248992158437768484772799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2104090065599 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-94933189953 : Int) * (-94933189953 : Int) * (4427195004152404123228801 : Int) = (9012310554652380142209 : Int) * 2104090065599 * 2104090065599 := by decide +kernel
  have hBridge37 : (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) = N3.frac (9012310554652380142209) (4427195004152404123228801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G019082F00LogY ^ 2) = (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogY) := pow_two q11EdgeS005G019082F00LogY
  have hBridge39 : (q11EdgeS005G019082F00LogY ^ 2) = N3.frac (9012310554652380142209) (4427195004152404123228801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4427195004152404123228801 - (9012310554652380142209 : Int) * 1) * (4427195004152404123228801 : Int) = (4418182693597751743086592 : Int) * 1 * 4427195004152404123228801 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G019082F00LogY ^ 2)) = N3.frac (4418182693597751743086592) (4427195004152404123228801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15842956733820366676812967196565395304580073229695293273088627485250565144404491366332971272803289927583135987230693374011415796639852215248992158437768484772799 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4427195004152404123228801 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (15810705693137679120606520323805000055724098566334489290396344281612130212050934177711983441168418248163789271053868927527269938909159716869234298829602300100608 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4418182693597751743086592 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (50866864284406017635371584393085725609991682418314940378020494722736563633032257608183014210472627992454624987290656485696032631951707361092673 : Int) * 4427195004152404123228801 * (15810705693137679120606520323805000055724098566334489290396344281612130212050934177711983441168418248163789271053868927527269938909159716869234298829602300100608 : Int) = (50866864284406017635371584393085725609991682418314940378020494722736563633032257608183014210472627992454624987290656485696032631951707361092673 : Int) * 15842956733820366676812967196565395304580073229695293273088627485250565144404491366332971272803289927583135987230693374011415796639852215248992158437768484772799 * (4418182693597751743086592 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G019082F00LogY) * q11EdgeS005G019082F00LogP6) / ((1 : Rat) - (q11EdgeS005G019082F00LogY ^ 2))) = N3.frac (50866864284406017635371584393085725609991682418314940378020494722736563633032257608183014210472627992454624987290656485696032631951707361092673) (15810705693137679120606520323805000055724098566334489290396344281612130212050934177711983441168418248163789271053868927527269938909159716869234298829602300100608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (15810705693137679120606520323805000055724098566334489290396344281612130212050934177711983441168418248163789271053868927527269938909159716869234298829602300100608 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (7905352846568839560303260161902500027862049283167244645198172140806065106025467088855991720584209124081894635526934463763634969454579858434617149414801150050304 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (50866864284406017635371584393085725609991682418314940378020494722736563633032257608183014210472627992454624987290656485696032631951707361092673 : Int) * (7905352846568839560303260161902500027862049283167244645198172140806065106025467088855991720584209124081894635526934463763634969454579858434617149414801150050304 : Int) = (50866864284406017635371584393085725609991682418314940378020494722736563633032257608183014210472627992454624987290656485696032631951707361092673 : Int) * 1 * 15810705693137679120606520323805000055724098566334489290396344281612130212050934177711983441168418248163789271053868927527269938909159716869234298829602300100608 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G019082F00LogY) * q11EdgeS005G019082F00LogP6) / ((1 : Rat) - (q11EdgeS005G019082F00LogY ^ 2)))) = N3.frac (50866864284406017635371584393085725609991682418314940378020494722736563633032257608183014210472627992454624987290656485696032631951707361092673) (7905352846568839560303260161902500027862049283167244645198172140806065106025467088855991720584209124081894635526934463763634969454579858434617149414801150050304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G019082F00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G019082F00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G019082F00LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G019082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((15696538091 : Int) * 1099511627776 - (1004578437823 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G019082F00LogUp - q11EdgeS005G019082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1004578437823 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1004578437823 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1004578437823 : Int) = (1 : Int) * 1099511627776 * (1004578437823 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082F00LogUp - q11EdgeS005G019082F00LogDown) / q11EdgeS005G019082F00LogDown) = N3.frac (1) (1004578437823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (196820474260302972507509390530692124389901559838717776070156777939307592073094317081019233174768968680487114890298542361182052392025687945 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (7905352846568839560303260161902500027862049283167244645198172140806065106025467088855991720584209124081894635526934463763634969454579858434617149414801150050304 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (434794406561286175816679308904637501532412710574198455485899467744333580831400689887079544632131501824504204953981395506999923320001892213903943217814063252766720 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-17772518372364325991632950887007916300753669146384992432702762447267017553645316794414136966436931230281709319959088087113660757618744616 : Int) * 7905352846568839560303260161902500027862049283167244645198172140806065106025467088855991720584209124081894635526934463763634969454579858434617149414801150050304 - (50866864284406017635371584393085725609991682418314940378020494722736563633032257608183014210472627992454624987290656485696032631951707361092673 : Int) * 196820474260302972507509390530692124389901559838717776070156777939307592073094317081019233174768968680487114890298542361182052392025687945) * (434794406561286175816679308904637501532412710574198455485899467744333580831400689887079544632131501824504204953981395506999923320001892213903943217814063252766720 : Int) = (-39261116547214077009158547252788942885033292812508740807200095683431279702999380078770804177422493322591862937279427250337122125676621346989185819348698870991351 : Int) * 196820474260302972507509390530692124389901559838717776070156777939307592073094317081019233174768968680487114890298542361182052392025687945 * 7905352846568839560303260161902500027862049283167244645198172140806065106025467088855991720584209124081894635526934463763634969454579858434617149414801150050304 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082F00LogY) * q11EdgeS005G019082F00LogP6) / ((1 : Rat) - (q11EdgeS005G019082F00LogY ^ 2))))) = N3.frac (-39261116547214077009158547252788942885033292812508740807200095683431279702999380078770804177422493322591862937279427250337122125676621346989185819348698870991351) (434794406561286175816679308904637501532412710574198455485899467744333580831400689887079544632131501824504204953981395506999923320001892213903943217814063252766720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G019082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (434794406561286175816679308904637501532412710574198455485899467744333580831400689887079544632131501824504204953981395506999923320001892213903943217814063252766720 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (41465225845459573346774989023650884774438162858409734295453974508698804934635228146274523223126554663134022231481685209941856700897397252455133744985014272000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-39261116547214077009158547252788942885033292812508740807200095683431279702999380078770804177422493322591862937279427250337122125676621346989185819348698870991351 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 434794406561286175816679308904637501532412710574198455485899467744333580831400689887079544632131501824504204953981395506999923320001892213903943217814063252766720) * (41465225845459573346774989023650884774438162858409734295453974508698804934635228146274523223126554663134022231481685209941856700897397252455133744985014272000000000000000000000 : Int) = (24997272537610628265943259751316508151862452054971861481687533573233602655052618172990335467181359573913423238188716306054996656134362553458788171167294642602998966245085765049 : Int) * 434794406561286175816679308904637501532412710574198455485899467744333580831400689887079544632131501824504204953981395506999923320001892213903943217814063252766720 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082F00LogY) * q11EdgeS005G019082F00LogP6) / ((1 : Rat) - (q11EdgeS005G019082F00LogY ^ 2))))) + ((q11EdgeS005G019082F00LogK : Rat) * L2.lo)) = N3.frac (24997272537610628265943259751316508151862452054971861481687533573233602655052618172990335467181359573913423238188716306054996656134362553458788171167294642602998966245085765049) (41465225845459573346774989023650884774438162858409734295453974508698804934635228146274523223126554663134022231481685209941856700897397252455133744985014272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (196820474260302972507509390530692124389901559838717776070156777939307592073094317081019233174768968680487114890298542361182052392025687945 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7905352846568839560303260161902500027862049283167244645198172140806065106025467088855991720584209124081894635526934463763634969454579858434617149414801150050304 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (434794406561286175816679308904637501532412710574198455485899467744333580831400689887079544632131501824504204953981395506999923320001892213903943217814063252766720 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-17772518372364325991632950887007916300753669146384992432702762447267017553645316794414136966436931230281709319959088087113660757618744616 : Int) * 7905352846568839560303260161902500027862049283167244645198172140806065106025467088855991720584209124081894635526934463763634969454579858434617149414801150050304 + (50866864284406017635371584393085725609991682418314940378020494722736563633032257608183014210472627992454624987290656485696032631951707361092673 : Int) * 196820474260302972507509390530692124389901559838717776070156777939307592073094317081019233174768968680487114890298542361182052392025687945) * (434794406561286175816679308904637501532412710574198455485899467744333580831400689887079544632131501824504204953981395506999923320001892213903943217814063252766720 : Int) = (-39261116547214071413803475968127002994159009573078923708115029668787838120744960577748804543874156422460299785290348080328373523704407920425596304660889150797321 : Int) * 196820474260302972507509390530692124389901559838717776070156777939307592073094317081019233174768968680487114890298542361182052392025687945 * 7905352846568839560303260161902500027862049283167244645198172140806065106025467088855991720584209124081894635526934463763634969454579858434617149414801150050304 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082F00LogY) * q11EdgeS005G019082F00LogP6) / ((1 : Rat) - (q11EdgeS005G019082F00LogY ^ 2))))) = N3.frac (-39261116547214071413803475968127002994159009573078923708115029668787838120744960577748804543874156422460299785290348080328373523704407920425596304660889150797321) (434794406561286175816679308904637501532412710574198455485899467744333580831400689887079544632131501824504204953981395506999923320001892213903943217814063252766720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (434794406561286175816679308904637501532412710574198455485899467744333580831400689887079544632131501824504204953981395506999923320001892213903943217814063252766720 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1004578437823 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (434794406561286175816679308904637501532412710574198455485899467744333580831400689887079544632131501824504204953981395506999923320001892213903943217814063252766720 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-39261116547214071413803475968127002994159009573078923708115029668787838120744960577748804543874156422460299785290348080328373523704407920425596304660889150797321 : Int) * 1004578437823 + (1 : Int) * 434794406561286175816679308904637501532412710574198455485899467744333580831400689887079544632131501824504204953981395506999923320001892213903943217814063252766720) * (434794406561286175816679308904637501532412710574198455485899467744333580831400689887079544632131501824504204953981395506999923320001892213903943217814063252766720 : Int) = (-39261116546781258613736295906445676941426995616727235438205689568796708642169825662759518689980303346577992727197117779245121367740121182543530947392062810076681 : Int) * 434794406561286175816679308904637501532412710574198455485899467744333580831400689887079544632131501824504204953981395506999923320001892213903943217814063252766720 * 1004578437823 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082F00LogY) * q11EdgeS005G019082F00LogP6) / ((1 : Rat) - (q11EdgeS005G019082F00LogY ^ 2))))) + ((q11EdgeS005G019082F00LogUp - q11EdgeS005G019082F00LogDown) / q11EdgeS005G019082F00LogDown)) = N3.frac (-39261116546781258613736295906445676941426995616727235438205689568796708642169825662759518689980303346577992727197117779245121367740121182543530947392062810076681) (434794406561286175816679308904637501532412710574198455485899467744333580831400689887079544632131501824504204953981395506999923320001892213903943217814063252766720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G019082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (434794406561286175816679308904637501532412710574198455485899467744333580831400689887079544632131501824504204953981395506999923320001892213903943217814063252766720 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (41465225845459573346774989023650884774438162858409734295453974508698804934635228146274523223126554663134022231481685209941856700897397252455133744985014272000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-39261116546781258613736295906445676941426995616727235438205689568796708642169825662759518689980303346577992727197117779245121367740121182543530947392062810076681 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 434794406561286175816679308904637501532412710574198455485899467744333580831400689887079544632131501824504204953981395506999923320001892213903943217814063252766720) * (41465225845459573346774989023650884774438162858409734295453974508698804934635228146274523223126554663134022231481685209941856700897397252455133744985014272000000000000000000000 : Int) = (24997272537651905044722961532866396011151905228102482711863202177627444352394103566872669133818168986478745137098708616857123060218614106036060089967328016734065664626301248071 : Int) * 434794406561286175816679308904637501532412710574198455485899467744333580831400689887079544632131501824504204953981395506999923320001892213903943217814063252766720 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082F00LogY) * q11EdgeS005G019082F00LogP6) / ((1 : Rat) - (q11EdgeS005G019082F00LogY ^ 2))))) + ((q11EdgeS005G019082F00LogUp - q11EdgeS005G019082F00LogDown) / q11EdgeS005G019082F00LogDown)) + ((q11EdgeS005G019082F00LogK : Rat) * L2.hi)) = N3.frac (24997272537651905044722961532866396011151905228102482711863202177627444352394103566872669133818168986478745137098708616857123060218614106036060089967328016734065664626301248071) (41465225845459573346774989023650884774438162858409734295453974508698804934635228146274523223126554663134022231481685209941856700897397252455133744985014272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (41465225845459573346774989023650884774438162858409734295453974508698804934635228146274523223126554663134022231481685209941856700897397252455133744985014272000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (662839554286 : Int) * 41465225845459573346774989023650884774438162858409734295453974508698804934635228146274523223126554663134022231481685209941856700897397252455133744985014272000000000000000000000 ≤ (24997272537610628265943259751316508151862452054971861481687533573233602655052618172990335467181359573913423238188716306054996656134362553458788171167294642602998966245085765049 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (24997272537610628265943259751316508151862452054971861481687533573233602655052618172990335467181359573913423238188716306054996656134362553458788171167294642602998966245085765049 : Int) * 1099511627776 < ((662839554286 : Int)+1) * 41465225845459573346774989023650884774438162858409734295453974508698804934635228146274523223126554663134022231481685209941856700897397252455133744985014272000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082F00LogY) * q11EdgeS005G019082F00LogP6) / ((1 : Rat) - (q11EdgeS005G019082F00LogY ^ 2))))) + ((q11EdgeS005G019082F00LogK : Rat) * L2.lo))) = N3.frac (662839554286) 1099511627776 := root129_rdn_cert (662839554286 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (41465225845459573346774989023650884774438162858409734295453974508698804934635228146274523223126554663134022231481685209941856700897397252455133744985014272000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((662839554288 : Int)-1) * 41465225845459573346774989023650884774438162858409734295453974508698804934635228146274523223126554663134022231481685209941856700897397252455133744985014272000000000000000000000 < (24997272537651905044722961532866396011151905228102482711863202177627444352394103566872669133818168986478745137098708616857123060218614106036060089967328016734065664626301248071 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (24997272537651905044722961532866396011151905228102482711863202177627444352394103566872669133818168986478745137098708616857123060218614106036060089967328016734065664626301248071 : Int) * 1099511627776 ≤ (662839554288 : Int) * 41465225845459573346774989023650884774438162858409734295453974508698804934635228146274523223126554663134022231481685209941856700897397252455133744985014272000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082F00LogY) * q11EdgeS005G019082F00LogP6) / ((1 : Rat) - (q11EdgeS005G019082F00LogY ^ 2))))) + ((q11EdgeS005G019082F00LogUp - q11EdgeS005G019082F00LogDown) / q11EdgeS005G019082F00LogDown)) + ((q11EdgeS005G019082F00LogK : Rat) * L2.hi))) = N3.frac (662839554288) 1099511627776 := root129_rup_cert (662839554288 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G019082F00LogPositive.lo = N3.frac (331419777143) (549755813888) := by simp only [q11EdgeS005G019082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G019082F00LogPositive.hi = N3.frac (41427472143) (68719476736) := by simp only [q11EdgeS005G019082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (662839554286 : Int) * 549755813888 = (331419777143 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082F00LogY) * q11EdgeS005G019082F00LogP6) / ((1 : Rat) - (q11EdgeS005G019082F00LogY ^ 2))))) + ((q11EdgeS005G019082F00LogK : Rat) * L2.lo))) = q11EdgeS005G019082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (662839554288 : Int) * 68719476736 = (41427472143 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G019082F00LogY * q11EdgeS005G019082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082F00LogY) * q11EdgeS005G019082F00LogP6) / ((1 : Rat) - (q11EdgeS005G019082F00LogY ^ 2))))) + ((q11EdgeS005G019082F00LogUp - q11EdgeS005G019082F00LogDown) / q11EdgeS005G019082F00LogDown)) + ((q11EdgeS005G019082F00LogK : Rat) * L2.hi))) = q11EdgeS005G019082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G019082F00LogValue : QI := ⟨((331419777143 : Rat) / 549755813888), ((41427472143 : Rat) / 68719476736)⟩
theorem q11EdgeS005G019082F00LogValue_exact : logI q11EdgeS005G019082F00LogArgument = q11EdgeS005G019082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G019082F00LogArgument q11EdgeS005G019082F00LogK q11EdgeS005G019082F00LogPositive q11EdgeS005G019082F00LogValue q11EdgeS005G019082F00LogK_exact q11EdgeS005G019082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F00LogArgument = N3.frac (206321136698484851108632329575683280473641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 112909296235436908513360843341366025000000 < (206321136698484851108632329575683280473641 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G019082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082F00LogPositive.lo = N3.frac (331419777143) (549755813888) := by simp only [q11EdgeS005G019082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G019082F00LogPositive.hi = N3.frac (41427472143) (68719476736) := by simp only [q11EdgeS005G019082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G019082F00LogValue.lo = N3.frac (331419777143) (549755813888) := by simp only [q11EdgeS005G019082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G019082F00LogValue.hi = N3.frac (41427472143) (68719476736) := by simp only [q11EdgeS005G019082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (331419777143 : Int) * 549755813888 = (331419777143 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082F00LogPositive.lo = q11EdgeS005G019082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (41427472143 : Int) * 68719476736 = (41427472143 : Int) * 68719476736 := by decide +kernel
  have hBridge20 : q11EdgeS005G019082F00LogPositive.hi = q11EdgeS005G019082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G019082F00AtanMagnitude : Rat := ((105758031987212930543 : Rat) / 108350401081250000000)
def q11EdgeS005G019082F00AtanReduced : Rat := ((105758031987212930543 : Rat) / 108350401081250000000)
def q11EdgeS005G019082F00AtanRatio : Rat := ((97980924705101722172 : Rat) / 750675700286638791629)
def q11EdgeS005G019082F00AtanDown : Rat := ((143512259651 : Rat) / 1099511627776)
def q11EdgeS005G019082F00AtanUp : Rat := ((35878064913 : Rat) / 274877906944)
def q11EdgeS005G019082F00AtanIndex : Nat := 3
theorem q11EdgeS005G019082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G019082F00AtanArgument = q11EdgeS005G019082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G019082F00AtanArgument = N3.frac (105758031987212930543) (108350401081250000000) := by simp only [q11EdgeS005G019082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 108350401081250000000 ≤ (105758031987212930543 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G019082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082F00AtanMagnitude = N3.frac (105758031987212930543) (108350401081250000000) := by simp only [q11EdgeS005G019082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (105758031987212930543 : Int) * 108350401081250000000 = (105758031987212930543 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082F00AtanArgument = q11EdgeS005G019082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G019082F00AtanMagnitude = q11EdgeS005G019082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G019082F00AtanMagnitude = N3.frac (105758031987212930543) (108350401081250000000) := by simp only [q11EdgeS005G019082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (105758031987212930543 : Int) * 1 ≤ (1 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082F00AtanReduced = N3.frac (105758031987212930543) (108350401081250000000) := by simp only [q11EdgeS005G019082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (105758031987212930543 : Int) * 108350401081250000000 = (105758031987212930543 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082F00AtanMagnitude = q11EdgeS005G019082F00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082F00AtanIndex_exact : atIdx q11EdgeS005G019082F00AtanReduced = q11EdgeS005G019082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G019082F00AtanReduced = N3.frac (105758031987212930543) (108350401081250000000) := by simp only [q11EdgeS005G019082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 108350401081250000000 ≤ (105758031987212930543 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 108350401081250000000 ≤ (105758031987212930543 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 108350401081250000000 ≤ (105758031987212930543 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G019082F00AtanIndex]
theorem q11EdgeS005G019082F00AtanRatio_exact : (q11EdgeS005G019082F00AtanReduced - (q11EdgeS005G019082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G019082F00AtanReduced * ((q11EdgeS005G019082F00AtanIndex : Rat) / 4)) = q11EdgeS005G019082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G019082F00AtanReduced = N3.frac (105758031987212930543) (108350401081250000000) := by simp only [q11EdgeS005G019082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G019082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G019082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G019082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G019082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((105758031987212930543 : Int) * 4 - (3 : Int) * 108350401081250000000) * (108350401081250000000 : Int) = (24495231176275430543 : Int) * 108350401081250000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G019082F00AtanReduced - ((q11EdgeS005G019082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (24495231176275430543) (108350401081250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (433401604325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (105758031987212930543 : Int) * (3 : Int) * (433401604325000000000 : Int) = (317274095961638791629 : Int) * 108350401081250000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082F00AtanReduced * ((q11EdgeS005G019082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (317274095961638791629) (433401604325000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (433401604325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (433401604325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 433401604325000000000 + (317274095961638791629 : Int) * 1) * (433401604325000000000 : Int) = (750675700286638791629 : Int) * 1 * 433401604325000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G019082F00AtanReduced * ((q11EdgeS005G019082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (750675700286638791629) (433401604325000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (433401604325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (750675700286638791629 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (750675700286638791629 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (24495231176275430543 : Int) * 433401604325000000000 * (750675700286638791629 : Int) = (97980924705101722172 : Int) * 108350401081250000000 * (750675700286638791629 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G019082F00AtanReduced - ((q11EdgeS005G019082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082F00AtanReduced * ((q11EdgeS005G019082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (97980924705101722172) (750675700286638791629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G019082F00AtanRatio = N3.frac (97980924705101722172) (750675700286638791629) := by simp only [q11EdgeS005G019082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (750675700286638791629 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (750675700286638791629 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (97980924705101722172 : Int) * 750675700286638791629 = (97980924705101722172 : Int) * 750675700286638791629 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G019082F00AtanReduced - ((q11EdgeS005G019082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082F00AtanReduced * ((q11EdgeS005G019082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G019082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G019082F00AtanDown_exact : rdn q11EdgeS005G019082F00AtanRatio = q11EdgeS005G019082F00AtanDown := by
  have hBridge1 : q11EdgeS005G019082F00AtanRatio = N3.frac (97980924705101722172) (750675700286638791629) := by simp only [q11EdgeS005G019082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (750675700286638791629 : Nat) := by decide +kernel
  have hInt3 : (143512259651 : Int) * 750675700286638791629 ≤ (97980924705101722172 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (97980924705101722172 : Int) * 1099511627776 < ((143512259651 : Int)+1) * 750675700286638791629 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G019082F00AtanRatio) = N3.frac (143512259651) 1099511627776 := root129_rdn_cert (143512259651 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082F00AtanDown = N3.frac (143512259651) (1099511627776) := by simp only [q11EdgeS005G019082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (143512259651 : Int) * 1099511627776 = (143512259651 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G019082F00AtanRatio) = q11EdgeS005G019082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G019082F00AtanUp_exact : rup q11EdgeS005G019082F00AtanRatio = q11EdgeS005G019082F00AtanUp := by
  have hBridge1 : q11EdgeS005G019082F00AtanRatio = N3.frac (97980924705101722172) (750675700286638791629) := by simp only [q11EdgeS005G019082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (750675700286638791629 : Nat) := by decide +kernel
  have hInt3 : ((143512259652 : Int)-1) * 750675700286638791629 < (97980924705101722172 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (97980924705101722172 : Int) * 1099511627776 ≤ (143512259652 : Int) * 750675700286638791629 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G019082F00AtanRatio) = N3.frac (143512259652) 1099511627776 := root129_rup_cert (143512259652 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082F00AtanUp = N3.frac (35878064913) (274877906944) := by simp only [q11EdgeS005G019082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (143512259652 : Int) * 274877906944 = (35878064913 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G019082F00AtanRatio) = q11EdgeS005G019082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G019082F00AtanH0 : Rat := ((8897197872826290814980611280967832760368955004149917366955156922570411605368758091315276050255565690676277450446751744621453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G019082F00AtanH1 : Rat := ((2442149916831203739228483023708766090709084806763858156337247352942668515600779138110611808668629787 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G019082F00AtanH2 : Rat := ((1209719824323645040096821821012521570707872470529947740137761485303207028093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G019082F00AtanH3 : Rat := ((142798181541996966846846864359601398247808185092335 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G019082F00AtanH4 : Rat := ((13112822097729696537991727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G019082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082F00AtanP1 : Rat := ((20595768670136042641801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G019082F00AtanP2 : Rat := ((424185687113757374459596643949728195192523601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G019082F00AtanP3 : Rat := ((8736430284977654200365546696329786149741616806421267368484081645401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G019082F00AtanP4 : Rat := ((179933497152170469085861252557360586723118652035372823013416364179391095182325726942007201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G019082F00AtanP5 : Rat := ((3705868683354685397998858706103382516220071299788331747133645927573917749682460814755345052926671090745605609001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G019082F00AtanP6 : Rat := ((76325214124274736183662539791555787265752344101475313861505291600994643399467029778411096354220604280658531443956712188550139504450801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G019082F00AtanH6_exact : hsum (-q11EdgeS005G019082F00AtanDown ^ 2) 6 0 = q11EdgeS005G019082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G019082F00AtanDown = N3.frac (143512259651) (1099511627776) := by simp only [q11EdgeS005G019082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (143512259651 : Int) * (143512259651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20595768670136042641801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F00AtanDown ^ 2) = (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) := pow_two q11EdgeS005G019082F00AtanDown
  have hBridge8 : (q11EdgeS005G019082F00AtanDown ^ 2) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F00AtanDown ^ 2)) = N3.frac (-20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G019082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G019082F00AtanH5_exact : hsum (-q11EdgeS005G019082F00AtanDown ^ 2) 5 1 = q11EdgeS005G019082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G019082F00AtanDown = N3.frac (143512259651) (1099511627776) := by simp only [q11EdgeS005G019082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (143512259651 : Int) * (143512259651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20595768670136042641801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F00AtanDown ^ 2) = (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) := pow_two q11EdgeS005G019082F00AtanDown
  have hBridge8 : (q11EdgeS005G019082F00AtanDown ^ 2) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F00AtanDown ^ 2)) = N3.frac (-20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-20595768670136042641801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F00AtanDown ^ 2)) * q11EdgeS005G019082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082F00AtanDown ^ 2)) * q11EdgeS005G019082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082F00AtanDown ^ 2)) * q11EdgeS005G019082F00AtanH6)) = q11EdgeS005G019082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F00AtanDown ^ 2) 5 0 q11EdgeS005G019082F00AtanH6 q11EdgeS005G019082F00AtanH5 q11EdgeS005G019082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_40317888d488ecec : q11EdgeS005G019082F00AtanH4 = N3.frac (13112822097729696537991727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G019082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F00AtanH4_exact : hsum (-q11EdgeS005G019082F00AtanDown ^ 2) 4 2 = q11EdgeS005G019082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G019082F00AtanDown = N3.frac (143512259651) (1099511627776) := by simp only [q11EdgeS005G019082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (143512259651 : Int) * (143512259651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20595768670136042641801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F00AtanDown ^ 2) = (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) := pow_two q11EdgeS005G019082F00AtanDown
  have hBridge8 : (q11EdgeS005G019082F00AtanDown ^ 2) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F00AtanDown ^ 2)) = N3.frac (-20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F00AtanH4 = N3.frac (13112822097729696537991727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_40317888d488ecec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-20595768670136042641801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-20595768670136042641801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F00AtanDown ^ 2)) * q11EdgeS005G019082F00AtanH5) = N3.frac (-20595768670136042641801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-20595768670136042641801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13112822097729696537991727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082F00AtanDown ^ 2)) * q11EdgeS005G019082F00AtanH5)) = N3.frac (13112822097729696537991727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13112822097729696537991727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13112822097729696537991727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082F00AtanDown ^ 2)) * q11EdgeS005G019082F00AtanH5)) = q11EdgeS005G019082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F00AtanDown ^ 2) 4 1 q11EdgeS005G019082F00AtanH5 q11EdgeS005G019082F00AtanH4 q11EdgeS005G019082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_450467a17391fefc : q11EdgeS005G019082F00AtanH3 = N3.frac (142798181541996966846846864359601398247808185092335) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G019082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F00AtanH3_exact : hsum (-q11EdgeS005G019082F00AtanDown ^ 2) 3 3 = q11EdgeS005G019082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G019082F00AtanDown = N3.frac (143512259651) (1099511627776) := by simp only [q11EdgeS005G019082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (143512259651 : Int) * (143512259651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20595768670136042641801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F00AtanDown ^ 2) = (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) := pow_two q11EdgeS005G019082F00AtanDown
  have hBridge8 : (q11EdgeS005G019082F00AtanDown ^ 2) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F00AtanDown ^ 2)) = N3.frac (-20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F00AtanH3 = N3.frac (142798181541996966846846864359601398247808185092335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_450467a17391fefc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F00AtanH4 = N3.frac (13112822097729696537991727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_40317888d488ecec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-20595768670136042641801 : Int) * (13112822097729696537991727 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-270068650537488865045419154187231528304162380327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F00AtanDown ^ 2)) * q11EdgeS005G019082F00AtanH4) = N3.frac (-270068650537488865045419154187231528304162380327) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-270068650537488865045419154187231528304162380327 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142798181541996966846846864359601398247808185092335 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082F00AtanDown ^ 2)) * q11EdgeS005G019082F00AtanH4)) = N3.frac (142798181541996966846846864359601398247808185092335) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (142798181541996966846846864359601398247808185092335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142798181541996966846846864359601398247808185092335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082F00AtanDown ^ 2)) * q11EdgeS005G019082F00AtanH4)) = q11EdgeS005G019082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F00AtanDown ^ 2) 3 2 q11EdgeS005G019082F00AtanH4 q11EdgeS005G019082F00AtanH3 q11EdgeS005G019082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_974f9a2d158bb36d : q11EdgeS005G019082F00AtanH2 = N3.frac (1209719824323645040096821821012521570707872470529947740137761485303207028093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G019082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F00AtanH2_exact : hsum (-q11EdgeS005G019082F00AtanDown ^ 2) 2 4 = q11EdgeS005G019082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G019082F00AtanDown = N3.frac (143512259651) (1099511627776) := by simp only [q11EdgeS005G019082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (143512259651 : Int) * (143512259651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20595768670136042641801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F00AtanDown ^ 2) = (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) := pow_two q11EdgeS005G019082F00AtanDown
  have hBridge8 : (q11EdgeS005G019082F00AtanDown ^ 2) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F00AtanDown ^ 2)) = N3.frac (-20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F00AtanH2 = N3.frac (1209719824323645040096821821012521570707872470529947740137761485303207028093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_974f9a2d158bb36d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F00AtanH3 = N3.frac (142798181541996966846846864359601398247808185092335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_450467a17391fefc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-20595768670136042641801 : Int) * (142798181541996966846846864359601398247808185092335 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2941038313555060060880669400464192152114774000971239568102322438515695335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F00AtanDown ^ 2)) * q11EdgeS005G019082F00AtanH3) = N3.frac (-2941038313555060060880669400464192152114774000971239568102322438515695335) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2941038313555060060880669400464192152114774000971239568102322438515695335 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1209719824323645040096821821012521570707872470529947740137761485303207028093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082F00AtanDown ^ 2)) * q11EdgeS005G019082F00AtanH3)) = N3.frac (1209719824323645040096821821012521570707872470529947740137761485303207028093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1209719824323645040096821821012521570707872470529947740137761485303207028093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1209719824323645040096821821012521570707872470529947740137761485303207028093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082F00AtanDown ^ 2)) * q11EdgeS005G019082F00AtanH3)) = q11EdgeS005G019082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F00AtanDown ^ 2) 2 3 q11EdgeS005G019082F00AtanH3 q11EdgeS005G019082F00AtanH2 q11EdgeS005G019082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_415a8e455784e7a6 : q11EdgeS005G019082F00AtanH1 = N3.frac (2442149916831203739228483023708766090709084806763858156337247352942668515600779138110611808668629787) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G019082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F00AtanH1_exact : hsum (-q11EdgeS005G019082F00AtanDown ^ 2) 1 5 = q11EdgeS005G019082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G019082F00AtanDown = N3.frac (143512259651) (1099511627776) := by simp only [q11EdgeS005G019082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (143512259651 : Int) * (143512259651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20595768670136042641801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F00AtanDown ^ 2) = (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) := pow_two q11EdgeS005G019082F00AtanDown
  have hBridge8 : (q11EdgeS005G019082F00AtanDown ^ 2) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F00AtanDown ^ 2)) = N3.frac (-20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F00AtanH1 = N3.frac (2442149916831203739228483023708766090709084806763858156337247352942668515600779138110611808668629787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_415a8e455784e7a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F00AtanH2 = N3.frac (1209719824323645040096821821012521570707872470529947740137761485303207028093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_974f9a2d158bb36d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-20595768670136042641801 : Int) * (1209719824323645040096821821012521570707872470529947740137761485303207028093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-24915109657447405937767046917066601657038916558075792951585704091995267675860697165909401743115493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F00AtanDown ^ 2)) * q11EdgeS005G019082F00AtanH2) = N3.frac (-24915109657447405937767046917066601657038916558075792951585704091995267675860697165909401743115493) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-24915109657447405937767046917066601657038916558075792951585704091995267675860697165909401743115493 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2442149916831203739228483023708766090709084806763858156337247352942668515600779138110611808668629787 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082F00AtanDown ^ 2)) * q11EdgeS005G019082F00AtanH2)) = N3.frac (2442149916831203739228483023708766090709084806763858156337247352942668515600779138110611808668629787) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2442149916831203739228483023708766090709084806763858156337247352942668515600779138110611808668629787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2442149916831203739228483023708766090709084806763858156337247352942668515600779138110611808668629787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082F00AtanDown ^ 2)) * q11EdgeS005G019082F00AtanH2)) = q11EdgeS005G019082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F00AtanDown ^ 2) 1 4 q11EdgeS005G019082F00AtanH2 q11EdgeS005G019082F00AtanH1 q11EdgeS005G019082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_786e23be9eea9b88 : q11EdgeS005G019082F00AtanH0 = N3.frac (8897197872826290814980611280967832760368955004149917366955156922570411605368758091315276050255565690676277450446751744621453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G019082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F00AtanH0_exact : hsum (-q11EdgeS005G019082F00AtanDown ^ 2) 0 6 = q11EdgeS005G019082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G019082F00AtanDown = N3.frac (143512259651) (1099511627776) := by simp only [q11EdgeS005G019082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (143512259651 : Int) * (143512259651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20595768670136042641801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F00AtanDown ^ 2) = (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) := pow_two q11EdgeS005G019082F00AtanDown
  have hBridge8 : (q11EdgeS005G019082F00AtanDown ^ 2) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F00AtanDown ^ 2)) = N3.frac (-20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F00AtanH0 = N3.frac (8897197872826290814980611280967832760368955004149917366955156922570411605368758091315276050255565690676277450446751744621453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_786e23be9eea9b88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F00AtanH1 = N3.frac (2442149916831203739228483023708766090709084806763858156337247352942668515600779138110611808668629787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_415a8e455784e7a6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-20595768670136042641801 : Int) * (2442149916831203739228483023708766090709084806763858156337247352942668515600779138110611808668629787 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-50297954744847448177148650022603384183475568003342105003077747842932404919596648076445098860111895249127040438818319926387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F00AtanDown ^ 2)) * q11EdgeS005G019082F00AtanH1) = N3.frac (-50297954744847448177148650022603384183475568003342105003077747842932404919596648076445098860111895249127040438818319926387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-50297954744847448177148650022603384183475568003342105003077747842932404919596648076445098860111895249127040438818319926387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8897197872826290814980611280967832760368955004149917366955156922570411605368758091315276050255565690676277450446751744621453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082F00AtanDown ^ 2)) * q11EdgeS005G019082F00AtanH1)) = N3.frac (8897197872826290814980611280967832760368955004149917366955156922570411605368758091315276050255565690676277450446751744621453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8897197872826290814980611280967832760368955004149917366955156922570411605368758091315276050255565690676277450446751744621453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8897197872826290814980611280967832760368955004149917366955156922570411605368758091315276050255565690676277450446751744621453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082F00AtanDown ^ 2)) * q11EdgeS005G019082F00AtanH1)) = q11EdgeS005G019082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F00AtanDown ^ 2) 0 5 q11EdgeS005G019082F00AtanH1 q11EdgeS005G019082F00AtanH0 q11EdgeS005G019082F00AtanH1_exact hBridge33
theorem q11EdgeS005G019082F00AtanP0_exact : (q11EdgeS005G019082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G019082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G019082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7025749d5a403f00 : q11EdgeS005G019082F00AtanP1 = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G019082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F00AtanP1_exact : (q11EdgeS005G019082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G019082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G019082F00AtanP1 = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7025749d5a403f00
  have hBridge2 : q11EdgeS005G019082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F00AtanDown = N3.frac (143512259651) (1099511627776) := by simp only [q11EdgeS005G019082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (143512259651 : Int) * (143512259651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20595768670136042641801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F00AtanDown ^ 2) = (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) := pow_two q11EdgeS005G019082F00AtanDown
  have hBridge10 : (q11EdgeS005G019082F00AtanDown ^ 2) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (20595768670136042641801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20595768670136042641801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F00AtanP0 * (q11EdgeS005G019082F00AtanDown ^ 2)) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20595768670136042641801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (20595768670136042641801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F00AtanP0 * (q11EdgeS005G019082F00AtanDown ^ 2)) = q11EdgeS005G019082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F00AtanDown ^ 2) 0 q11EdgeS005G019082F00AtanP0 q11EdgeS005G019082F00AtanP1 q11EdgeS005G019082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_61f64e32ececad25 : q11EdgeS005G019082F00AtanP2 = N3.frac (424185687113757374459596643949728195192523601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G019082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F00AtanP2_exact : (q11EdgeS005G019082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G019082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G019082F00AtanP2 = N3.frac (424185687113757374459596643949728195192523601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_61f64e32ececad25
  have hBridge2 : q11EdgeS005G019082F00AtanP1 = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7025749d5a403f00
  have hBridge3 : q11EdgeS005G019082F00AtanDown = N3.frac (143512259651) (1099511627776) := by simp only [q11EdgeS005G019082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (143512259651 : Int) * (143512259651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20595768670136042641801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F00AtanDown ^ 2) = (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) := pow_two q11EdgeS005G019082F00AtanDown
  have hBridge10 : (q11EdgeS005G019082F00AtanDown ^ 2) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20595768670136042641801 : Int) * (20595768670136042641801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (424185687113757374459596643949728195192523601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F00AtanP1 * (q11EdgeS005G019082F00AtanDown ^ 2)) = N3.frac (424185687113757374459596643949728195192523601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (424185687113757374459596643949728195192523601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (424185687113757374459596643949728195192523601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F00AtanP1 * (q11EdgeS005G019082F00AtanDown ^ 2)) = q11EdgeS005G019082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F00AtanDown ^ 2) 1 q11EdgeS005G019082F00AtanP1 q11EdgeS005G019082F00AtanP2 q11EdgeS005G019082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c248001769456888 : q11EdgeS005G019082F00AtanP3 = N3.frac (8736430284977654200365546696329786149741616806421267368484081645401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G019082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F00AtanP3_exact : (q11EdgeS005G019082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G019082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G019082F00AtanP3 = N3.frac (8736430284977654200365546696329786149741616806421267368484081645401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c248001769456888
  have hBridge2 : q11EdgeS005G019082F00AtanP2 = N3.frac (424185687113757374459596643949728195192523601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_61f64e32ececad25
  have hBridge3 : q11EdgeS005G019082F00AtanDown = N3.frac (143512259651) (1099511627776) := by simp only [q11EdgeS005G019082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (143512259651 : Int) * (143512259651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20595768670136042641801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F00AtanDown ^ 2) = (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) := pow_two q11EdgeS005G019082F00AtanDown
  have hBridge10 : (q11EdgeS005G019082F00AtanDown ^ 2) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (424185687113757374459596643949728195192523601 : Int) * (20595768670136042641801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8736430284977654200365546696329786149741616806421267368484081645401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F00AtanP2 * (q11EdgeS005G019082F00AtanDown ^ 2)) = N3.frac (8736430284977654200365546696329786149741616806421267368484081645401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8736430284977654200365546696329786149741616806421267368484081645401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8736430284977654200365546696329786149741616806421267368484081645401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F00AtanP2 * (q11EdgeS005G019082F00AtanDown ^ 2)) = q11EdgeS005G019082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F00AtanDown ^ 2) 2 q11EdgeS005G019082F00AtanP2 q11EdgeS005G019082F00AtanP3 q11EdgeS005G019082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f51a18441d3da5a2 : q11EdgeS005G019082F00AtanP4 = N3.frac (179933497152170469085861252557360586723118652035372823013416364179391095182325726942007201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G019082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F00AtanP4_exact : (q11EdgeS005G019082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G019082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G019082F00AtanP4 = N3.frac (179933497152170469085861252557360586723118652035372823013416364179391095182325726942007201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f51a18441d3da5a2
  have hBridge2 : q11EdgeS005G019082F00AtanP3 = N3.frac (8736430284977654200365546696329786149741616806421267368484081645401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c248001769456888
  have hBridge3 : q11EdgeS005G019082F00AtanDown = N3.frac (143512259651) (1099511627776) := by simp only [q11EdgeS005G019082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (143512259651 : Int) * (143512259651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20595768670136042641801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F00AtanDown ^ 2) = (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) := pow_two q11EdgeS005G019082F00AtanDown
  have hBridge10 : (q11EdgeS005G019082F00AtanDown ^ 2) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8736430284977654200365546696329786149741616806421267368484081645401 : Int) * (20595768670136042641801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (179933497152170469085861252557360586723118652035372823013416364179391095182325726942007201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F00AtanP3 * (q11EdgeS005G019082F00AtanDown ^ 2)) = N3.frac (179933497152170469085861252557360586723118652035372823013416364179391095182325726942007201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179933497152170469085861252557360586723118652035372823013416364179391095182325726942007201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (179933497152170469085861252557360586723118652035372823013416364179391095182325726942007201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F00AtanP3 * (q11EdgeS005G019082F00AtanDown ^ 2)) = q11EdgeS005G019082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F00AtanDown ^ 2) 3 q11EdgeS005G019082F00AtanP3 q11EdgeS005G019082F00AtanP4 q11EdgeS005G019082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9a9e1286e477b749 : q11EdgeS005G019082F00AtanP5 = N3.frac (3705868683354685397998858706103382516220071299788331747133645927573917749682460814755345052926671090745605609001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G019082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F00AtanP5_exact : (q11EdgeS005G019082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G019082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G019082F00AtanP5 = N3.frac (3705868683354685397998858706103382516220071299788331747133645927573917749682460814755345052926671090745605609001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a9e1286e477b749
  have hBridge2 : q11EdgeS005G019082F00AtanP4 = N3.frac (179933497152170469085861252557360586723118652035372823013416364179391095182325726942007201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f51a18441d3da5a2
  have hBridge3 : q11EdgeS005G019082F00AtanDown = N3.frac (143512259651) (1099511627776) := by simp only [q11EdgeS005G019082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (143512259651 : Int) * (143512259651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20595768670136042641801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F00AtanDown ^ 2) = (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) := pow_two q11EdgeS005G019082F00AtanDown
  have hBridge10 : (q11EdgeS005G019082F00AtanDown ^ 2) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (179933497152170469085861252557360586723118652035372823013416364179391095182325726942007201 : Int) * (20595768670136042641801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3705868683354685397998858706103382516220071299788331747133645927573917749682460814755345052926671090745605609001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F00AtanP4 * (q11EdgeS005G019082F00AtanDown ^ 2)) = N3.frac (3705868683354685397998858706103382516220071299788331747133645927573917749682460814755345052926671090745605609001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3705868683354685397998858706103382516220071299788331747133645927573917749682460814755345052926671090745605609001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3705868683354685397998858706103382516220071299788331747133645927573917749682460814755345052926671090745605609001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F00AtanP4 * (q11EdgeS005G019082F00AtanDown ^ 2)) = q11EdgeS005G019082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F00AtanDown ^ 2) 4 q11EdgeS005G019082F00AtanP4 q11EdgeS005G019082F00AtanP5 q11EdgeS005G019082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ebf3d73913e551c2 : q11EdgeS005G019082F00AtanP6 = N3.frac (76325214124274736183662539791555787265752344101475313861505291600994643399467029778411096354220604280658531443956712188550139504450801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G019082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F00AtanP6_exact : (q11EdgeS005G019082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G019082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G019082F00AtanP6 = N3.frac (76325214124274736183662539791555787265752344101475313861505291600994643399467029778411096354220604280658531443956712188550139504450801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ebf3d73913e551c2
  have hBridge2 : q11EdgeS005G019082F00AtanP5 = N3.frac (3705868683354685397998858706103382516220071299788331747133645927573917749682460814755345052926671090745605609001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a9e1286e477b749
  have hBridge3 : q11EdgeS005G019082F00AtanDown = N3.frac (143512259651) (1099511627776) := by simp only [q11EdgeS005G019082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (143512259651 : Int) * (143512259651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20595768670136042641801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F00AtanDown ^ 2) = (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanDown) := pow_two q11EdgeS005G019082F00AtanDown
  have hBridge10 : (q11EdgeS005G019082F00AtanDown ^ 2) = N3.frac (20595768670136042641801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3705868683354685397998858706103382516220071299788331747133645927573917749682460814755345052926671090745605609001 : Int) * (20595768670136042641801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (76325214124274736183662539791555787265752344101475313861505291600994643399467029778411096354220604280658531443956712188550139504450801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F00AtanP5 * (q11EdgeS005G019082F00AtanDown ^ 2)) = N3.frac (76325214124274736183662539791555787265752344101475313861505291600994643399467029778411096354220604280658531443956712188550139504450801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76325214124274736183662539791555787265752344101475313861505291600994643399467029778411096354220604280658531443956712188550139504450801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (76325214124274736183662539791555787265752344101475313861505291600994643399467029778411096354220604280658531443956712188550139504450801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F00AtanP5 * (q11EdgeS005G019082F00AtanDown ^ 2)) = q11EdgeS005G019082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F00AtanDown ^ 2) 5 q11EdgeS005G019082F00AtanP5 q11EdgeS005G019082F00AtanP6 q11EdgeS005G019082F00AtanP5_exact hBridge19
def q11EdgeS005G019082F00AtanSeries : QI := ⟨((20067129687100012371654294548429547424153901476873038186643899048948268778159956343393999056327597301647698834074264027889658859724577856040880683216579098683349 : Rat) / (45045 * 2 ^ 520)), ((20067129687316540010458213561944389142786598816881670972323853741536678836759611433750228345935447950081844783655790157448067124039347174847633683683440767686699 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G019082F00AtanShifted : QI := ⟨((11402166741469800348438238303194260503351346812282478483196177350542373478726242817924074908036011318749686081017779940688441628570828366304046767358589514520496817601953607109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11402166741490450033244921978847254027515391879188066963613038460193546846673129061135414447178231277710035764692432396950351535004704780262776900457342994202810612553601045051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G019082F00AtanPositive : QI := ⟨((11402166741469800348438238303194260503351346812282478483196177350542373478726242817924074908036011318749686081017779940688441628570828366304046767358589514520496817601953607109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11402166741490450033244921978847254027515391879188066963613038460193546846673129061135414447178231277710035764692432396950351535004704780262776900457342994202810612553601045051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G019082F00AtanValue : QI := ⟨((26570076981 : Rat) / 34359738368), ((425121231697 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_60c02f9aec7d0cc5 : q11EdgeS005G019082F00AtanSeries.lo = N3.frac (20067129687100012371654294548429547424153901476873038186643899048948268778159956343393999056327597301647698834074264027889658859724577856040880683216579098683349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02d91d49c64d4e67 : q11EdgeS005G019082F00AtanSeries.hi = N3.frac (20067129687316540010458213561944389142786598816881670972323853741536678836759611433750228345935447950081844783655790157448067124039347174847633683683440767686699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F00AtanSeries_exact : atser q11EdgeS005G019082F00AtanRatio = q11EdgeS005G019082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G019082F00AtanRatio q11EdgeS005G019082F00AtanDown q11EdgeS005G019082F00AtanUp q11EdgeS005G019082F00AtanH0 q11EdgeS005G019082F00AtanP6 q11EdgeS005G019082F00AtanSeries
    q11EdgeS005G019082F00AtanDown_exact q11EdgeS005G019082F00AtanUp_exact q11EdgeS005G019082F00AtanH0_exact q11EdgeS005G019082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F00AtanDown = N3.frac (143512259651) (1099511627776) := by simp only [q11EdgeS005G019082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082F00AtanUp = N3.frac (35878064913) (274877906944) := by simp only [q11EdgeS005G019082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082F00AtanH0 = N3.frac (8897197872826290814980611280967832760368955004149917366955156922570411605368758091315276050255565690676277450446751744621453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_786e23be9eea9b88
  have hBridge7 : q11EdgeS005G019082F00AtanP6 = N3.frac (76325214124274736183662539791555787265752344101475313861505291600994643399467029778411096354220604280658531443956712188550139504450801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ebf3d73913e551c2
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (143512259651 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G019082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (143512259651 : Int) * (8897197872826290814980611280967832760368955004149917366955156922570411605368758091315276050255565690676277450446751744621453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1276856971291371524658733886684955329684813533115098723696662727545375012639624956804245064627018468308221079254630522323651205640892903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanH0) = N3.frac (1276856971291371524658733886684955329684813533115098723696662727545375012639624956804245064627018468308221079254630522323651205640892903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (143512259651 : Int) * (76325214124274736183662539791555787265752344101475313861505291600994643399467029778411096354220604280658531443956712188550139504450801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10953603947321088521249303234727873559334369746552823535059066861952412753404465692573082254206486831259989241853463634407484089795015823266930451 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanP6) = N3.frac (10953603947321088521249303234727873559334369746552823535059066861952412753404465692573082254206486831259989241853463634407484089795015823266930451) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (10953603947321088521249303234727873559334369746552823535059066861952412753404465692573082254206486831259989241853463634407484089795015823266930451 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (10953603947321088521249303234727873559334369746552823535059066861952412753404465692573082254206486831259989241853463634407484089795015823266930451 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanP6) / (13 : Rat)) = N3.frac (10953603947321088521249303234727873559334369746552823535059066861952412753404465692573082254206486831259989241853463634407484089795015823266930451) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1276856971291371524658733886684955329684813533115098723696662727545375012639624956804245064627018468308221079254630522323651205640892903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (10953603947321088521249303234727873559334369746552823535059066861952412753404465692573082254206486831259989241853463634407484089795015823266930451 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (20067129687100012371654294548429547424153901476873038186643899048948268778159956343393999056327597301647698834074264027889658859724577856040880683216579098683349 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanH0) - ((q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanP6) / (13 : Rat))) = N3.frac (20067129687100012371654294548429547424153901476873038186643899048948268778159956343393999056327597301647698834074264027889658859724577856040880683216579098683349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1276856971291371524658733886684955329684813533115098723696662727545375012639624956804245064627018468308221079254630522323651205640892903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (10953603947321088521249303234727873559334369746552823535059066861952412753404465692573082254206486831259989241853463634407484089795015823266930451 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (20067129687175920847009229691881805095570565640639225368987510116046228111513286563775092003577128761669349787814895753335703362711021720783160142871818926708779 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanH0) + ((q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanP6) / (13 : Rat))) = N3.frac (20067129687175920847009229691881805095570565640639225368987510116046228111513286563775092003577128761669349787814895753335703362711021720783160142871818926708779) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((35878064913 : Int) * 1099511627776 - (143512259651 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G019082F00AtanUp - q11EdgeS005G019082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((20067129687175920847009229691881805095570565640639225368987510116046228111513286563775092003577128761669349787814895753335703362711021720783160142871818926708779 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (20067129687316540010458213561944389142786598816881670972323853741536678836759611433750228345935447950081844783655790157448067124039347174847633683683440767686699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanH0) + ((q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G019082F00AtanUp - q11EdgeS005G019082F00AtanDown)) = N3.frac (20067129687316540010458213561944389142786598816881670972323853741536678836759611433750228345935447950081844783655790157448067124039347174847633683683440767686699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G019082F00AtanSeries.lo = N3.frac (20067129687100012371654294548429547424153901476873038186643899048948268778159956343393999056327597301647698834074264027889658859724577856040880683216579098683349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60c02f9aec7d0cc5
  have hBridge52 : q11EdgeS005G019082F00AtanSeries.hi = N3.frac (20067129687316540010458213561944389142786598816881670972323853741536678836759611433750228345935447950081844783655790157448067124039347174847633683683440767686699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02d91d49c64d4e67
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (20067129687100012371654294548429547424153901476873038186643899048948268778159956343393999056327597301647698834074264027889658859724577856040880683216579098683349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (20067129687100012371654294548429547424153901476873038186643899048948268778159956343393999056327597301647698834074264027889658859724577856040880683216579098683349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanH0) - ((q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanP6) / (13 : Rat))) = q11EdgeS005G019082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (20067129687316540010458213561944389142786598816881670972323853741536678836759611433750228345935447950081844783655790157448067124039347174847633683683440767686699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (20067129687316540010458213561944389142786598816881670972323853741536678836759611433750228345935447950081844783655790157448067124039347174847633683683440767686699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanH0) + ((q11EdgeS005G019082F00AtanDown * q11EdgeS005G019082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G019082F00AtanUp - q11EdgeS005G019082F00AtanDown)) = q11EdgeS005G019082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_12096ac455aedbac : q11EdgeS005G019082F00AtanShifted.lo = N3.frac (11402166741469800348438238303194260503351346812282478483196177350542373478726242817924074908036011318749686081017779940688441628570828366304046767358589514520496817601953607109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e902073c0d7843da : q11EdgeS005G019082F00AtanShifted.hi = N3.frac (11402166741490450033244921978847254027515391879188066963613038460193546846673129061135414447178231277710035764692432396950351535004704780262776900457342994202810612553601045051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F00AtanShifted_exact : atanS q11EdgeS005G019082F00AtanReduced = q11EdgeS005G019082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G019082F00AtanReduced q11EdgeS005G019082F00AtanRatio q11EdgeS005G019082F00AtanIndex q11EdgeS005G019082F00AtanSeries q11EdgeS005G019082F00AtanShifted
    q11EdgeS005G019082F00AtanIndex_exact q11EdgeS005G019082F00AtanRatio_exact q11EdgeS005G019082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082F00AtanSeries.lo = N3.frac (20067129687100012371654294548429547424153901476873038186643899048948268778159956343393999056327597301647698834074264027889658859724577856040880683216579098683349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60c02f9aec7d0cc5
  have hBridge9 : q11EdgeS005G019082F00AtanSeries.hi = N3.frac (20067129687316540010458213561944389142786598816881670972323853741536678836759611433750228345935447950081844783655790157448067124039347174847633683683440767686699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02d91d49c64d4e67
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (20067129687100012371654294548429547424153901476873038186643899048948268778159956343393999056327597301647698834074264027889658859724577856040880683216579098683349 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11402166741469800348438238303194260503351346812282478483196177350542373478726242817924074908036011318749686081017779940688441628570828366304046767358589514520496817601953607109 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G019082F00AtanSeries.lo) = N3.frac (11402166741469800348438238303194260503351346812282478483196177350542373478726242817924074908036011318749686081017779940688441628570828366304046767358589514520496817601953607109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (20067129687316540010458213561944389142786598816881670972323853741536678836759611433750228345935447950081844783655790157448067124039347174847633683683440767686699 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11402166741490450033244921978847254027515391879188066963613038460193546846673129061135414447178231277710035764692432396950351535004704780262776900457342994202810612553601045051 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G019082F00AtanSeries.hi) = N3.frac (11402166741490450033244921978847254027515391879188066963613038460193546846673129061135414447178231277710035764692432396950351535004704780262776900457342994202810612553601045051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G019082F00AtanShifted.lo = N3.frac (11402166741469800348438238303194260503351346812282478483196177350542373478726242817924074908036011318749686081017779940688441628570828366304046767358589514520496817601953607109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12096ac455aedbac
  have hBridge21 : q11EdgeS005G019082F00AtanShifted.hi = N3.frac (11402166741490450033244921978847254027515391879188066963613038460193546846673129061135414447178231277710035764692432396950351535004704780262776900457342994202810612553601045051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e902073c0d7843da
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11402166741469800348438238303194260503351346812282478483196177350542373478726242817924074908036011318749686081017779940688441628570828366304046767358589514520496817601953607109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11402166741469800348438238303194260503351346812282478483196177350542373478726242817924074908036011318749686081017779940688441628570828366304046767358589514520496817601953607109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G019082F00AtanSeries.lo) = q11EdgeS005G019082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11402166741490450033244921978847254027515391879188066963613038460193546846673129061135414447178231277710035764692432396950351535004704780262776900457342994202810612553601045051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11402166741490450033244921978847254027515391879188066963613038460193546846673129061135414447178231277710035764692432396950351535004704780262776900457342994202810612553601045051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G019082F00AtanSeries.hi) = q11EdgeS005G019082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G019082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d9acf622900437aa : q11EdgeS005G019082F00AtanPositive.lo = N3.frac (11402166741469800348438238303194260503351346812282478483196177350542373478726242817924074908036011318749686081017779940688441628570828366304046767358589514520496817601953607109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_acfbdc81aa305915 : q11EdgeS005G019082F00AtanPositive.hi = N3.frac (11402166741490450033244921978847254027515391879188066963613038460193546846673129061135414447178231277710035764692432396950351535004704780262776900457342994202810612553601045051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F00AtanPositive_exact : atanP q11EdgeS005G019082F00AtanMagnitude = q11EdgeS005G019082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G019082F00AtanMagnitude q11EdgeS005G019082F00AtanReduced q11EdgeS005G019082F00AtanShifted q11EdgeS005G019082F00AtanPositive
    q11EdgeS005G019082F00AtanReduced_exact q11EdgeS005G019082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F00AtanMagnitude = N3.frac (105758031987212930543) (108350401081250000000) := by simp only [q11EdgeS005G019082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (105758031987212930543 : Int) * 1 ≤ (1 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082F00AtanShifted.lo = N3.frac (11402166741469800348438238303194260503351346812282478483196177350542373478726242817924074908036011318749686081017779940688441628570828366304046767358589514520496817601953607109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12096ac455aedbac
  have hBridge10 : q11EdgeS005G019082F00AtanShifted.hi = N3.frac (11402166741490450033244921978847254027515391879188066963613038460193546846673129061135414447178231277710035764692432396950351535004704780262776900457342994202810612553601045051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e902073c0d7843da
  have hBridge11 : q11EdgeS005G019082F00AtanPositive.lo = N3.frac (11402166741469800348438238303194260503351346812282478483196177350542373478726242817924074908036011318749686081017779940688441628570828366304046767358589514520496817601953607109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9acf622900437aa
  have hBridge12 : q11EdgeS005G019082F00AtanPositive.hi = N3.frac (11402166741490450033244921978847254027515391879188066963613038460193546846673129061135414447178231277710035764692432396950351535004704780262776900457342994202810612553601045051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acfbdc81aa305915
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (11402166741469800348438238303194260503351346812282478483196177350542373478726242817924074908036011318749686081017779940688441628570828366304046767358589514520496817601953607109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11402166741469800348438238303194260503351346812282478483196177350542373478726242817924074908036011318749686081017779940688441628570828366304046767358589514520496817601953607109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G019082F00AtanShifted.lo = q11EdgeS005G019082F00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (11402166741490450033244921978847254027515391879188066963613038460193546846673129061135414447178231277710035764692432396950351535004704780262776900457342994202810612553601045051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11402166741490450033244921978847254027515391879188066963613038460193546846673129061135414447178231277710035764692432396950351535004704780262776900457342994202810612553601045051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G019082F00AtanShifted.hi = q11EdgeS005G019082F00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G019082F00AtanValue_exact : atanI q11EdgeS005G019082F00AtanArgument = q11EdgeS005G019082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G019082F00AtanArgument q11EdgeS005G019082F00AtanMagnitude q11EdgeS005G019082F00AtanPositive q11EdgeS005G019082F00AtanValue
    q11EdgeS005G019082F00AtanMagnitude_exact q11EdgeS005G019082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F00AtanArgument = N3.frac (105758031987212930543) (108350401081250000000) := by simp only [q11EdgeS005G019082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 108350401081250000000 ≤ (105758031987212930543 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G019082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082F00AtanPositive.lo = N3.frac (11402166741469800348438238303194260503351346812282478483196177350542373478726242817924074908036011318749686081017779940688441628570828366304046767358589514520496817601953607109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9acf622900437aa
  have hBridge10 : q11EdgeS005G019082F00AtanPositive.hi = N3.frac (11402166741490450033244921978847254027515391879188066963613038460193546846673129061135414447178231277710035764692432396950351535004704780262776900457342994202810612553601045051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acfbdc81aa305915
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (850242463392 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (11402166741469800348438238303194260503351346812282478483196177350542373478726242817924074908036011318749686081017779940688441628570828366304046767358589514520496817601953607109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5037474484546715632372196190074001330706686490657665517614497625744749119255735930795741576729007315893259609000223297023730670981122409754788623685224773751779390051355459584 rfl
  have hInt13 : (11402166741469800348438238303194260503351346812282478483196177350542373478726242817924074908036011318749686081017779940688441628570828366304046767358589514520496817601953607109 : Int) * 1099511627776 < ((850242463392 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9707513508721455421102216799285919050453177605743319826612988341844285566649120601675948554153027959992909459652371042837288461129818343253929728841119418248220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS005G019082F00AtanPositive.lo) = N3.frac (850242463392) 1099511627776 := root129_rdn_cert (850242463392 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((850242463394 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (11402166741490450033244921978847254027515391879188066963613038460193546846673129061135414447178231277710035764692432396950351535004704780262776900457342994202810612553601045051 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12997055046136648680447512681510062115533239808593937882458264997816790817352245662015985288576969379290905915956834366934022760247158386057643673203864627057545094519718936575 rfl
  have hInt17 : (11402166741490450033244921978847254027515391879188066963613038460193546846673129061135414447178231277710035764692432396950351535004704780262776900457342994202810612553601045051 : Int) * 1099511627776 ≤ (850242463394 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1747932947131522373026900307849858265626624287807047461769220969772243868552610870455704842305065896595263152695759972926996371863782366951074679322479564942454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS005G019082F00AtanPositive.hi) = N3.frac (850242463394) 1099511627776 := root129_rup_cert (850242463394 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G019082F00AtanValue.lo = N3.frac (26570076981) (34359738368) := by simp only [q11EdgeS005G019082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G019082F00AtanValue.hi = N3.frac (425121231697) (549755813888) := by simp only [q11EdgeS005G019082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (850242463392 : Int) * 34359738368 = (26570076981 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G019082F00AtanPositive.lo) = q11EdgeS005G019082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (850242463394 : Int) * 549755813888 = (425121231697 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G019082F00AtanPositive.hi) = q11EdgeS005G019082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G019082F00 : EV := ⟨⟨((12155790247 : Rat) / 137438953472), ((24311580495 : Rat) / 274877906944)⟩, ⟨((331419777143 : Rat) / 1099511627776), ((41427472143 : Rat) / 137438953472)⟩, ⟨((26570076981 : Rat) / 34359738368), ((425121231697 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G019082F00AtU_exact : edge q11EdgeS005G019082F00U q11EdgeS005G019082Y = q11EdgeS005G019082F00 := by
  refine q11Edge082_exact q11EdgeS005G019082F00U q11EdgeS005G019082Y q11EdgeS005G019082F00LogArgument q11EdgeS005G019082F00AtanArgument q11EdgeS005G019082F00LogValue q11EdgeS005G019082F00AtanValue q11EdgeS005G019082F00
    q11EdgeS005G019082F00LogArgument_exact q11EdgeS005G019082F00AtanArgument_exact q11EdgeS005G019082F00LogValue_exact q11EdgeS005G019082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F00U = N3.frac (317274095961638791629) (336019785482100605000) := by simp only [q11EdgeS005G019082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 336019785482100605000 ≤ (317274095961638791629 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G019082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (67203957096420121 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 67203957096420121 ≤ (65010240648750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G019082F00LogValue.lo = N3.frac (331419777143) (549755813888) := by simp only [q11EdgeS005G019082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G019082F00LogValue.hi = N3.frac (41427472143) (68719476736) := by simp only [q11EdgeS005G019082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (331419777143 : Int) * (1099511627776 : Int) = (331419777143 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F00LogValue.lo) = N3.frac (331419777143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (41427472143 : Int) * (137438953472 : Int) = (41427472143 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F00LogValue.hi) = N3.frac (41427472143) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G019082F00AtanValue.lo = N3.frac (26570076981) (34359738368) := by simp only [q11EdgeS005G019082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G019082F00AtanValue.hi = N3.frac (425121231697) (549755813888) := by simp only [q11EdgeS005G019082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((331419777143 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-768091850633 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F00LogValue.lo) - (1 : Rat)) = N3.frac (-768091850633) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (317274095961638791629 : Int) * (-768091850633 : Int) * (369457661300366769115344404480000 : Int) = (-243695647525087171237800478751157 : Int) * 336019785482100605000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F00LogValue.lo) - (1 : Rat))) = N3.frac (-243695647525087171237800478751157) (369457661300366769115344404480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (144319398945455769185681408 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (65010240648750000 : Int) * (26570076981 : Int) * (144319398945455769185681408 : Int) = (107957943661913930088984375 : Int) * 67203957096420121 * 34359738368 := by decide +kernel
  have hBridge52 : (q11EdgeS005G019082Y * q11EdgeS005G019082F00AtanValue.lo) = N3.frac (107957943661913930088984375) (144319398945455769185681408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (144319398945455769185681408 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-243695647525087171237800478751157 : Int) * 144319398945455769185681408 + (107957943661913930088984375 : Int) * 369457661300366769115344404480000) * (369457661300366769115344404480000 : Int) = (32676688249412489789999521248843 : Int) * 369457661300366769115344404480000 * 144319398945455769185681408 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F00AtanValue.lo)) = N3.frac (32676688249412489789999521248843) (369457661300366769115344404480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((41427472143 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-96011481329 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F00LogValue.hi) - (1 : Rat)) = N3.frac (-96011481329) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (46182207662545846139418050560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (317274095961638791629 : Int) * (-96011481329 : Int) * (46182207662545846139418050560000 : Int) = (-30461955940596237142729854994941 : Int) * 336019785482100605000 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeS005G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F00LogValue.hi) - (1 : Rat))) = N3.frac (-30461955940596237142729854994941) (46182207662545846139418050560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (65010240648750000 : Int) * (425121231697 : Int) * (2309110383127292306970902528 : Int) = (1727327098594686021464296875 : Int) * 67203957096420121 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G019082Y * q11EdgeS005G019082F00AtanValue.hi) = N3.frac (1727327098594686021464296875) (2309110383127292306970902528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (46182207662545846139418050560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (46182207662545846139418050560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-30461955940596237142729854994941 : Int) * 2309110383127292306970902528 + (1727327098594686021464296875 : Int) * 46182207662545846139418050560000) * (46182207662545846139418050560000 : Int) = (4084586031297483286556082505059 : Int) * 46182207662545846139418050560000 * 2309110383127292306970902528 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F00AtanValue.hi)) = N3.frac (4084586031297483286556082505059) (46182207662545846139418050560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (369457661300366769115344404480000 : Nat) := by decide +kernel
  have hInt79 : (97246321976 : Int) * 369457661300366769115344404480000 ≤ (32676688249412489789999521248843 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (32676688249412489789999521248843 : Int) * 1099511627776 < ((97246321976 : Int)+1) * 369457661300366769115344404480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F00AtanValue.lo))) = N3.frac (97246321976) 1099511627776 := root129_rdn_cert (97246321976 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (46182207662545846139418050560000 : Nat) := by decide +kernel
  have hInt83 : ((97246321980 : Int)-1) * 46182207662545846139418050560000 < (4084586031297483286556082505059 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (4084586031297483286556082505059 : Int) * 1099511627776 ≤ (97246321980 : Int) * 46182207662545846139418050560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F00AtanValue.hi))) = N3.frac (97246321980) 1099511627776 := root129_rup_cert (97246321980 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G019082F00.g.lo = N3.frac (12155790247) (137438953472) := by simp only [q11EdgeS005G019082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (97246321976 : Int) * 137438953472 = (12155790247 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F00AtanValue.lo))) = q11EdgeS005G019082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G019082F00.g.hi = N3.frac (24311580495) (274877906944) := by simp only [q11EdgeS005G019082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (97246321980 : Int) * 274877906944 = (24311580495 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F00AtanValue.hi))) = q11EdgeS005G019082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G019082F00.l.lo = N3.frac (331419777143) (1099511627776) := by simp only [q11EdgeS005G019082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (331419777143 : Int) * 1099511627776 = (331419777143 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F00LogValue.lo) = q11EdgeS005G019082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G019082F00.l.hi = N3.frac (41427472143) (137438953472) := by simp only [q11EdgeS005G019082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (41427472143 : Int) * 137438953472 = (41427472143 : Int) * 137438953472 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F00LogValue.hi) = q11EdgeS005G019082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G019082F00.a.lo = N3.frac (26570076981) (34359738368) := by simp only [q11EdgeS005G019082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (26570076981 : Int) * 34359738368 = (26570076981 : Int) * 34359738368 := by decide +kernel
  have hBridge110 : q11EdgeS005G019082F00AtanValue.lo = q11EdgeS005G019082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G019082F00.a.hi = N3.frac (425121231697) (549755813888) := by simp only [q11EdgeS005G019082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (425121231697 : Int) * 549755813888 = (425121231697 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G019082F00AtanValue.hi = q11EdgeS005G019082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G019082F00_exact : edge (q11EdgeS005G019082X + frequencyEdge 0) q11EdgeS005G019082Y = q11EdgeS005G019082F00 := by
  rw [q11EdgeS005G019082F00U_exact]
  exact q11EdgeS005G019082F00AtU_exact

end Li2Lean.P0.Q11Data
end
