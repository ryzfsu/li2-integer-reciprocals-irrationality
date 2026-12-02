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

def q11EdgeS005G019082P04U : Rat := ((-102750635890986964621 : Rat) / 336019785482100605000)
def q11EdgeS005G019082P04LogArgument : Rat := ((116215977906211849098832402294543105673641 : Rat) / 112909296235436908513360843341366025000000)
def q11EdgeS005G019082P04AtanArgument : Rat := ((-102750635890986964621 : Rat) / 325051203243750000000)
theorem q11EdgeS005G019082P04U_exact : q11EdgeS005G019082X - pinnedEdge 4 = q11EdgeS005G019082P04U := by
  have hBridge1 : q11EdgeS005G019082X = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((149264203220588489129 : Int) * 32 - (24 : Int) * 336019785482100605000) * (336019785482100605000 : Int) = (-102750635890986964621 : Int) * 336019785482100605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082X - pinnedEdge 4) = N3.frac (-102750635890986964621) (336019785482100605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G019082P04U = N3.frac (-102750635890986964621) (336019785482100605000) := by simp only [q11EdgeS005G019082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-102750635890986964621 : Int) * 336019785482100605000 = (-102750635890986964621 : Int) * 336019785482100605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G019082X - pinnedEdge 4) = q11EdgeS005G019082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G019082P04LogArgument_exact : q11EdgeS005G019082P04U ^ 2 + q11EdgeS005G019082Y ^ 2 = q11EdgeS005G019082P04LogArgument := by
  have hBridge1 : q11EdgeS005G019082P04U = N3.frac (-102750635890986964621) (336019785482100605000) := by simp only [q11EdgeS005G019082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-102750635890986964621 : Int) * (-102750635890986964621 : Int) * (112909296235436908513360843341366025000000 : Int) = (10557693176002178576918339794543105673641 : Int) * 336019785482100605000 * 336019785482100605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P04U * q11EdgeS005G019082P04U) = N3.frac (10557693176002178576918339794543105673641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P04U ^ 2) = (q11EdgeS005G019082P04U * q11EdgeS005G019082P04U) := pow_two q11EdgeS005G019082P04U
  have hBridge8 : (q11EdgeS005G019082P04U ^ 2) = N3.frac (10557693176002178576918339794543105673641) (112909296235436908513360843341366025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((10557693176002178576918339794543105673641 : Int) * 4516371849417476340534433733654641 + (4226331389208386820876562500000000 : Int) * 112909296235436908513360843341366025000000) * (112909296235436908513360843341366025000000 : Int) = (116215977906211849098832402294543105673641 : Int) * 112909296235436908513360843341366025000000 * 4516371849417476340534433733654641 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G019082P04U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = N3.frac (116215977906211849098832402294543105673641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082P04LogArgument = N3.frac (116215977906211849098832402294543105673641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (116215977906211849098832402294543105673641 : Int) * 112909296235436908513360843341366025000000 = (116215977906211849098832402294543105673641 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G019082P04U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = q11EdgeS005G019082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G019082P04AtanArgument_exact : q11EdgeS005G019082P04U / q11EdgeS005G019082Y = q11EdgeS005G019082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G019082P04U = N3.frac (-102750635890986964621) (336019785482100605000) := by simp only [q11EdgeS005G019082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65010240648750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-102750635890986964621 : Int) * 67203957096420121 * (325051203243750000000 : Int) = (-102750635890986964621 : Int) * 336019785482100605000 * (65010240648750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P04U / q11EdgeS005G019082Y) = N3.frac (-102750635890986964621) (325051203243750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G019082P04AtanArgument = N3.frac (-102750635890986964621) (325051203243750000000) := by simp only [q11EdgeS005G019082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-102750635890986964621 : Int) * 325051203243750000000 = (-102750635890986964621 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082P04U / q11EdgeS005G019082Y) = q11EdgeS005G019082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G019082P04LogK : Int := 0
def q11EdgeS005G019082P04LogDown : Rat := ((1131712120273 : Rat) / 1099511627776)
def q11EdgeS005G019082P04LogUp : Rat := ((565856060137 : Rat) / 549755813888)
def q11EdgeS005G019082P04LogY : Rat := ((32200492497 : Rat) / 2231223748049)
theorem q11EdgeS005G019082P04LogK_exact : logRed q11EdgeS005G019082P04LogArgument = q11EdgeS005G019082P04LogK := by
  have hBridge1 : q11EdgeS005G019082P04LogArgument = N3.frac (116215977906211849098832402294543105673641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (112909296235436908513360843341366025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (17697230706982002819322212099553644391961 : Int) * 116215977906211849098832402294543105673641 + (-18215514943562749843695267799757637726430 : Int) * 112909296235436908513360843341366025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G019082P04LogArgument.num = (116215977906211849098832402294543105673641 : Int) ∧ q11EdgeS005G019082P04LogArgument.den = (112909296235436908513360843341366025000000 : Nat) := N3.canonical hInt2 (17697230706982002819322212099553644391961) (-18215514943562749843695267799757637726430) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 116215977906211849098832402294543105673641 := by decide +kernel
  have hInt6 : (116215977906211849098832402294543105673641 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 116215977906211849098832402294543105673641 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (116215977906211849098832402294543105673641 : Int) * 1 * (112909296235436908513360843341366025000000 : Int) = (116215977906211849098832402294543105673641 : Int) * 112909296235436908513360843341366025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P04LogArgument / pow2z (0 : Int)) = N3.frac (116215977906211849098832402294543105673641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (116215977906211849098832402294543105673641 : Int) * 3 ≤ (4 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G019082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 112909296235436908513360843341366025000000 ≤ (116215977906211849098832402294543105673641 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G019082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 136 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G019082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G019082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116215977906211849098832402294543105673641 : Int) - (Nat.log2 112909296235436908513360843341366025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G019082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G019082P04LogDown_exact : rdn (q11EdgeS005G019082P04LogArgument / pow2z q11EdgeS005G019082P04LogK) = q11EdgeS005G019082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G019082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G019082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P04LogArgument = N3.frac (116215977906211849098832402294543105673641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (116215977906211849098832402294543105673641 : Int) * 1 * (112909296235436908513360843341366025000000 : Int) = (116215977906211849098832402294543105673641 : Int) * 112909296235436908513360843341366025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P04LogArgument / pow2z q11EdgeS005G019082P04LogK) = N3.frac (116215977906211849098832402294543105673641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (112909296235436908513360843341366025000000 : Nat) := by decide +kernel
  have hInt17 : (1131712120273 : Int) * 112909296235436908513360843341366025000000 ≤ (116215977906211849098832402294543105673641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (116215977906211849098832402294543105673641 : Int) * 1099511627776 < ((1131712120273 : Int)+1) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G019082P04LogArgument / pow2z q11EdgeS005G019082P04LogK)) = N3.frac (1131712120273) 1099511627776 := root129_rdn_cert (1131712120273 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082P04LogDown = N3.frac (1131712120273) (1099511627776) := by simp only [q11EdgeS005G019082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1131712120273 : Int) * 1099511627776 = (1131712120273 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G019082P04LogArgument / pow2z q11EdgeS005G019082P04LogK)) = q11EdgeS005G019082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082P04LogUp_exact : rup (q11EdgeS005G019082P04LogArgument / pow2z q11EdgeS005G019082P04LogK) = q11EdgeS005G019082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G019082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G019082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P04LogArgument = N3.frac (116215977906211849098832402294543105673641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (116215977906211849098832402294543105673641 : Int) * 1 * (112909296235436908513360843341366025000000 : Int) = (116215977906211849098832402294543105673641 : Int) * 112909296235436908513360843341366025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P04LogArgument / pow2z q11EdgeS005G019082P04LogK) = N3.frac (116215977906211849098832402294543105673641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (112909296235436908513360843341366025000000 : Nat) := by decide +kernel
  have hInt17 : ((1131712120274 : Int)-1) * 112909296235436908513360843341366025000000 < (116215977906211849098832402294543105673641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (116215977906211849098832402294543105673641 : Int) * 1099511627776 ≤ (1131712120274 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G019082P04LogArgument / pow2z q11EdgeS005G019082P04LogK)) = N3.frac (1131712120274) 1099511627776 := root129_rup_cert (1131712120274 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082P04LogUp = N3.frac (565856060137) (549755813888) := by simp only [q11EdgeS005G019082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1131712120274 : Int) * 549755813888 = (565856060137 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G019082P04LogArgument / pow2z q11EdgeS005G019082P04LogK)) = q11EdgeS005G019082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082P04LogY_exact : logCoordinate q11EdgeS005G019082P04LogDown = q11EdgeS005G019082P04LogY := by
  have hBridge1 : q11EdgeS005G019082P04LogDown = N3.frac (1131712120273) (1099511627776) := by simp only [q11EdgeS005G019082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1131712120273 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (32200492497 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082P04LogDown - (1 : Rat)) = N3.frac (32200492497) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1131712120273 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2231223748049 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082P04LogDown + (1 : Rat)) = N3.frac (2231223748049) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32200492497 : Int) * 1099511627776 * (2231223748049 : Int) = (32200492497 : Int) * 1099511627776 * (2231223748049 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G019082P04LogDown - (1 : Rat)) / (q11EdgeS005G019082P04LogDown + (1 : Rat))) = N3.frac (32200492497) (2231223748049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G019082P04LogDown = ((q11EdgeS005G019082P04LogDown - (1 : Rat)) / (q11EdgeS005G019082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G019082P04LogDown = N3.frac (32200492497) (2231223748049) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G019082P04LogY = N3.frac (32200492497) (2231223748049) := by simp only [q11EdgeS005G019082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32200492497 : Int) * 2231223748049 = (32200492497 : Int) * 2231223748049 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G019082P04LogDown = q11EdgeS005G019082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G019082P04LogH0 : Rat := ((1177394818513122131856971776190640917179420488550443997725977644207686746458390563808861997626673220854611031568719269791360652 : Rat) / 1177313073029190589203388780993023389042015655370658271788054957805701598905164892140180583077318605950809972617679061360820385)
def q11EdgeS005G019082P04LogH1 : Rat := ((236515711405941580977374322431429764541759315838378643472646383891954408927964147100796664976641485089 : Rat) / 709458463215013929025827882914665008098672686337875693505424848178471875283472113433292709584968369155)
def q11EdgeS005G019082P04LogH2 : Rat := ((9501979351585530419318479329745733537437451738105484375155802250425499129952 : Rat) / 47502828692263286674785743378569157159121052063618357694767235743385107692385)
def q11EdgeS005G019082P04LogH3 : Rat := ((272668857608698536519924858962091557250371266699255 : Rat) / 1908372808923107535045232003493836237737846855105677)
def q11EdgeS005G019082P04LogH4 : Rat := ((54771285397889545924025492 : Rat) / 492857581971924915699333699)
def q11EdgeS005G019082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082P04LogP1 : Rat := ((1036871717049353295009 : Rat) / 4978359413857827431306401)
def q11EdgeS005G019082P04LogP2 : Rat := ((1075102957616874160473614468634245384310081 : Rat) / 24784062453546851104483532512906964126465543572801)
def q11EdgeS005G019082P04LogP3 : Rat := ((1114743849669046412375524181327116158659955236651029007525685729 : Rat) / 123383970629255290064378554230049758854859875489917812194200612320480799201)
def q11EdgeS005G019082P04LogP4 : Rat := ((1155846369476550317424684601273348583500242578279049397759136327222458341928358226561 : Rat) / 614249751701310761061322842350359314371145182976515751952748786301707251327681483492028319986985601)
def q11EdgeS005G019082P04LogP5 : Rat := ((1198464409764411945722885541429250384378837501747484595971200336495914660638688629484782332735497092534049 : Rat) / 3057956033842053478450360470111749062446793910053657848800142747547276880273155564000469046954074301170934993812153406132001)
def q11EdgeS005G019082P04LogP6 : Rat := ((1242653850374965547229889220482886745962693704622880265895925935742146620736832341452052403004576535327933453566227691674261441 : Rat) / 15223604208240932059251383281532856717876504153344804705186055888419232223517112628496707815441408359244660797668189440780215204874564680511682238401)
theorem q11EdgeS005G019082P04LogH6_exact : hsum (q11EdgeS005G019082P04LogY ^ 2) 6 0 = q11EdgeS005G019082P04LogH6 := by
  have hBridge1 : q11EdgeS005G019082P04LogY = N3.frac (32200492497) (2231223748049) := by simp only [q11EdgeS005G019082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32200492497 : Int) * (32200492497 : Int) * (4978359413857827431306401 : Int) = (1036871717049353295009 : Int) * 2231223748049 * 2231223748049 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) = N3.frac (1036871717049353295009) (4978359413857827431306401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P04LogY ^ 2) = (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) := pow_two q11EdgeS005G019082P04LogY
  have hBridge8 : (q11EdgeS005G019082P04LogY ^ 2) = N3.frac (1036871717049353295009) (4978359413857827431306401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G019082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G019082P04LogH5_exact : hsum (q11EdgeS005G019082P04LogY ^ 2) 5 1 = q11EdgeS005G019082P04LogH5 := by
  have hBridge1 : q11EdgeS005G019082P04LogY = N3.frac (32200492497) (2231223748049) := by simp only [q11EdgeS005G019082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32200492497 : Int) * (32200492497 : Int) * (4978359413857827431306401 : Int) = (1036871717049353295009 : Int) * 2231223748049 * 2231223748049 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) = N3.frac (1036871717049353295009) (4978359413857827431306401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P04LogY ^ 2) = (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) := pow_two q11EdgeS005G019082P04LogY
  have hBridge8 : (q11EdgeS005G019082P04LogY ^ 2) = N3.frac (1036871717049353295009) (4978359413857827431306401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1036871717049353295009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4978359413857827431306401 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P04LogY ^ 2) * q11EdgeS005G019082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082P04LogY ^ 2) * q11EdgeS005G019082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082P04LogY ^ 2) * q11EdgeS005G019082P04LogH6)) = q11EdgeS005G019082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P04LogY ^ 2) 5 0 q11EdgeS005G019082P04LogH6 q11EdgeS005G019082P04LogH5 q11EdgeS005G019082P04LogH6_exact hBridge32
theorem q11EdgeS005G019082P04LogH4_exact : hsum (q11EdgeS005G019082P04LogY ^ 2) 4 2 = q11EdgeS005G019082P04LogH4 := by
  have hBridge1 : q11EdgeS005G019082P04LogY = N3.frac (32200492497) (2231223748049) := by simp only [q11EdgeS005G019082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32200492497 : Int) * (32200492497 : Int) * (4978359413857827431306401 : Int) = (1036871717049353295009 : Int) * 2231223748049 * 2231223748049 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) = N3.frac (1036871717049353295009) (4978359413857827431306401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P04LogY ^ 2) = (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) := pow_two q11EdgeS005G019082P04LogY
  have hBridge8 : (q11EdgeS005G019082P04LogY ^ 2) = N3.frac (1036871717049353295009) (4978359413857827431306401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P04LogH4 = N3.frac (54771285397889545924025492) (492857581971924915699333699) := by simp only [q11EdgeS005G019082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (54761953552436101744370411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1036871717049353295009 : Int) * (1 : Int) * (54761953552436101744370411 : Int) = (1036871717049353295009 : Int) * 4978359413857827431306401 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P04LogY ^ 2) * q11EdgeS005G019082P04LogH5) = N3.frac (1036871717049353295009) (54761953552436101744370411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54761953552436101744370411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (492857581971924915699333699 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 54761953552436101744370411 + (1036871717049353295009 : Int) * 9) * (492857581971924915699333699 : Int) = (54771285397889545924025492 : Int) * 9 * 54761953552436101744370411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082P04LogY ^ 2) * q11EdgeS005G019082P04LogH5)) = N3.frac (54771285397889545924025492) (492857581971924915699333699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (492857581971924915699333699 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (492857581971924915699333699 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54771285397889545924025492 : Int) * 492857581971924915699333699 = (54771285397889545924025492 : Int) * 492857581971924915699333699 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082P04LogY ^ 2) * q11EdgeS005G019082P04LogH5)) = q11EdgeS005G019082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P04LogY ^ 2) 4 1 q11EdgeS005G019082P04LogH5 q11EdgeS005G019082P04LogH4 q11EdgeS005G019082P04LogH5_exact hBridge32
theorem q11EdgeS005G019082P04LogH3_exact : hsum (q11EdgeS005G019082P04LogY ^ 2) 3 3 = q11EdgeS005G019082P04LogH3 := by
  have hBridge1 : q11EdgeS005G019082P04LogY = N3.frac (32200492497) (2231223748049) := by simp only [q11EdgeS005G019082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32200492497 : Int) * (32200492497 : Int) * (4978359413857827431306401 : Int) = (1036871717049353295009 : Int) * 2231223748049 * 2231223748049 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) = N3.frac (1036871717049353295009) (4978359413857827431306401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P04LogY ^ 2) = (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) := pow_two q11EdgeS005G019082P04LogY
  have hBridge8 : (q11EdgeS005G019082P04LogY ^ 2) = N3.frac (1036871717049353295009) (4978359413857827431306401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P04LogH3 = N3.frac (272668857608698536519924858962091557250371266699255) (1908372808923107535045232003493836237737846855105677) := by simp only [q11EdgeS005G019082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P04LogH4 = N3.frac (54771285397889545924025492) (492857581971924915699333699) := by simp only [q11EdgeS005G019082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (492857581971924915699333699 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (272624686989015362149318857641976605391120979300811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1036871717049353295009 : Int) * (54771285397889545924025492 : Int) * (272624686989015362149318857641976605391120979300811 : Int) = (6310088526167767229428760016421694178612485492 : Int) * 4978359413857827431306401 * 492857581971924915699333699 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P04LogY ^ 2) * q11EdgeS005G019082P04LogH4) = N3.frac (6310088526167767229428760016421694178612485492) (272624686989015362149318857641976605391120979300811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (272624686989015362149318857641976605391120979300811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1908372808923107535045232003493836237737846855105677 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 272624686989015362149318857641976605391120979300811 + (6310088526167767229428760016421694178612485492 : Int) * 7) * (1908372808923107535045232003493836237737846855105677 : Int) = (272668857608698536519924858962091557250371266699255 : Int) * 7 * 272624686989015362149318857641976605391120979300811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082P04LogY ^ 2) * q11EdgeS005G019082P04LogH4)) = N3.frac (272668857608698536519924858962091557250371266699255) (1908372808923107535045232003493836237737846855105677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1908372808923107535045232003493836237737846855105677 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1908372808923107535045232003493836237737846855105677 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (272668857608698536519924858962091557250371266699255 : Int) * 1908372808923107535045232003493836237737846855105677 = (272668857608698536519924858962091557250371266699255 : Int) * 1908372808923107535045232003493836237737846855105677 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082P04LogY ^ 2) * q11EdgeS005G019082P04LogH4)) = q11EdgeS005G019082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P04LogY ^ 2) 3 2 q11EdgeS005G019082P04LogH4 q11EdgeS005G019082P04LogH3 q11EdgeS005G019082P04LogH4_exact hBridge32
theorem q11EdgeS005G019082P04LogH2_exact : hsum (q11EdgeS005G019082P04LogY ^ 2) 2 4 = q11EdgeS005G019082P04LogH2 := by
  have hBridge1 : q11EdgeS005G019082P04LogY = N3.frac (32200492497) (2231223748049) := by simp only [q11EdgeS005G019082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32200492497 : Int) * (32200492497 : Int) * (4978359413857827431306401 : Int) = (1036871717049353295009 : Int) * 2231223748049 * 2231223748049 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) = N3.frac (1036871717049353295009) (4978359413857827431306401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P04LogY ^ 2) = (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) := pow_two q11EdgeS005G019082P04LogY
  have hBridge8 : (q11EdgeS005G019082P04LogY ^ 2) = N3.frac (1036871717049353295009) (4978359413857827431306401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P04LogH2 = N3.frac (9501979351585530419318479329745733537437451738105484375155802250425499129952) (47502828692263286674785743378569157159121052063618357694767235743385107692385) := by simp only [q11EdgeS005G019082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P04LogH3 = N3.frac (272668857608698536519924858962091557250371266699255) (1908372808923107535045232003493836237737846855105677) := by simp only [q11EdgeS005G019082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1908372808923107535045232003493836237737846855105677 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9500565738452657334957148675713831431824210412723671538953447148677021538477 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1036871717049353295009 : Int) * (272668857608698536519924858962091557250371266699255 : Int) * (9500565738452657334957148675713831431824210412723671538953447148677021538477 : Int) = (282722626574616872266130806380421122648265076362567240471020349695518295 : Int) * 4978359413857827431306401 * 1908372808923107535045232003493836237737846855105677 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P04LogY ^ 2) * q11EdgeS005G019082P04LogH3) = N3.frac (282722626574616872266130806380421122648265076362567240471020349695518295) (9500565738452657334957148675713831431824210412723671538953447148677021538477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9500565738452657334957148675713831431824210412723671538953447148677021538477 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (47502828692263286674785743378569157159121052063618357694767235743385107692385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9500565738452657334957148675713831431824210412723671538953447148677021538477 + (282722626574616872266130806380421122648265076362567240471020349695518295 : Int) * 5) * (47502828692263286674785743378569157159121052063618357694767235743385107692385 : Int) = (9501979351585530419318479329745733537437451738105484375155802250425499129952 : Int) * 5 * 9500565738452657334957148675713831431824210412723671538953447148677021538477 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082P04LogY ^ 2) * q11EdgeS005G019082P04LogH3)) = N3.frac (9501979351585530419318479329745733537437451738105484375155802250425499129952) (47502828692263286674785743378569157159121052063618357694767235743385107692385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47502828692263286674785743378569157159121052063618357694767235743385107692385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (47502828692263286674785743378569157159121052063618357694767235743385107692385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9501979351585530419318479329745733537437451738105484375155802250425499129952 : Int) * 47502828692263286674785743378569157159121052063618357694767235743385107692385 = (9501979351585530419318479329745733537437451738105484375155802250425499129952 : Int) * 47502828692263286674785743378569157159121052063618357694767235743385107692385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082P04LogY ^ 2) * q11EdgeS005G019082P04LogH3)) = q11EdgeS005G019082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P04LogY ^ 2) 2 3 q11EdgeS005G019082P04LogH3 q11EdgeS005G019082P04LogH2 q11EdgeS005G019082P04LogH3_exact hBridge32
theorem q11EdgeS005G019082P04LogH1_exact : hsum (q11EdgeS005G019082P04LogY ^ 2) 1 5 = q11EdgeS005G019082P04LogH1 := by
  have hBridge1 : q11EdgeS005G019082P04LogY = N3.frac (32200492497) (2231223748049) := by simp only [q11EdgeS005G019082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32200492497 : Int) * (32200492497 : Int) * (4978359413857827431306401 : Int) = (1036871717049353295009 : Int) * 2231223748049 * 2231223748049 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) = N3.frac (1036871717049353295009) (4978359413857827431306401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P04LogY ^ 2) = (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) := pow_two q11EdgeS005G019082P04LogY
  have hBridge8 : (q11EdgeS005G019082P04LogY ^ 2) = N3.frac (1036871717049353295009) (4978359413857827431306401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P04LogH1 = N3.frac (236515711405941580977374322431429764541759315838378643472646383891954408927964147100796664976641485089) (709458463215013929025827882914665008098672686337875693505424848178471875283472113433292709584968369155) := by simp only [q11EdgeS005G019082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P04LogH2 = N3.frac (9501979351585530419318479329745733537437451738105484375155802250425499129952) (47502828692263286674785743378569157159121052063618357694767235743385107692385) := by simp only [q11EdgeS005G019082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (47502828692263286674785743378569157159121052063618357694767235743385107692385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (236486154405004643008609294304888336032890895445958564501808282726157291761157371144430903194989456385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1036871717049353295009 : Int) * (9501979351585530419318479329745733537437451738105484375155802250425499129952 : Int) * (236486154405004643008609294304888336032890895445958564501808282726157291761157371144430903194989456385 : Int) = (9852333645645989588342708847142836289473464140026323612700388599039055602258652121920593884009568 : Int) * 4978359413857827431306401 * 47502828692263286674785743378569157159121052063618357694767235743385107692385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P04LogY ^ 2) * q11EdgeS005G019082P04LogH2) = N3.frac (9852333645645989588342708847142836289473464140026323612700388599039055602258652121920593884009568) (236486154405004643008609294304888336032890895445958564501808282726157291761157371144430903194989456385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (236486154405004643008609294304888336032890895445958564501808282726157291761157371144430903194989456385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (709458463215013929025827882914665008098672686337875693505424848178471875283472113433292709584968369155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 236486154405004643008609294304888336032890895445958564501808282726157291761157371144430903194989456385 + (9852333645645989588342708847142836289473464140026323612700388599039055602258652121920593884009568 : Int) * 3) * (709458463215013929025827882914665008098672686337875693505424848178471875283472113433292709584968369155 : Int) = (236515711405941580977374322431429764541759315838378643472646383891954408927964147100796664976641485089 : Int) * 3 * 236486154405004643008609294304888336032890895445958564501808282726157291761157371144430903194989456385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082P04LogY ^ 2) * q11EdgeS005G019082P04LogH2)) = N3.frac (236515711405941580977374322431429764541759315838378643472646383891954408927964147100796664976641485089) (709458463215013929025827882914665008098672686337875693505424848178471875283472113433292709584968369155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (709458463215013929025827882914665008098672686337875693505424848178471875283472113433292709584968369155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (709458463215013929025827882914665008098672686337875693505424848178471875283472113433292709584968369155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (236515711405941580977374322431429764541759315838378643472646383891954408927964147100796664976641485089 : Int) * 709458463215013929025827882914665008098672686337875693505424848178471875283472113433292709584968369155 = (236515711405941580977374322431429764541759315838378643472646383891954408927964147100796664976641485089 : Int) * 709458463215013929025827882914665008098672686337875693505424848178471875283472113433292709584968369155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082P04LogY ^ 2) * q11EdgeS005G019082P04LogH2)) = q11EdgeS005G019082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P04LogY ^ 2) 1 4 q11EdgeS005G019082P04LogH2 q11EdgeS005G019082P04LogH1 q11EdgeS005G019082P04LogH2_exact hBridge32
theorem q11EdgeS005G019082P04LogH0_exact : hsum (q11EdgeS005G019082P04LogY ^ 2) 0 6 = q11EdgeS005G019082P04LogH0 := by
  have hBridge1 : q11EdgeS005G019082P04LogY = N3.frac (32200492497) (2231223748049) := by simp only [q11EdgeS005G019082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32200492497 : Int) * (32200492497 : Int) * (4978359413857827431306401 : Int) = (1036871717049353295009 : Int) * 2231223748049 * 2231223748049 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) = N3.frac (1036871717049353295009) (4978359413857827431306401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P04LogY ^ 2) = (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) := pow_two q11EdgeS005G019082P04LogY
  have hBridge8 : (q11EdgeS005G019082P04LogY ^ 2) = N3.frac (1036871717049353295009) (4978359413857827431306401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P04LogH0 = N3.frac (1177394818513122131856971776190640917179420488550443997725977644207686746458390563808861997626673220854611031568719269791360652) (1177313073029190589203388780993023389042015655370658271788054957805701598905164892140180583077318605950809972617679061360820385) := by simp only [q11EdgeS005G019082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P04LogH1 = N3.frac (236515711405941580977374322431429764541759315838378643472646383891954408927964147100796664976641485089) (709458463215013929025827882914665008098672686337875693505424848178471875283472113433292709584968369155) := by simp only [q11EdgeS005G019082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (709458463215013929025827882914665008098672686337875693505424848178471875283472113433292709584968369155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1177313073029190589203388780993023389042015655370658271788054957805701598905164892140180583077318605950809972617679061360820385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1036871717049353295009 : Int) * (236515711405941580977374322431429764541759315838378643472646383891954408927964147100796664976641485089 : Int) * (1177313073029190589203388780993023389042015655370658271788054957805701598905164892140180583077318605950809972617679061360820385 : Int) = (81745483931542653582995197617528137404833179785725937922686401985147553225671668681414549354614903801058951040208430540267 : Int) * 4978359413857827431306401 * 709458463215013929025827882914665008098672686337875693505424848178471875283472113433292709584968369155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P04LogY ^ 2) * q11EdgeS005G019082P04LogH1) = N3.frac (81745483931542653582995197617528137404833179785725937922686401985147553225671668681414549354614903801058951040208430540267) (1177313073029190589203388780993023389042015655370658271788054957805701598905164892140180583077318605950809972617679061360820385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1177313073029190589203388780993023389042015655370658271788054957805701598905164892140180583077318605950809972617679061360820385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1177313073029190589203388780993023389042015655370658271788054957805701598905164892140180583077318605950809972617679061360820385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1177313073029190589203388780993023389042015655370658271788054957805701598905164892140180583077318605950809972617679061360820385 + (81745483931542653582995197617528137404833179785725937922686401985147553225671668681414549354614903801058951040208430540267 : Int) * 1) * (1177313073029190589203388780993023389042015655370658271788054957805701598905164892140180583077318605950809972617679061360820385 : Int) = (1177394818513122131856971776190640917179420488550443997725977644207686746458390563808861997626673220854611031568719269791360652 : Int) * 1 * 1177313073029190589203388780993023389042015655370658271788054957805701598905164892140180583077318605950809972617679061360820385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082P04LogY ^ 2) * q11EdgeS005G019082P04LogH1)) = N3.frac (1177394818513122131856971776190640917179420488550443997725977644207686746458390563808861997626673220854611031568719269791360652) (1177313073029190589203388780993023389042015655370658271788054957805701598905164892140180583077318605950809972617679061360820385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1177313073029190589203388780993023389042015655370658271788054957805701598905164892140180583077318605950809972617679061360820385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1177313073029190589203388780993023389042015655370658271788054957805701598905164892140180583077318605950809972617679061360820385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1177394818513122131856971776190640917179420488550443997725977644207686746458390563808861997626673220854611031568719269791360652 : Int) * 1177313073029190589203388780993023389042015655370658271788054957805701598905164892140180583077318605950809972617679061360820385 = (1177394818513122131856971776190640917179420488550443997725977644207686746458390563808861997626673220854611031568719269791360652 : Int) * 1177313073029190589203388780993023389042015655370658271788054957805701598905164892140180583077318605950809972617679061360820385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082P04LogY ^ 2) * q11EdgeS005G019082P04LogH1)) = q11EdgeS005G019082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P04LogY ^ 2) 0 5 q11EdgeS005G019082P04LogH1 q11EdgeS005G019082P04LogH0 q11EdgeS005G019082P04LogH1_exact hBridge32
theorem q11EdgeS005G019082P04LogP0_exact : (q11EdgeS005G019082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G019082P04LogP0 := by
  have hBridge1 : q11EdgeS005G019082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G019082P04LogP1_exact : (q11EdgeS005G019082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G019082P04LogP1 := by
  have hBridge1 : q11EdgeS005G019082P04LogP1 = N3.frac (1036871717049353295009) (4978359413857827431306401) := by simp only [q11EdgeS005G019082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P04LogY = N3.frac (32200492497) (2231223748049) := by simp only [q11EdgeS005G019082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32200492497 : Int) * (32200492497 : Int) * (4978359413857827431306401 : Int) = (1036871717049353295009 : Int) * 2231223748049 * 2231223748049 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) = N3.frac (1036871717049353295009) (4978359413857827431306401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P04LogY ^ 2) = (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) := pow_two q11EdgeS005G019082P04LogY
  have hBridge10 : (q11EdgeS005G019082P04LogY ^ 2) = N3.frac (1036871717049353295009) (4978359413857827431306401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1036871717049353295009 : Int) * (4978359413857827431306401 : Int) = (1036871717049353295009 : Int) * 1 * 4978359413857827431306401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P04LogP0 * (q11EdgeS005G019082P04LogY ^ 2)) = N3.frac (1036871717049353295009) (4978359413857827431306401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1036871717049353295009 : Int) * 4978359413857827431306401 = (1036871717049353295009 : Int) * 4978359413857827431306401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P04LogP0 * (q11EdgeS005G019082P04LogY ^ 2)) = q11EdgeS005G019082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P04LogY ^ 2) 0 q11EdgeS005G019082P04LogP0 q11EdgeS005G019082P04LogP1 q11EdgeS005G019082P04LogP0_exact hBridge19
theorem q11EdgeS005G019082P04LogP2_exact : (q11EdgeS005G019082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G019082P04LogP2 := by
  have hBridge1 : q11EdgeS005G019082P04LogP2 = N3.frac (1075102957616874160473614468634245384310081) (24784062453546851104483532512906964126465543572801) := by simp only [q11EdgeS005G019082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P04LogP1 = N3.frac (1036871717049353295009) (4978359413857827431306401) := by simp only [q11EdgeS005G019082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P04LogY = N3.frac (32200492497) (2231223748049) := by simp only [q11EdgeS005G019082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32200492497 : Int) * (32200492497 : Int) * (4978359413857827431306401 : Int) = (1036871717049353295009 : Int) * 2231223748049 * 2231223748049 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) = N3.frac (1036871717049353295009) (4978359413857827431306401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P04LogY ^ 2) = (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) := pow_two q11EdgeS005G019082P04LogY
  have hBridge10 : (q11EdgeS005G019082P04LogY ^ 2) = N3.frac (1036871717049353295009) (4978359413857827431306401) := hBridge9.trans hBridge8
  have hInt11 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (24784062453546851104483532512906964126465543572801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1036871717049353295009 : Int) * (1036871717049353295009 : Int) * (24784062453546851104483532512906964126465543572801 : Int) = (1075102957616874160473614468634245384310081 : Int) * 4978359413857827431306401 * 4978359413857827431306401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P04LogP1 * (q11EdgeS005G019082P04LogY ^ 2)) = N3.frac (1075102957616874160473614468634245384310081) (24784062453546851104483532512906964126465543572801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24784062453546851104483532512906964126465543572801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (24784062453546851104483532512906964126465543572801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1075102957616874160473614468634245384310081 : Int) * 24784062453546851104483532512906964126465543572801 = (1075102957616874160473614468634245384310081 : Int) * 24784062453546851104483532512906964126465543572801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P04LogP1 * (q11EdgeS005G019082P04LogY ^ 2)) = q11EdgeS005G019082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P04LogY ^ 2) 1 q11EdgeS005G019082P04LogP1 q11EdgeS005G019082P04LogP2 q11EdgeS005G019082P04LogP1_exact hBridge19
theorem q11EdgeS005G019082P04LogP3_exact : (q11EdgeS005G019082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G019082P04LogP3 := by
  have hBridge1 : q11EdgeS005G019082P04LogP3 = N3.frac (1114743849669046412375524181327116158659955236651029007525685729) (123383970629255290064378554230049758854859875489917812194200612320480799201) := by simp only [q11EdgeS005G019082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P04LogP2 = N3.frac (1075102957616874160473614468634245384310081) (24784062453546851104483532512906964126465543572801) := by simp only [q11EdgeS005G019082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P04LogY = N3.frac (32200492497) (2231223748049) := by simp only [q11EdgeS005G019082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32200492497 : Int) * (32200492497 : Int) * (4978359413857827431306401 : Int) = (1036871717049353295009 : Int) * 2231223748049 * 2231223748049 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) = N3.frac (1036871717049353295009) (4978359413857827431306401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P04LogY ^ 2) = (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) := pow_two q11EdgeS005G019082P04LogY
  have hBridge10 : (q11EdgeS005G019082P04LogY ^ 2) = N3.frac (1036871717049353295009) (4978359413857827431306401) := hBridge9.trans hBridge8
  have hInt11 : (24784062453546851104483532512906964126465543572801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (123383970629255290064378554230049758854859875489917812194200612320480799201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1075102957616874160473614468634245384310081 : Int) * (1036871717049353295009 : Int) * (123383970629255290064378554230049758854859875489917812194200612320480799201 : Int) = (1114743849669046412375524181327116158659955236651029007525685729 : Int) * 24784062453546851104483532512906964126465543572801 * 4978359413857827431306401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P04LogP2 * (q11EdgeS005G019082P04LogY ^ 2)) = N3.frac (1114743849669046412375524181327116158659955236651029007525685729) (123383970629255290064378554230049758854859875489917812194200612320480799201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123383970629255290064378554230049758854859875489917812194200612320480799201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (123383970629255290064378554230049758854859875489917812194200612320480799201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1114743849669046412375524181327116158659955236651029007525685729 : Int) * 123383970629255290064378554230049758854859875489917812194200612320480799201 = (1114743849669046412375524181327116158659955236651029007525685729 : Int) * 123383970629255290064378554230049758854859875489917812194200612320480799201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P04LogP2 * (q11EdgeS005G019082P04LogY ^ 2)) = q11EdgeS005G019082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P04LogY ^ 2) 2 q11EdgeS005G019082P04LogP2 q11EdgeS005G019082P04LogP3 q11EdgeS005G019082P04LogP2_exact hBridge19
theorem q11EdgeS005G019082P04LogP4_exact : (q11EdgeS005G019082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G019082P04LogP4 := by
  have hBridge1 : q11EdgeS005G019082P04LogP4 = N3.frac (1155846369476550317424684601273348583500242578279049397759136327222458341928358226561) (614249751701310761061322842350359314371145182976515751952748786301707251327681483492028319986985601) := by simp only [q11EdgeS005G019082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P04LogP3 = N3.frac (1114743849669046412375524181327116158659955236651029007525685729) (123383970629255290064378554230049758854859875489917812194200612320480799201) := by simp only [q11EdgeS005G019082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P04LogY = N3.frac (32200492497) (2231223748049) := by simp only [q11EdgeS005G019082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32200492497 : Int) * (32200492497 : Int) * (4978359413857827431306401 : Int) = (1036871717049353295009 : Int) * 2231223748049 * 2231223748049 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) = N3.frac (1036871717049353295009) (4978359413857827431306401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P04LogY ^ 2) = (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) := pow_two q11EdgeS005G019082P04LogY
  have hBridge10 : (q11EdgeS005G019082P04LogY ^ 2) = N3.frac (1036871717049353295009) (4978359413857827431306401) := hBridge9.trans hBridge8
  have hInt11 : (123383970629255290064378554230049758854859875489917812194200612320480799201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (614249751701310761061322842350359314371145182976515751952748786301707251327681483492028319986985601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1114743849669046412375524181327116158659955236651029007525685729 : Int) * (1036871717049353295009 : Int) * (614249751701310761061322842350359314371145182976515751952748786301707251327681483492028319986985601 : Int) = (1155846369476550317424684601273348583500242578279049397759136327222458341928358226561 : Int) * 123383970629255290064378554230049758854859875489917812194200612320480799201 * 4978359413857827431306401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P04LogP3 * (q11EdgeS005G019082P04LogY ^ 2)) = N3.frac (1155846369476550317424684601273348583500242578279049397759136327222458341928358226561) (614249751701310761061322842350359314371145182976515751952748786301707251327681483492028319986985601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (614249751701310761061322842350359314371145182976515751952748786301707251327681483492028319986985601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (614249751701310761061322842350359314371145182976515751952748786301707251327681483492028319986985601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1155846369476550317424684601273348583500242578279049397759136327222458341928358226561 : Int) * 614249751701310761061322842350359314371145182976515751952748786301707251327681483492028319986985601 = (1155846369476550317424684601273348583500242578279049397759136327222458341928358226561 : Int) * 614249751701310761061322842350359314371145182976515751952748786301707251327681483492028319986985601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P04LogP3 * (q11EdgeS005G019082P04LogY ^ 2)) = q11EdgeS005G019082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P04LogY ^ 2) 3 q11EdgeS005G019082P04LogP3 q11EdgeS005G019082P04LogP4 q11EdgeS005G019082P04LogP3_exact hBridge19
theorem q11EdgeS005G019082P04LogP5_exact : (q11EdgeS005G019082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G019082P04LogP5 := by
  have hBridge1 : q11EdgeS005G019082P04LogP5 = N3.frac (1198464409764411945722885541429250384378837501747484595971200336495914660638688629484782332735497092534049) (3057956033842053478450360470111749062446793910053657848800142747547276880273155564000469046954074301170934993812153406132001) := by simp only [q11EdgeS005G019082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P04LogP4 = N3.frac (1155846369476550317424684601273348583500242578279049397759136327222458341928358226561) (614249751701310761061322842350359314371145182976515751952748786301707251327681483492028319986985601) := by simp only [q11EdgeS005G019082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P04LogY = N3.frac (32200492497) (2231223748049) := by simp only [q11EdgeS005G019082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32200492497 : Int) * (32200492497 : Int) * (4978359413857827431306401 : Int) = (1036871717049353295009 : Int) * 2231223748049 * 2231223748049 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) = N3.frac (1036871717049353295009) (4978359413857827431306401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P04LogY ^ 2) = (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) := pow_two q11EdgeS005G019082P04LogY
  have hBridge10 : (q11EdgeS005G019082P04LogY ^ 2) = N3.frac (1036871717049353295009) (4978359413857827431306401) := hBridge9.trans hBridge8
  have hInt11 : (614249751701310761061322842350359314371145182976515751952748786301707251327681483492028319986985601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3057956033842053478450360470111749062446793910053657848800142747547276880273155564000469046954074301170934993812153406132001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1155846369476550317424684601273348583500242578279049397759136327222458341928358226561 : Int) * (1036871717049353295009 : Int) * (3057956033842053478450360470111749062446793910053657848800142747547276880273155564000469046954074301170934993812153406132001 : Int) = (1198464409764411945722885541429250384378837501747484595971200336495914660638688629484782332735497092534049 : Int) * 614249751701310761061322842350359314371145182976515751952748786301707251327681483492028319986985601 * 4978359413857827431306401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P04LogP4 * (q11EdgeS005G019082P04LogY ^ 2)) = N3.frac (1198464409764411945722885541429250384378837501747484595971200336495914660638688629484782332735497092534049) (3057956033842053478450360470111749062446793910053657848800142747547276880273155564000469046954074301170934993812153406132001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3057956033842053478450360470111749062446793910053657848800142747547276880273155564000469046954074301170934993812153406132001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3057956033842053478450360470111749062446793910053657848800142747547276880273155564000469046954074301170934993812153406132001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1198464409764411945722885541429250384378837501747484595971200336495914660638688629484782332735497092534049 : Int) * 3057956033842053478450360470111749062446793910053657848800142747547276880273155564000469046954074301170934993812153406132001 = (1198464409764411945722885541429250384378837501747484595971200336495914660638688629484782332735497092534049 : Int) * 3057956033842053478450360470111749062446793910053657848800142747547276880273155564000469046954074301170934993812153406132001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P04LogP4 * (q11EdgeS005G019082P04LogY ^ 2)) = q11EdgeS005G019082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P04LogY ^ 2) 4 q11EdgeS005G019082P04LogP4 q11EdgeS005G019082P04LogP5 q11EdgeS005G019082P04LogP4_exact hBridge19
theorem q11EdgeS005G019082P04LogP6_exact : (q11EdgeS005G019082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G019082P04LogP6 := by
  have hBridge1 : q11EdgeS005G019082P04LogP6 = N3.frac (1242653850374965547229889220482886745962693704622880265895925935742146620736832341452052403004576535327933453566227691674261441) (15223604208240932059251383281532856717876504153344804705186055888419232223517112628496707815441408359244660797668189440780215204874564680511682238401) := by simp only [q11EdgeS005G019082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P04LogP5 = N3.frac (1198464409764411945722885541429250384378837501747484595971200336495914660638688629484782332735497092534049) (3057956033842053478450360470111749062446793910053657848800142747547276880273155564000469046954074301170934993812153406132001) := by simp only [q11EdgeS005G019082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P04LogY = N3.frac (32200492497) (2231223748049) := by simp only [q11EdgeS005G019082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32200492497 : Int) * (32200492497 : Int) * (4978359413857827431306401 : Int) = (1036871717049353295009 : Int) * 2231223748049 * 2231223748049 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) = N3.frac (1036871717049353295009) (4978359413857827431306401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P04LogY ^ 2) = (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) := pow_two q11EdgeS005G019082P04LogY
  have hBridge10 : (q11EdgeS005G019082P04LogY ^ 2) = N3.frac (1036871717049353295009) (4978359413857827431306401) := hBridge9.trans hBridge8
  have hInt11 : (3057956033842053478450360470111749062446793910053657848800142747547276880273155564000469046954074301170934993812153406132001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15223604208240932059251383281532856717876504153344804705186055888419232223517112628496707815441408359244660797668189440780215204874564680511682238401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1198464409764411945722885541429250384378837501747484595971200336495914660638688629484782332735497092534049 : Int) * (1036871717049353295009 : Int) * (15223604208240932059251383281532856717876504153344804705186055888419232223517112628496707815441408359244660797668189440780215204874564680511682238401 : Int) = (1242653850374965547229889220482886745962693704622880265895925935742146620736832341452052403004576535327933453566227691674261441 : Int) * 3057956033842053478450360470111749062446793910053657848800142747547276880273155564000469046954074301170934993812153406132001 * 4978359413857827431306401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P04LogP5 * (q11EdgeS005G019082P04LogY ^ 2)) = N3.frac (1242653850374965547229889220482886745962693704622880265895925935742146620736832341452052403004576535327933453566227691674261441) (15223604208240932059251383281532856717876504153344804705186055888419232223517112628496707815441408359244660797668189440780215204874564680511682238401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15223604208240932059251383281532856717876504153344804705186055888419232223517112628496707815441408359244660797668189440780215204874564680511682238401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15223604208240932059251383281532856717876504153344804705186055888419232223517112628496707815441408359244660797668189440780215204874564680511682238401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1242653850374965547229889220482886745962693704622880265895925935742146620736832341452052403004576535327933453566227691674261441 : Int) * 15223604208240932059251383281532856717876504153344804705186055888419232223517112628496707815441408359244660797668189440780215204874564680511682238401 = (1242653850374965547229889220482886745962693704622880265895925935742146620736832341452052403004576535327933453566227691674261441 : Int) * 15223604208240932059251383281532856717876504153344804705186055888419232223517112628496707815441408359244660797668189440780215204874564680511682238401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P04LogP5 * (q11EdgeS005G019082P04LogY ^ 2)) = q11EdgeS005G019082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P04LogY ^ 2) 5 q11EdgeS005G019082P04LogP5 q11EdgeS005G019082P04LogP6 q11EdgeS005G019082P04LogP5_exact hBridge19
def q11EdgeS005G019082P04LogPositive : QI := ⟨((15868993079 : Rat) / 549755813888), ((1983624135 : Rat) / 68719476736)⟩
theorem q11EdgeS005G019082P04LogPositive_exact : logPos q11EdgeS005G019082P04LogArgument q11EdgeS005G019082P04LogK = q11EdgeS005G019082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G019082P04LogArgument q11EdgeS005G019082P04LogK q11EdgeS005G019082P04LogDown q11EdgeS005G019082P04LogUp q11EdgeS005G019082P04LogY q11EdgeS005G019082P04LogH0 q11EdgeS005G019082P04LogP6 q11EdgeS005G019082P04LogPositive
    q11EdgeS005G019082P04LogDown_exact q11EdgeS005G019082P04LogUp_exact q11EdgeS005G019082P04LogY_exact q11EdgeS005G019082P04LogH0_exact q11EdgeS005G019082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P04LogDown = N3.frac (1131712120273) (1099511627776) := by simp only [q11EdgeS005G019082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082P04LogUp = N3.frac (565856060137) (549755813888) := by simp only [q11EdgeS005G019082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082P04LogY = N3.frac (32200492497) (2231223748049) := by simp only [q11EdgeS005G019082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G019082P04LogH0 = N3.frac (1177394818513122131856971776190640917179420488550443997725977644207686746458390563808861997626673220854611031568719269791360652) (1177313073029190589203388780993023389042015655370658271788054957805701598905164892140180583077318605950809972617679061360820385) := by simp only [q11EdgeS005G019082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082P04LogP6 = N3.frac (1242653850374965547229889220482886745962693704622880265895925935742146620736832341452052403004576535327933453566227691674261441) (15223604208240932059251383281532856717876504153344804705186055888419232223517112628496707815441408359244660797668189440780215204874564680511682238401) := by simp only [q11EdgeS005G019082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1131712120273 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G019082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2231223748049 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2231223748049 ≤ (32200492497 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G019082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1177313073029190589203388780993023389042015655370658271788054957805701598905164892140180583077318605950809972617679061360820385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2626848887431276680427143789099370858218646446113855245519308899902834070211254085545382541685469042330489942431384935008877913781183178865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32200492497 : Int) * (1177394818513122131856971776190640917179420488550443997725977644207686746458390563808861997626673220854611031568719269791360652 : Int) * (2626848887431276680427143789099370858218646446113855245519308899902834070211254085545382541685469042330489942431384935008877913781183178865 : Int) = (37912693019538465902905064356367496095257127844376646354794028194299352589059746672622860496686122855199726449881974986816027430147028044 : Int) * 2231223748049 * 1177313073029190589203388780993023389042015655370658271788054957805701598905164892140180583077318605950809972617679061360820385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogH0) = N3.frac (37912693019538465902905064356367496095257127844376646354794028194299352589059746672622860496686122855199726449881974986816027430147028044) (2626848887431276680427143789099370858218646446113855245519308899902834070211254085545382541685469042330489942431384935008877913781183178865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2626848887431276680427143789099370858218646446113855245519308899902834070211254085545382541685469042330489942431384935008877913781183178865 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2626848887431276680427143789099370858218646446113855245519308899902834070211254085545382541685469042330489942431384935008877913781183178865 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (37912693019538465902905064356367496095257127844376646354794028194299352589059746672622860496686122855199726449881974986816027430147028044 : Int) * (2626848887431276680427143789099370858218646446113855245519308899902834070211254085545382541685469042330489942431384935008877913781183178865 : Int) = (75825386039076931805810128712734992190514255688753292709588056388598705178119493345245720993372245710399452899763949973632054860294056088 : Int) * 1 * 2626848887431276680427143789099370858218646446113855245519308899902834070211254085545382541685469042330489942431384935008877913781183178865 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogH0)) = N3.frac (75825386039076931805810128712734992190514255688753292709588056388598705178119493345245720993372245710399452899763949973632054860294056088) (2626848887431276680427143789099370858218646446113855245519308899902834070211254085545382541685469042330489942431384935008877913781183178865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (15223604208240932059251383281532856717876504153344804705186055888419232223517112628496707815441408359244660797668189440780215204874564680511682238401 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (33967267240325861522460035150509597532002502177339510594147162087250345855570768160044894536426410116669031523564875683517397096265044621358551871095181176629649 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32200492497 : Int) * (1242653850374965547229889220482886745962693704622880265895925935742146620736832341452052403004576535327933453566227691674261441 : Int) * (33967267240325861522460035150509597532002502177339510594147162087250345855570768160044894536426410116669031523564875683517397096265044621358551871095181176629649 : Int) = (40014065985367238740209546978300373380272463677618190216511128076732696387710274422473755488199686982489376606074612678350684898936908177 : Int) * 2231223748049 * 15223604208240932059251383281532856717876504153344804705186055888419232223517112628496707815441408359244660797668189440780215204874564680511682238401 := by decide +kernel
  have hBridge31 : (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogP6) = N3.frac (40014065985367238740209546978300373380272463677618190216511128076732696387710274422473755488199686982489376606074612678350684898936908177) (33967267240325861522460035150509597532002502177339510594147162087250345855570768160044894536426410116669031523564875683517397096265044621358551871095181176629649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2231223748049 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (32200492497 : Int) * (32200492497 : Int) * (4978359413857827431306401 : Int) = (1036871717049353295009 : Int) * 2231223748049 * 2231223748049 := by decide +kernel
  have hBridge36 : (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) = N3.frac (1036871717049353295009) (4978359413857827431306401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G019082P04LogY ^ 2) = (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogY) := pow_two q11EdgeS005G019082P04LogY
  have hBridge38 : (q11EdgeS005G019082P04LogY ^ 2) = N3.frac (1036871717049353295009) (4978359413857827431306401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 4978359413857827431306401 - (1036871717049353295009 : Int) * 1) * (4978359413857827431306401 : Int) = (4977322542140778078011392 : Int) * 1 * 4978359413857827431306401 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G019082P04LogY ^ 2)) = N3.frac (4977322542140778078011392) (4978359413857827431306401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33967267240325861522460035150509597532002502177339510594147162087250345855570768160044894536426410116669031523564875683517397096265044621358551871095181176629649 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4978359413857827431306401 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (33960192681062640610202315638550553444758513567390471676131082116093904117199109081089816567804968521481735102832941307851799921667269024452904655871013403230208 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4977322542140778078011392 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (40014065985367238740209546978300373380272463677618190216511128076732696387710274422473755488199686982489376606074612678350684898936908177 : Int) * 4978359413857827431306401 * (33960192681062640610202315638550553444758513567390471676131082116093904117199109081089816567804968521481735102832941307851799921667269024452904655871013403230208 : Int) = (40014065985367238740209546978300373380272463677618190216511128076732696387710274422473755488199686982489376606074612678350684898936908177 : Int) * 33967267240325861522460035150509597532002502177339510594147162087250345855570768160044894536426410116669031523564875683517397096265044621358551871095181176629649 * (4977322542140778078011392 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogP6) / ((1 : Rat) - (q11EdgeS005G019082P04LogY ^ 2))) = N3.frac (40014065985367238740209546978300373380272463677618190216511128076732696387710274422473755488199686982489376606074612678350684898936908177) (33960192681062640610202315638550553444758513567390471676131082116093904117199109081089816567804968521481735102832941307851799921667269024452904655871013403230208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (33960192681062640610202315638550553444758513567390471676131082116093904117199109081089816567804968521481735102832941307851799921667269024452904655871013403230208 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (16980096340531320305101157819275276722379256783695235838065541058046952058599554540544908283902484260740867551416470653925899960833634512226452327935506701615104 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (40014065985367238740209546978300373380272463677618190216511128076732696387710274422473755488199686982489376606074612678350684898936908177 : Int) * (16980096340531320305101157819275276722379256783695235838065541058046952058599554540544908283902484260740867551416470653925899960833634512226452327935506701615104 : Int) = (40014065985367238740209546978300373380272463677618190216511128076732696387710274422473755488199686982489376606074612678350684898936908177 : Int) * 1 * 33960192681062640610202315638550553444758513567390471676131082116093904117199109081089816567804968521481735102832941307851799921667269024452904655871013403230208 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogP6) / ((1 : Rat) - (q11EdgeS005G019082P04LogY ^ 2)))) = N3.frac (40014065985367238740209546978300373380272463677618190216511128076732696387710274422473755488199686982489376606074612678350684898936908177) (16980096340531320305101157819275276722379256783695235838065541058046952058599554540544908283902484260740867551416470653925899960833634512226452327935506701615104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G019082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G019082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G019082P04LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G019082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((565856060137 : Int) * 1099511627776 - (1131712120273 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G019082P04LogUp - q11EdgeS005G019082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1131712120273 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1131712120273 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1131712120273 : Int) = (1 : Int) * 1099511627776 * (1131712120273 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G019082P04LogUp - q11EdgeS005G019082P04LogDown) / q11EdgeS005G019082P04LogDown) = N3.frac (1) (1131712120273) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2626848887431276680427143789099370858218646446113855245519308899902834070211254085545382541685469042330489942431384935008877913781183178865 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (16980096340531320305101157819275276722379256783695235838065541058046952058599554540544908283902484260740867551416470653925899960833634512226452327935506701615104 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((75825386039076931805810128712734992190514255688753292709588056388598705178119493345245720993372245710399452899763949973632054860294056088 : Int) * 16980096340531320305101157819275276722379256783695235838065541058046952058599554540544908283902484260740867551416470653925899960833634512226452327935506701615104 - (40014065985367238740209546978300373380272463677618190216511128076732696387710274422473755488199686982489376606074612678350684898936908177 : Int) * 2626848887431276680427143789099370858218646446113855245519308899902834070211254085545382541685469042330489942431384935008877913781183178865) * (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 : Int) = (26957671657058875547162699681037483563460988383645092297939405426038655523520695699638189845000171040542066478139052652739698682024697924583912697749223380832729 : Int) * 2626848887431276680427143789099370858218646446113855245519308899902834070211254085545382541685469042330489942431384935008877913781183178865 * 16980096340531320305101157819275276722379256783695235838065541058046952058599554540544908283902484260740867551416470653925899960833634512226452327935506701615104 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogP6) / ((1 : Rat) - (q11EdgeS005G019082P04LogY ^ 2))))) = N3.frac (26957671657058875547162699681037483563460988383645092297939405426038655523520695699638189845000171040542066478139052652739698682024697924583912697749223380832729) (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G019082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((26957671657058875547162699681037483563460988383645092297939405426038655523520695699638189845000171040542066478139052652739698682024697924583912697749223380832729 : Int) * 1 + (0 : Int) * 933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720) * (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 : Int) = (26957671657058875547162699681037483563460988383645092297939405426038655523520695699638189845000171040542066478139052652739698682024697924583912697749223380832729 : Int) * 933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogP6) / ((1 : Rat) - (q11EdgeS005G019082P04LogY ^ 2))))) + ((q11EdgeS005G019082P04LogK : Rat) * L2.lo)) = N3.frac (26957671657058875547162699681037483563460988383645092297939405426038655523520695699638189845000171040542066478139052652739698682024697924583912697749223380832729) (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2626848887431276680427143789099370858218646446113855245519308899902834070211254085545382541685469042330489942431384935008877913781183178865 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (16980096340531320305101157819275276722379256783695235838065541058046952058599554540544908283902484260740867551416470653925899960833634512226452327935506701615104 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((75825386039076931805810128712734992190514255688753292709588056388598705178119493345245720993372245710399452899763949973632054860294056088 : Int) * 16980096340531320305101157819275276722379256783695235838065541058046952058599554540544908283902484260740867551416470653925899960833634512226452327935506701615104 + (40014065985367238740209546978300373380272463677618190216511128076732696387710274422473755488199686982489376606074612678350684898936908177 : Int) * 2626848887431276680427143789099370858218646446113855245519308899902834070211254085545382541685469042330489942431384935008877913781183178865) * (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 : Int) = (26957671657058875547167101228295873959722411433812705339011235397043193524444511923726630441602819170728538591242754618307772513451366131978531273088106440732199 : Int) * 2626848887431276680427143789099370858218646446113855245519308899902834070211254085545382541685469042330489942431384935008877913781183178865 * 16980096340531320305101157819275276722379256783695235838065541058046952058599554540544908283902484260740867551416470653925899960833634512226452327935506701615104 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogP6) / ((1 : Rat) - (q11EdgeS005G019082P04LogY ^ 2))))) = N3.frac (26957671657058875547167101228295873959722411433812705339011235397043193524444511923726630441602819170728538591242754618307772513451366131978531273088106440732199) (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1131712120273 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((26957671657058875547167101228295873959722411433812705339011235397043193524444511923726630441602819170728538591242754618307772513451366131978531273088106440732199 : Int) * 1131712120273 + (1 : Int) * 933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720) * (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 : Int) = (26957671657884090088921711974075953567301570775909128785206116097165413941293291619947661142114914573908310660196712574067294965188981938833618044537559672204839 : Int) * 933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 * 1131712120273 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogP6) / ((1 : Rat) - (q11EdgeS005G019082P04LogY ^ 2))))) + ((q11EdgeS005G019082P04LogUp - q11EdgeS005G019082P04LogDown) / q11EdgeS005G019082P04LogDown)) = N3.frac (26957671657884090088921711974075953567301570775909128785206116097165413941293291619947661142114914573908310660196712574067294965188981938833618044537559672204839) (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G019082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((26957671657884090088921711974075953567301570775909128785206116097165413941293291619947661142114914573908310660196712574067294965188981938833618044537559672204839 : Int) * 1 + (0 : Int) * 933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720) * (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 : Int) = (26957671657884090088921711974075953567301570775909128785206116097165413941293291619947661142114914573908310660196712574067294965188981938833618044537559672204839 : Int) * 933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogP6) / ((1 : Rat) - (q11EdgeS005G019082P04LogY ^ 2))))) + ((q11EdgeS005G019082P04LogUp - q11EdgeS005G019082P04LogDown) / q11EdgeS005G019082P04LogDown)) + ((q11EdgeS005G019082P04LogK : Rat) * L2.hi)) = N3.frac (26957671657884090088921711974075953567301570775909128785206116097165413941293291619947661142114914573908310660196712574067294965188981938833618044537559672204839) (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 : Nat) := by decide +kernel
  have hInt113 : (31737986158 : Int) * 933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 ≤ (26957671657058875547162699681037483563460988383645092297939405426038655523520695699638189845000171040542066478139052652739698682024697924583912697749223380832729 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (26957671657058875547162699681037483563460988383645092297939405426038655523520695699638189845000171040542066478139052652739698682024697924583912697749223380832729 : Int) * 1099511627776 < ((31737986158 : Int)+1) * 933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogP6) / ((1 : Rat) - (q11EdgeS005G019082P04LogY ^ 2))))) + ((q11EdgeS005G019082P04LogK : Rat) * L2.lo))) = N3.frac (31737986158) 1099511627776 := root129_rdn_cert (31737986158 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 : Nat) := by decide +kernel
  have hInt117 : ((31737986160 : Int)-1) * 933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 < (26957671657884090088921711974075953567301570775909128785206116097165413941293291619947661142114914573908310660196712574067294965188981938833618044537559672204839 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (26957671657884090088921711974075953567301570775909128785206116097165413941293291619947661142114914573908310660196712574067294965188981938833618044537559672204839 : Int) * 1099511627776 ≤ (31737986160 : Int) * 933905298729222616780563680060140219730859123103237971093604758192582363222975499729969955614636634340747715327905885965924497845849898172454878036452868588830720 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogP6) / ((1 : Rat) - (q11EdgeS005G019082P04LogY ^ 2))))) + ((q11EdgeS005G019082P04LogUp - q11EdgeS005G019082P04LogDown) / q11EdgeS005G019082P04LogDown)) + ((q11EdgeS005G019082P04LogK : Rat) * L2.hi))) = N3.frac (31737986160) 1099511627776 := root129_rup_cert (31737986160 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G019082P04LogPositive.lo = N3.frac (15868993079) (549755813888) := by simp only [q11EdgeS005G019082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G019082P04LogPositive.hi = N3.frac (1983624135) (68719476736) := by simp only [q11EdgeS005G019082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (31737986158 : Int) * 549755813888 = (15868993079 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogP6) / ((1 : Rat) - (q11EdgeS005G019082P04LogY ^ 2))))) + ((q11EdgeS005G019082P04LogK : Rat) * L2.lo))) = q11EdgeS005G019082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (31737986160 : Int) * 68719476736 = (1983624135 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082P04LogY * q11EdgeS005G019082P04LogP6) / ((1 : Rat) - (q11EdgeS005G019082P04LogY ^ 2))))) + ((q11EdgeS005G019082P04LogUp - q11EdgeS005G019082P04LogDown) / q11EdgeS005G019082P04LogDown)) + ((q11EdgeS005G019082P04LogK : Rat) * L2.hi))) = q11EdgeS005G019082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G019082P04LogValue : QI := ⟨((15868993079 : Rat) / 549755813888), ((1983624135 : Rat) / 68719476736)⟩
theorem q11EdgeS005G019082P04LogValue_exact : logI q11EdgeS005G019082P04LogArgument = q11EdgeS005G019082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G019082P04LogArgument q11EdgeS005G019082P04LogK q11EdgeS005G019082P04LogPositive q11EdgeS005G019082P04LogValue q11EdgeS005G019082P04LogK_exact q11EdgeS005G019082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P04LogArgument = N3.frac (116215977906211849098832402294543105673641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 112909296235436908513360843341366025000000 < (116215977906211849098832402294543105673641 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G019082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P04LogPositive.lo = N3.frac (15868993079) (549755813888) := by simp only [q11EdgeS005G019082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G019082P04LogPositive.hi = N3.frac (1983624135) (68719476736) := by simp only [q11EdgeS005G019082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G019082P04LogValue.lo = N3.frac (15868993079) (549755813888) := by simp only [q11EdgeS005G019082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G019082P04LogValue.hi = N3.frac (1983624135) (68719476736) := by simp only [q11EdgeS005G019082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (15868993079 : Int) * 549755813888 = (15868993079 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082P04LogPositive.lo = q11EdgeS005G019082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1983624135 : Int) * 68719476736 = (1983624135 : Int) * 68719476736 := by decide +kernel
  have hBridge20 : q11EdgeS005G019082P04LogPositive.hi = q11EdgeS005G019082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G019082P04AtanMagnitude : Rat := ((102750635890986964621 : Rat) / 325051203243750000000)
def q11EdgeS005G019082P04AtanReduced : Rat := ((102750635890986964621 : Rat) / 325051203243750000000)
def q11EdgeS005G019082P04AtanRatio : Rat := ((85951340320197858484 : Rat) / 1402955448865986964621)
def q11EdgeS005G019082P04AtanDown : Rat := ((67361011485 : Rat) / 1099511627776)
def q11EdgeS005G019082P04AtanUp : Rat := ((33680505743 : Rat) / 549755813888)
def q11EdgeS005G019082P04AtanIndex : Nat := 1
theorem q11EdgeS005G019082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G019082P04AtanArgument = q11EdgeS005G019082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G019082P04AtanArgument = N3.frac (-102750635890986964621) (325051203243750000000) := by simp only [q11EdgeS005G019082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-102750635890986964621 : Int) * 1 < (0 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G019082P04AtanArgument) = N3.frac (102750635890986964621) (325051203243750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-102750635890986964621) (325051203243750000000))
  have hBridge8 : q11EdgeS005G019082P04AtanMagnitude = N3.frac (102750635890986964621) (325051203243750000000) := by simp only [q11EdgeS005G019082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (102750635890986964621 : Int) * 325051203243750000000 = (102750635890986964621 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G019082P04AtanArgument) = q11EdgeS005G019082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G019082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G019082P04AtanMagnitude = q11EdgeS005G019082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G019082P04AtanMagnitude = N3.frac (102750635890986964621) (325051203243750000000) := by simp only [q11EdgeS005G019082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (102750635890986964621 : Int) * 1 ≤ (1 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082P04AtanReduced = N3.frac (102750635890986964621) (325051203243750000000) := by simp only [q11EdgeS005G019082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (102750635890986964621 : Int) * 325051203243750000000 = (102750635890986964621 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082P04AtanMagnitude = q11EdgeS005G019082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082P04AtanIndex_exact : atIdx q11EdgeS005G019082P04AtanReduced = q11EdgeS005G019082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G019082P04AtanReduced = N3.frac (102750635890986964621) (325051203243750000000) := by simp only [q11EdgeS005G019082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 325051203243750000000 ≤ (102750635890986964621 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (102750635890986964621 : Int) * 8 < (3 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G019082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G019082P04AtanIndex]
theorem q11EdgeS005G019082P04AtanRatio_exact : (q11EdgeS005G019082P04AtanReduced - (q11EdgeS005G019082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G019082P04AtanReduced * ((q11EdgeS005G019082P04AtanIndex : Rat) / 4)) = q11EdgeS005G019082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G019082P04AtanReduced = N3.frac (102750635890986964621) (325051203243750000000) := by simp only [q11EdgeS005G019082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G019082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G019082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G019082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G019082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((102750635890986964621 : Int) * 4 - (1 : Int) * 325051203243750000000) * (325051203243750000000 : Int) = (21487835080049464621 : Int) * 325051203243750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G019082P04AtanReduced - ((q11EdgeS005G019082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (21487835080049464621) (325051203243750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1300204812975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (102750635890986964621 : Int) * (1 : Int) * (1300204812975000000000 : Int) = (102750635890986964621 : Int) * 325051203243750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P04AtanReduced * ((q11EdgeS005G019082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (102750635890986964621) (1300204812975000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1300204812975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1300204812975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1300204812975000000000 + (102750635890986964621 : Int) * 1) * (1300204812975000000000 : Int) = (1402955448865986964621 : Int) * 1 * 1300204812975000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G019082P04AtanReduced * ((q11EdgeS005G019082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1402955448865986964621) (1300204812975000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1300204812975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1402955448865986964621 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1402955448865986964621 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (21487835080049464621 : Int) * 1300204812975000000000 * (1402955448865986964621 : Int) = (85951340320197858484 : Int) * 325051203243750000000 * (1402955448865986964621 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G019082P04AtanReduced - ((q11EdgeS005G019082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082P04AtanReduced * ((q11EdgeS005G019082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (85951340320197858484) (1402955448865986964621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G019082P04AtanRatio = N3.frac (85951340320197858484) (1402955448865986964621) := by simp only [q11EdgeS005G019082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1402955448865986964621 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1402955448865986964621 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (85951340320197858484 : Int) * 1402955448865986964621 = (85951340320197858484 : Int) * 1402955448865986964621 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G019082P04AtanReduced - ((q11EdgeS005G019082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082P04AtanReduced * ((q11EdgeS005G019082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G019082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G019082P04AtanDown_exact : rdn q11EdgeS005G019082P04AtanRatio = q11EdgeS005G019082P04AtanDown := by
  have hBridge1 : q11EdgeS005G019082P04AtanRatio = N3.frac (85951340320197858484) (1402955448865986964621) := by simp only [q11EdgeS005G019082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1402955448865986964621 : Nat) := by decide +kernel
  have hInt3 : (67361011485 : Int) * 1402955448865986964621 ≤ (85951340320197858484 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (85951340320197858484 : Int) * 1099511627776 < ((67361011485 : Int)+1) * 1402955448865986964621 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G019082P04AtanRatio) = N3.frac (67361011485) 1099511627776 := root129_rdn_cert (67361011485 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082P04AtanDown = N3.frac (67361011485) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (67361011485 : Int) * 1099511627776 = (67361011485 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G019082P04AtanRatio) = q11EdgeS005G019082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G019082P04AtanUp_exact : rup q11EdgeS005G019082P04AtanRatio = q11EdgeS005G019082P04AtanUp := by
  have hBridge1 : q11EdgeS005G019082P04AtanRatio = N3.frac (85951340320197858484) (1402955448865986964621) := by simp only [q11EdgeS005G019082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1402955448865986964621 : Nat) := by decide +kernel
  have hInt3 : ((67361011486 : Int)-1) * 1402955448865986964621 < (85951340320197858484 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (85951340320197858484 : Int) * 1099511627776 ≤ (67361011486 : Int) * 1402955448865986964621 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G019082P04AtanRatio) = N3.frac (67361011486) 1099511627776 := root129_rup_cert (67361011486 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082P04AtanUp = N3.frac (33680505743) (549755813888) := by simp only [q11EdgeS005G019082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (67361011486 : Int) * 549755813888 = (33680505743 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G019082P04AtanRatio) = q11EdgeS005G019082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G019082P04AtanH0 : Rat := ((198585036617419451303889828753798788206688138462495009191675727604902951538423930338391552504378657117454012694163777398177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G019082P04AtanH1 : Rat := ((164101602826005227707087331383668777706702929308179716861655620217921805513613627548669444022491957 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G019082P04AtanH2 : Rat := ((135683549005409390063841843829088970472453420930871474523042695130915097877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G019082P04AtanH3 : Rat := ((16029730564905010352197443302474945194474232848311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G019082P04AtanH4 : Rat := ((13257346462946380204620911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G019082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082P04AtanP1 : Rat := ((4537505868282301905225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G019082P04AtanP2 : Rat := ((20588959504696326527091729086293664882300625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G019082P04AtanP3 : Rat := ((93422524574386257669498927016980485474064865307688641818708265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G019082P04AtanP4 : Rat := ((423905253486025203352190008734410003948044905122240786570932456880054139934392875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G019082P04AtanP5 : Rat := ((1923472575288536076900446923102047942574090259250503675004404556895079459292030250106981594913939453603515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G019082P04AtanP6 : Rat := ((8727768097851804214717468154008230581292958777398758778195581970751970523542007227279839583953533390040880171529755452695556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G019082P04AtanH6_exact : hsum (-q11EdgeS005G019082P04AtanDown ^ 2) 6 0 = q11EdgeS005G019082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G019082P04AtanDown = N3.frac (67361011485) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67361011485 : Int) * (67361011485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4537505868282301905225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P04AtanDown ^ 2) = (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) := pow_two q11EdgeS005G019082P04AtanDown
  have hBridge8 : (q11EdgeS005G019082P04AtanDown ^ 2) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P04AtanDown ^ 2)) = N3.frac (-4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G019082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G019082P04AtanH5_exact : hsum (-q11EdgeS005G019082P04AtanDown ^ 2) 5 1 = q11EdgeS005G019082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G019082P04AtanDown = N3.frac (67361011485) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67361011485 : Int) * (67361011485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4537505868282301905225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P04AtanDown ^ 2) = (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) := pow_two q11EdgeS005G019082P04AtanDown
  have hBridge8 : (q11EdgeS005G019082P04AtanDown ^ 2) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P04AtanDown ^ 2)) = N3.frac (-4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4537505868282301905225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P04AtanDown ^ 2)) * q11EdgeS005G019082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082P04AtanDown ^ 2)) * q11EdgeS005G019082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082P04AtanDown ^ 2)) * q11EdgeS005G019082P04AtanH6)) = q11EdgeS005G019082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P04AtanDown ^ 2) 5 0 q11EdgeS005G019082P04AtanH6 q11EdgeS005G019082P04AtanH5 q11EdgeS005G019082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4d8f4d80a6c096e6 : q11EdgeS005G019082P04AtanH4 = N3.frac (13257346462946380204620911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G019082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P04AtanH4_exact : hsum (-q11EdgeS005G019082P04AtanDown ^ 2) 4 2 = q11EdgeS005G019082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G019082P04AtanDown = N3.frac (67361011485) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67361011485 : Int) * (67361011485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4537505868282301905225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P04AtanDown ^ 2) = (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) := pow_two q11EdgeS005G019082P04AtanDown
  have hBridge8 : (q11EdgeS005G019082P04AtanDown ^ 2) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P04AtanDown ^ 2)) = N3.frac (-4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P04AtanH4 = N3.frac (13257346462946380204620911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d8f4d80a6c096e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4537505868282301905225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4537505868282301905225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P04AtanDown ^ 2)) * q11EdgeS005G019082P04AtanH5) = N3.frac (-4537505868282301905225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4537505868282301905225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13257346462946380204620911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082P04AtanDown ^ 2)) * q11EdgeS005G019082P04AtanH5)) = N3.frac (13257346462946380204620911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13257346462946380204620911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13257346462946380204620911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082P04AtanDown ^ 2)) * q11EdgeS005G019082P04AtanH5)) = q11EdgeS005G019082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P04AtanDown ^ 2) 4 1 q11EdgeS005G019082P04AtanH5 q11EdgeS005G019082P04AtanH4 q11EdgeS005G019082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e05af827ab041151 : q11EdgeS005G019082P04AtanH3 = N3.frac (16029730564905010352197443302474945194474232848311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G019082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P04AtanH3_exact : hsum (-q11EdgeS005G019082P04AtanDown ^ 2) 3 3 = q11EdgeS005G019082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G019082P04AtanDown = N3.frac (67361011485) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67361011485 : Int) * (67361011485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4537505868282301905225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P04AtanDown ^ 2) = (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) := pow_two q11EdgeS005G019082P04AtanDown
  have hBridge8 : (q11EdgeS005G019082P04AtanDown ^ 2) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P04AtanDown ^ 2)) = N3.frac (-4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P04AtanH3 = N3.frac (16029730564905010352197443302474945194474232848311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e05af827ab041151
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P04AtanH4 = N3.frac (13257346462946380204620911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d8f4d80a6c096e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4537505868282301905225 : Int) * (13257346462946380204620911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6683920819274535434727122486309717391575017775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P04AtanDown ^ 2)) * q11EdgeS005G019082P04AtanH4) = N3.frac (-6683920819274535434727122486309717391575017775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6683920819274535434727122486309717391575017775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16029730564905010352197443302474945194474232848311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082P04AtanDown ^ 2)) * q11EdgeS005G019082P04AtanH4)) = N3.frac (16029730564905010352197443302474945194474232848311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16029730564905010352197443302474945194474232848311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16029730564905010352197443302474945194474232848311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082P04AtanDown ^ 2)) * q11EdgeS005G019082P04AtanH4)) = q11EdgeS005G019082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P04AtanDown ^ 2) 3 2 q11EdgeS005G019082P04AtanH4 q11EdgeS005G019082P04AtanH3 q11EdgeS005G019082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2574159aa6efad4f : q11EdgeS005G019082P04AtanH2 = N3.frac (135683549005409390063841843829088970472453420930871474523042695130915097877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G019082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P04AtanH2_exact : hsum (-q11EdgeS005G019082P04AtanDown ^ 2) 2 4 = q11EdgeS005G019082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G019082P04AtanDown = N3.frac (67361011485) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67361011485 : Int) * (67361011485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4537505868282301905225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P04AtanDown ^ 2) = (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) := pow_two q11EdgeS005G019082P04AtanDown
  have hBridge8 : (q11EdgeS005G019082P04AtanDown ^ 2) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P04AtanDown ^ 2)) = N3.frac (-4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P04AtanH2 = N3.frac (135683549005409390063841843829088970472453420930871474523042695130915097877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2574159aa6efad4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P04AtanH3 = N3.frac (16029730564905010352197443302474945194474232848311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e05af827ab041151
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4537505868282301905225 : Int) * (16029730564905010352197443302474945194474232848311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-72734996505240662814412745623151049252567825710237050464196473723324975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P04AtanDown ^ 2)) * q11EdgeS005G019082P04AtanH3) = N3.frac (-72734996505240662814412745623151049252567825710237050464196473723324975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-72734996505240662814412745623151049252567825710237050464196473723324975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135683549005409390063841843829088970472453420930871474523042695130915097877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082P04AtanDown ^ 2)) * q11EdgeS005G019082P04AtanH3)) = N3.frac (135683549005409390063841843829088970472453420930871474523042695130915097877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135683549005409390063841843829088970472453420930871474523042695130915097877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135683549005409390063841843829088970472453420930871474523042695130915097877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082P04AtanDown ^ 2)) * q11EdgeS005G019082P04AtanH3)) = q11EdgeS005G019082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P04AtanDown ^ 2) 2 3 q11EdgeS005G019082P04AtanH3 q11EdgeS005G019082P04AtanH2 q11EdgeS005G019082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3d916a0fd48c78fa : q11EdgeS005G019082P04AtanH1 = N3.frac (164101602826005227707087331383668777706702929308179716861655620217921805513613627548669444022491957) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G019082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P04AtanH1_exact : hsum (-q11EdgeS005G019082P04AtanDown ^ 2) 1 5 = q11EdgeS005G019082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G019082P04AtanDown = N3.frac (67361011485) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67361011485 : Int) * (67361011485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4537505868282301905225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P04AtanDown ^ 2) = (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) := pow_two q11EdgeS005G019082P04AtanDown
  have hBridge8 : (q11EdgeS005G019082P04AtanDown ^ 2) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P04AtanDown ^ 2)) = N3.frac (-4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P04AtanH1 = N3.frac (164101602826005227707087331383668777706702929308179716861655620217921805513613627548669444022491957) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3d916a0fd48c78fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P04AtanH2 = N3.frac (135683549005409390063841843829088970472453420930871474523042695130915097877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2574159aa6efad4f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4537505868282301905225 : Int) * (135683549005409390063841843829088970472453420930871474523042695130915097877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-123132979968282879109779997128911705901772971094182141422194528129704457165231601032878890541465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P04AtanDown ^ 2)) * q11EdgeS005G019082P04AtanH2) = N3.frac (-123132979968282879109779997128911705901772971094182141422194528129704457165231601032878890541465) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-123132979968282879109779997128911705901772971094182141422194528129704457165231601032878890541465 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164101602826005227707087331383668777706702929308179716861655620217921805513613627548669444022491957 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082P04AtanDown ^ 2)) * q11EdgeS005G019082P04AtanH2)) = N3.frac (164101602826005227707087331383668777706702929308179716861655620217921805513613627548669444022491957) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164101602826005227707087331383668777706702929308179716861655620217921805513613627548669444022491957 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164101602826005227707087331383668777706702929308179716861655620217921805513613627548669444022491957 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082P04AtanDown ^ 2)) * q11EdgeS005G019082P04AtanH2)) = q11EdgeS005G019082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P04AtanDown ^ 2) 1 4 q11EdgeS005G019082P04AtanH2 q11EdgeS005G019082P04AtanH1 q11EdgeS005G019082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9cd21ac59a033778 : q11EdgeS005G019082P04AtanH0 = N3.frac (198585036617419451303889828753798788206688138462495009191675727604902951538423930338391552504378657117454012694163777398177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G019082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P04AtanH0_exact : hsum (-q11EdgeS005G019082P04AtanDown ^ 2) 0 6 = q11EdgeS005G019082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G019082P04AtanDown = N3.frac (67361011485) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67361011485 : Int) * (67361011485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4537505868282301905225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P04AtanDown ^ 2) = (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) := pow_two q11EdgeS005G019082P04AtanDown
  have hBridge8 : (q11EdgeS005G019082P04AtanDown ^ 2) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P04AtanDown ^ 2)) = N3.frac (-4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P04AtanH0 = N3.frac (198585036617419451303889828753798788206688138462495009191675727604902951538423930338391552504378657117454012694163777398177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9cd21ac59a033778
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P04AtanH1 = N3.frac (164101602826005227707087331383668777706702929308179716861655620217921805513613627548669444022491957) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3d916a0fd48c78fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4537505868282301905225 : Int) * (164101602826005227707087331383668777706702929308179716861655620217921805513613627548669444022491957 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-248203995272510099615947490433126116699207585355201296285042848726915356872841648091139698191955903110531547737779591775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P04AtanDown ^ 2)) * q11EdgeS005G019082P04AtanH1) = N3.frac (-248203995272510099615947490433126116699207585355201296285042848726915356872841648091139698191955903110531547737779591775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-248203995272510099615947490433126116699207585355201296285042848726915356872841648091139698191955903110531547737779591775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198585036617419451303889828753798788206688138462495009191675727604902951538423930338391552504378657117454012694163777398177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082P04AtanDown ^ 2)) * q11EdgeS005G019082P04AtanH1)) = N3.frac (198585036617419451303889828753798788206688138462495009191675727604902951538423930338391552504378657117454012694163777398177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198585036617419451303889828753798788206688138462495009191675727604902951538423930338391552504378657117454012694163777398177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198585036617419451303889828753798788206688138462495009191675727604902951538423930338391552504378657117454012694163777398177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082P04AtanDown ^ 2)) * q11EdgeS005G019082P04AtanH1)) = q11EdgeS005G019082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P04AtanDown ^ 2) 0 5 q11EdgeS005G019082P04AtanH1 q11EdgeS005G019082P04AtanH0 q11EdgeS005G019082P04AtanH1_exact hBridge33
theorem q11EdgeS005G019082P04AtanP0_exact : (q11EdgeS005G019082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G019082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G019082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_69c14ae5fb95d817 : q11EdgeS005G019082P04AtanP1 = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G019082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P04AtanP1_exact : (q11EdgeS005G019082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G019082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G019082P04AtanP1 = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_69c14ae5fb95d817
  have hBridge2 : q11EdgeS005G019082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P04AtanDown = N3.frac (67361011485) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67361011485 : Int) * (67361011485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4537505868282301905225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P04AtanDown ^ 2) = (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) := pow_two q11EdgeS005G019082P04AtanDown
  have hBridge10 : (q11EdgeS005G019082P04AtanDown ^ 2) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4537505868282301905225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4537505868282301905225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P04AtanP0 * (q11EdgeS005G019082P04AtanDown ^ 2)) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4537505868282301905225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4537505868282301905225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P04AtanP0 * (q11EdgeS005G019082P04AtanDown ^ 2)) = q11EdgeS005G019082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P04AtanDown ^ 2) 0 q11EdgeS005G019082P04AtanP0 q11EdgeS005G019082P04AtanP1 q11EdgeS005G019082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eea4f865511856fb : q11EdgeS005G019082P04AtanP2 = N3.frac (20588959504696326527091729086293664882300625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G019082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P04AtanP2_exact : (q11EdgeS005G019082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G019082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G019082P04AtanP2 = N3.frac (20588959504696326527091729086293664882300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eea4f865511856fb
  have hBridge2 : q11EdgeS005G019082P04AtanP1 = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_69c14ae5fb95d817
  have hBridge3 : q11EdgeS005G019082P04AtanDown = N3.frac (67361011485) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67361011485 : Int) * (67361011485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4537505868282301905225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P04AtanDown ^ 2) = (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) := pow_two q11EdgeS005G019082P04AtanDown
  have hBridge10 : (q11EdgeS005G019082P04AtanDown ^ 2) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4537505868282301905225 : Int) * (4537505868282301905225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20588959504696326527091729086293664882300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P04AtanP1 * (q11EdgeS005G019082P04AtanDown ^ 2)) = N3.frac (20588959504696326527091729086293664882300625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20588959504696326527091729086293664882300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20588959504696326527091729086293664882300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P04AtanP1 * (q11EdgeS005G019082P04AtanDown ^ 2)) = q11EdgeS005G019082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P04AtanDown ^ 2) 1 q11EdgeS005G019082P04AtanP1 q11EdgeS005G019082P04AtanP2 q11EdgeS005G019082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cb4a7658010a9c98 : q11EdgeS005G019082P04AtanP3 = N3.frac (93422524574386257669498927016980485474064865307688641818708265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G019082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P04AtanP3_exact : (q11EdgeS005G019082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G019082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G019082P04AtanP3 = N3.frac (93422524574386257669498927016980485474064865307688641818708265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb4a7658010a9c98
  have hBridge2 : q11EdgeS005G019082P04AtanP2 = N3.frac (20588959504696326527091729086293664882300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eea4f865511856fb
  have hBridge3 : q11EdgeS005G019082P04AtanDown = N3.frac (67361011485) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67361011485 : Int) * (67361011485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4537505868282301905225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P04AtanDown ^ 2) = (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) := pow_two q11EdgeS005G019082P04AtanDown
  have hBridge10 : (q11EdgeS005G019082P04AtanDown ^ 2) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20588959504696326527091729086293664882300625 : Int) * (4537505868282301905225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (93422524574386257669498927016980485474064865307688641818708265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P04AtanP2 * (q11EdgeS005G019082P04AtanDown ^ 2)) = N3.frac (93422524574386257669498927016980485474064865307688641818708265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93422524574386257669498927016980485474064865307688641818708265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (93422524574386257669498927016980485474064865307688641818708265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P04AtanP2 * (q11EdgeS005G019082P04AtanDown ^ 2)) = q11EdgeS005G019082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P04AtanDown ^ 2) 2 q11EdgeS005G019082P04AtanP2 q11EdgeS005G019082P04AtanP3 q11EdgeS005G019082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7d14dd80469bea17 : q11EdgeS005G019082P04AtanP4 = N3.frac (423905253486025203352190008734410003948044905122240786570932456880054139934392875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G019082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P04AtanP4_exact : (q11EdgeS005G019082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G019082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G019082P04AtanP4 = N3.frac (423905253486025203352190008734410003948044905122240786570932456880054139934392875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d14dd80469bea17
  have hBridge2 : q11EdgeS005G019082P04AtanP3 = N3.frac (93422524574386257669498927016980485474064865307688641818708265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb4a7658010a9c98
  have hBridge3 : q11EdgeS005G019082P04AtanDown = N3.frac (67361011485) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67361011485 : Int) * (67361011485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4537505868282301905225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P04AtanDown ^ 2) = (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) := pow_two q11EdgeS005G019082P04AtanDown
  have hBridge10 : (q11EdgeS005G019082P04AtanDown ^ 2) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93422524574386257669498927016980485474064865307688641818708265625 : Int) * (4537505868282301905225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (423905253486025203352190008734410003948044905122240786570932456880054139934392875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P04AtanP3 * (q11EdgeS005G019082P04AtanDown ^ 2)) = N3.frac (423905253486025203352190008734410003948044905122240786570932456880054139934392875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (423905253486025203352190008734410003948044905122240786570932456880054139934392875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (423905253486025203352190008734410003948044905122240786570932456880054139934392875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P04AtanP3 * (q11EdgeS005G019082P04AtanDown ^ 2)) = q11EdgeS005G019082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P04AtanDown ^ 2) 3 q11EdgeS005G019082P04AtanP3 q11EdgeS005G019082P04AtanP4 q11EdgeS005G019082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3d06923ae51e8e47 : q11EdgeS005G019082P04AtanP5 = N3.frac (1923472575288536076900446923102047942574090259250503675004404556895079459292030250106981594913939453603515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G019082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P04AtanP5_exact : (q11EdgeS005G019082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G019082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G019082P04AtanP5 = N3.frac (1923472575288536076900446923102047942574090259250503675004404556895079459292030250106981594913939453603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d06923ae51e8e47
  have hBridge2 : q11EdgeS005G019082P04AtanP4 = N3.frac (423905253486025203352190008734410003948044905122240786570932456880054139934392875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d14dd80469bea17
  have hBridge3 : q11EdgeS005G019082P04AtanDown = N3.frac (67361011485) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67361011485 : Int) * (67361011485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4537505868282301905225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P04AtanDown ^ 2) = (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) := pow_two q11EdgeS005G019082P04AtanDown
  have hBridge10 : (q11EdgeS005G019082P04AtanDown ^ 2) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (423905253486025203352190008734410003948044905122240786570932456880054139934392875390625 : Int) * (4537505868282301905225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1923472575288536076900446923102047942574090259250503675004404556895079459292030250106981594913939453603515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P04AtanP4 * (q11EdgeS005G019082P04AtanDown ^ 2)) = N3.frac (1923472575288536076900446923102047942574090259250503675004404556895079459292030250106981594913939453603515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1923472575288536076900446923102047942574090259250503675004404556895079459292030250106981594913939453603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1923472575288536076900446923102047942574090259250503675004404556895079459292030250106981594913939453603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P04AtanP4 * (q11EdgeS005G019082P04AtanDown ^ 2)) = q11EdgeS005G019082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P04AtanDown ^ 2) 4 q11EdgeS005G019082P04AtanP4 q11EdgeS005G019082P04AtanP5 q11EdgeS005G019082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c2122bc277b39694 : q11EdgeS005G019082P04AtanP6 = N3.frac (8727768097851804214717468154008230581292958777398758778195581970751970523542007227279839583953533390040880171529755452695556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G019082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P04AtanP6_exact : (q11EdgeS005G019082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G019082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G019082P04AtanP6 = N3.frac (8727768097851804214717468154008230581292958777398758778195581970751970523542007227279839583953533390040880171529755452695556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c2122bc277b39694
  have hBridge2 : q11EdgeS005G019082P04AtanP5 = N3.frac (1923472575288536076900446923102047942574090259250503675004404556895079459292030250106981594913939453603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d06923ae51e8e47
  have hBridge3 : q11EdgeS005G019082P04AtanDown = N3.frac (67361011485) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67361011485 : Int) * (67361011485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4537505868282301905225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P04AtanDown ^ 2) = (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanDown) := pow_two q11EdgeS005G019082P04AtanDown
  have hBridge10 : (q11EdgeS005G019082P04AtanDown ^ 2) = N3.frac (4537505868282301905225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1923472575288536076900446923102047942574090259250503675004404556895079459292030250106981594913939453603515625 : Int) * (4537505868282301905225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8727768097851804214717468154008230581292958777398758778195581970751970523542007227279839583953533390040880171529755452695556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P04AtanP5 * (q11EdgeS005G019082P04AtanDown ^ 2)) = N3.frac (8727768097851804214717468154008230581292958777398758778195581970751970523542007227279839583953533390040880171529755452695556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8727768097851804214717468154008230581292958777398758778195581970751970523542007227279839583953533390040880171529755452695556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8727768097851804214717468154008230581292958777398758778195581970751970523542007227279839583953533390040880171529755452695556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P04AtanP5 * (q11EdgeS005G019082P04AtanDown ^ 2)) = q11EdgeS005G019082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P04AtanDown ^ 2) 5 q11EdgeS005G019082P04AtanP5 q11EdgeS005G019082P04AtanP6 q11EdgeS005G019082P04AtanP5_exact hBridge19
def q11EdgeS005G019082P04AtanSeries : QI := ⟨((210231663413422482739254178565429858891184090254093634467468089733804286183564284930555752329472166439744851320539625739298958799606169326715321782414566683735 : Rat) / (1001 * 2 ^ 520)), ((210231663416547443576458696772088918193642915975754002742771968370173968647832647085807098210182797228454453426014609000057420333517081263452111307737120181161 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G019082P04AtanShifted : QI := ⟨((501602651881094481817733164854471996705599551875641108682201803002673037062032743352182710797057172854383749203073310589342292953754123815349163196395805022215893445588646211 : Rat) / (477313995361328125 * 2 ^ 520)), ((501602651882584579266118489649455764990948305052111313457912187072026680087942272121626258335476745921516834599733685836482574221689773818606890168646872116008993136178267837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G019082P04AtanPositive : QI := ⟨((501602651881094481817733164854471996705599551875641108682201803002673037062032743352182710797057172854383749203073310589342292953754123815349163196395805022215893445588646211 : Rat) / (477313995361328125 * 2 ^ 520)), ((501602651882584579266118489649455764990948305052111313457912187072026680087942272121626258335476745921516834599733685836482574221689773818606890168646872116008993136178267837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G019082P04AtanValue : QI := ⟨((-336633813245 : Rat) / 1099511627776), ((-336633813243 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_263ab00480945a7d : q11EdgeS005G019082P04AtanSeries.lo = N3.frac (210231663413422482739254178565429858891184090254093634467468089733804286183564284930555752329472166439744851320539625739298958799606169326715321782414566683735) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c602dcf7dad833fb : q11EdgeS005G019082P04AtanSeries.hi = N3.frac (210231663416547443576458696772088918193642915975754002742771968370173968647832647085807098210182797228454453426014609000057420333517081263452111307737120181161) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P04AtanSeries_exact : atser q11EdgeS005G019082P04AtanRatio = q11EdgeS005G019082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G019082P04AtanRatio q11EdgeS005G019082P04AtanDown q11EdgeS005G019082P04AtanUp q11EdgeS005G019082P04AtanH0 q11EdgeS005G019082P04AtanP6 q11EdgeS005G019082P04AtanSeries
    q11EdgeS005G019082P04AtanDown_exact q11EdgeS005G019082P04AtanUp_exact q11EdgeS005G019082P04AtanH0_exact q11EdgeS005G019082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P04AtanDown = N3.frac (67361011485) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082P04AtanUp = N3.frac (33680505743) (549755813888) := by simp only [q11EdgeS005G019082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082P04AtanH0 = N3.frac (198585036617419451303889828753798788206688138462495009191675727604902951538423930338391552504378657117454012694163777398177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9cd21ac59a033778
  have hBridge7 : q11EdgeS005G019082P04AtanP6 = N3.frac (8727768097851804214717468154008230581292958777398758778195581970751970523542007227279839583953533390040880171529755452695556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c2122bc277b39694
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (67361011485 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G019082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (67361011485 : Int) * (198585036617419451303889828753798788206688138462495009191675727604902951538423930338391552504378657117454012694163777398177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (13376888932335137210343720979859323409769802248785396555915649253589599260890172790323233304674431234877696743050902001789584315062845 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanH0) = N3.frac (13376888932335137210343720979859323409769802248785396555915649253589599260890172790323233304674431234877696743050902001789584315062845) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (67361011485 : Int) * (8727768097851804214717468154008230581292958777398758778195581970751970523542007227279839583953533390040880171529755452695556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (587911287077811987535554778352270168971003222353989348482777164708082420522694611716750279523651584392874713853924627068266765077608642578125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanP6) = N3.frac (587911287077811987535554778352270168971003222353989348482777164708082420522694611716750279523651584392874713853924627068266765077608642578125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (587911287077811987535554778352270168971003222353989348482777164708082420522694611716750279523651584392874713853924627068266765077608642578125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (587911287077811987535554778352270168971003222353989348482777164708082420522694611716750279523651584392874713853924627068266765077608642578125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanP6) / (13 : Rat)) = N3.frac (587911287077811987535554778352270168971003222353989348482777164708082420522694611716750279523651584392874713853924627068266765077608642578125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((13376888932335137210343720979859323409769802248785396555915649253589599260890172790323233304674431234877696743050902001789584315062845 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (587911287077811987535554778352270168971003222353989348482777164708082420522694611716750279523651584392874713853924627068266765077608642578125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (210231663413422482739254178565429858891184090254093634467468089733804286183564284930555752329472166439744851320539625739298958799606169326715321782414566683735 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanH0) - ((q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanP6) / (13 : Rat))) = N3.frac (210231663413422482739254178565429858891184090254093634467468089733804286183564284930555752329472166439744851320539625739298958799606169326715321782414566683735) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((13376888932335137210343720979859323409769802248785396555915649253589599260890172790323233304674431234877696743050902001789584315062845 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (587911287077811987535554778352270168971003222353989348482777164708082420522694611716750279523651584392874713853924627068266765077608642578125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (210231663413422573277592388548475939366619956503699656001964332248163952531247649975248512824442370819287897962883622242004892303998737839797143734145523714985 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanH0) + ((q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanP6) / (13 : Rat))) = N3.frac (210231663413422573277592388548475939366619956503699656001964332248163952531247649975248512824442370819287897962883622242004892303998737839797143734145523714985) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((33680505743 : Int) * 1099511627776 - (67361011485 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G019082P04AtanUp - q11EdgeS005G019082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((210231663413422573277592388548475939366619956503699656001964332248163952531247649975248512824442370819287897962883622242004892303998737839797143734145523714985 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (210231663416547443576458696772088918193642915975754002742771968370173968647832647085807098210182797228454453426014609000057420333517081263452111307737120181161 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanH0) + ((q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G019082P04AtanUp - q11EdgeS005G019082P04AtanDown)) = N3.frac (210231663416547443576458696772088918193642915975754002742771968370173968647832647085807098210182797228454453426014609000057420333517081263452111307737120181161) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G019082P04AtanSeries.lo = N3.frac (210231663413422482739254178565429858891184090254093634467468089733804286183564284930555752329472166439744851320539625739298958799606169326715321782414566683735) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_263ab00480945a7d
  have hBridge52 : q11EdgeS005G019082P04AtanSeries.hi = N3.frac (210231663416547443576458696772088918193642915975754002742771968370173968647832647085807098210182797228454453426014609000057420333517081263452111307737120181161) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c602dcf7dad833fb
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (210231663413422482739254178565429858891184090254093634467468089733804286183564284930555752329472166439744851320539625739298958799606169326715321782414566683735 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (210231663413422482739254178565429858891184090254093634467468089733804286183564284930555752329472166439744851320539625739298958799606169326715321782414566683735 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanH0) - ((q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanP6) / (13 : Rat))) = q11EdgeS005G019082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (210231663416547443576458696772088918193642915975754002742771968370173968647832647085807098210182797228454453426014609000057420333517081263452111307737120181161 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (210231663416547443576458696772088918193642915975754002742771968370173968647832647085807098210182797228454453426014609000057420333517081263452111307737120181161 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanH0) + ((q11EdgeS005G019082P04AtanDown * q11EdgeS005G019082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G019082P04AtanUp - q11EdgeS005G019082P04AtanDown)) = q11EdgeS005G019082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3200e935a1cef7b2 : q11EdgeS005G019082P04AtanShifted.lo = N3.frac (501602651881094481817733164854471996705599551875641108682201803002673037062032743352182710797057172854383749203073310589342292953754123815349163196395805022215893445588646211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36a817f022a3e78f : q11EdgeS005G019082P04AtanShifted.hi = N3.frac (501602651882584579266118489649455764990948305052111313457912187072026680087942272121626258335476745921516834599733685836482574221689773818606890168646872116008993136178267837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P04AtanShifted_exact : atanS q11EdgeS005G019082P04AtanReduced = q11EdgeS005G019082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G019082P04AtanReduced q11EdgeS005G019082P04AtanRatio q11EdgeS005G019082P04AtanIndex q11EdgeS005G019082P04AtanSeries q11EdgeS005G019082P04AtanShifted
    q11EdgeS005G019082P04AtanIndex_exact q11EdgeS005G019082P04AtanRatio_exact q11EdgeS005G019082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082P04AtanSeries.lo = N3.frac (210231663413422482739254178565429858891184090254093634467468089733804286183564284930555752329472166439744851320539625739298958799606169326715321782414566683735) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_263ab00480945a7d
  have hBridge9 : q11EdgeS005G019082P04AtanSeries.hi = N3.frac (210231663416547443576458696772088918193642915975754002742771968370173968647832647085807098210182797228454453426014609000057420333517081263452111307737120181161) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c602dcf7dad833fb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (210231663413422482739254178565429858891184090254093634467468089733804286183564284930555752329472166439744851320539625739298958799606169326715321782414566683735 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (501602651881094481817733164854471996705599551875641108682201803002673037062032743352182710797057172854383749203073310589342292953754123815349163196395805022215893445588646211 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G019082P04AtanSeries.lo) = N3.frac (501602651881094481817733164854471996705599551875641108682201803002673037062032743352182710797057172854383749203073310589342292953754123815349163196395805022215893445588646211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (210231663416547443576458696772088918193642915975754002742771968370173968647832647085807098210182797228454453426014609000057420333517081263452111307737120181161 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (501602651882584579266118489649455764990948305052111313457912187072026680087942272121626258335476745921516834599733685836482574221689773818606890168646872116008993136178267837 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G019082P04AtanSeries.hi) = N3.frac (501602651882584579266118489649455764990948305052111313457912187072026680087942272121626258335476745921516834599733685836482574221689773818606890168646872116008993136178267837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G019082P04AtanShifted.lo = N3.frac (501602651881094481817733164854471996705599551875641108682201803002673037062032743352182710797057172854383749203073310589342292953754123815349163196395805022215893445588646211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3200e935a1cef7b2
  have hBridge21 : q11EdgeS005G019082P04AtanShifted.hi = N3.frac (501602651882584579266118489649455764990948305052111313457912187072026680087942272121626258335476745921516834599733685836482574221689773818606890168646872116008993136178267837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36a817f022a3e78f
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (501602651881094481817733164854471996705599551875641108682201803002673037062032743352182710797057172854383749203073310589342292953754123815349163196395805022215893445588646211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (501602651881094481817733164854471996705599551875641108682201803002673037062032743352182710797057172854383749203073310589342292953754123815349163196395805022215893445588646211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G019082P04AtanSeries.lo) = q11EdgeS005G019082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (501602651882584579266118489649455764990948305052111313457912187072026680087942272121626258335476745921516834599733685836482574221689773818606890168646872116008993136178267837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (501602651882584579266118489649455764990948305052111313457912187072026680087942272121626258335476745921516834599733685836482574221689773818606890168646872116008993136178267837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G019082P04AtanSeries.hi) = q11EdgeS005G019082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G019082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_accff9fecc07d8b4 : q11EdgeS005G019082P04AtanPositive.lo = N3.frac (501602651881094481817733164854471996705599551875641108682201803002673037062032743352182710797057172854383749203073310589342292953754123815349163196395805022215893445588646211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ba9a12c47f30c69 : q11EdgeS005G019082P04AtanPositive.hi = N3.frac (501602651882584579266118489649455764990948305052111313457912187072026680087942272121626258335476745921516834599733685836482574221689773818606890168646872116008993136178267837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P04AtanPositive_exact : atanP q11EdgeS005G019082P04AtanMagnitude = q11EdgeS005G019082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G019082P04AtanMagnitude q11EdgeS005G019082P04AtanReduced q11EdgeS005G019082P04AtanShifted q11EdgeS005G019082P04AtanPositive
    q11EdgeS005G019082P04AtanReduced_exact q11EdgeS005G019082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P04AtanMagnitude = N3.frac (102750635890986964621) (325051203243750000000) := by simp only [q11EdgeS005G019082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (102750635890986964621 : Int) * 1 ≤ (1 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P04AtanShifted.lo = N3.frac (501602651881094481817733164854471996705599551875641108682201803002673037062032743352182710797057172854383749203073310589342292953754123815349163196395805022215893445588646211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3200e935a1cef7b2
  have hBridge10 : q11EdgeS005G019082P04AtanShifted.hi = N3.frac (501602651882584579266118489649455764990948305052111313457912187072026680087942272121626258335476745921516834599733685836482574221689773818606890168646872116008993136178267837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36a817f022a3e78f
  have hBridge11 : q11EdgeS005G019082P04AtanPositive.lo = N3.frac (501602651881094481817733164854471996705599551875641108682201803002673037062032743352182710797057172854383749203073310589342292953754123815349163196395805022215893445588646211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_accff9fecc07d8b4
  have hBridge12 : q11EdgeS005G019082P04AtanPositive.hi = N3.frac (501602651882584579266118489649455764990948305052111313457912187072026680087942272121626258335476745921516834599733685836482574221689773818606890168646872116008993136178267837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ba9a12c47f30c69
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (501602651881094481817733164854471996705599551875641108682201803002673037062032743352182710797057172854383749203073310589342292953754123815349163196395805022215893445588646211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (501602651881094481817733164854471996705599551875641108682201803002673037062032743352182710797057172854383749203073310589342292953754123815349163196395805022215893445588646211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G019082P04AtanShifted.lo = q11EdgeS005G019082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (501602651882584579266118489649455764990948305052111313457912187072026680087942272121626258335476745921516834599733685836482574221689773818606890168646872116008993136178267837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (501602651882584579266118489649455764990948305052111313457912187072026680087942272121626258335476745921516834599733685836482574221689773818606890168646872116008993136178267837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G019082P04AtanShifted.hi = q11EdgeS005G019082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G019082P04AtanValue_exact : atanI q11EdgeS005G019082P04AtanArgument = q11EdgeS005G019082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G019082P04AtanArgument q11EdgeS005G019082P04AtanMagnitude q11EdgeS005G019082P04AtanPositive q11EdgeS005G019082P04AtanValue
    q11EdgeS005G019082P04AtanMagnitude_exact q11EdgeS005G019082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P04AtanArgument = N3.frac (-102750635890986964621) (325051203243750000000) := by simp only [q11EdgeS005G019082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-102750635890986964621 : Int) * 1 < (0 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P04AtanPositive.lo = N3.frac (501602651881094481817733164854471996705599551875641108682201803002673037062032743352182710797057172854383749203073310589342292953754123815349163196395805022215893445588646211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_accff9fecc07d8b4
  have hBridge10 : q11EdgeS005G019082P04AtanPositive.hi = N3.frac (501602651882584579266118489649455764990948305052111313457912187072026680087942272121626258335476745921516834599733685836482574221689773818606890168646872116008993136178267837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ba9a12c47f30c69
  have hBridge11 : (-q11EdgeS005G019082P04AtanPositive.hi) = N3.frac (-501602651882584579266118489649455764990948305052111313457912187072026680087942272121626258335476745921516834599733685836482574221689773818606890168646872116008993136178267837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (501602651882584579266118489649455764990948305052111313457912187072026680087942272121626258335476745921516834599733685836482574221689773818606890168646872116008993136178267837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-336633813245 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-501602651882584579266118489649455764990948305052111313457912187072026680087942272121626258335476745921516834599733685836482574221689773818606890168646872116008993136178267837 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1332804160449565587590685277788327063777104901307545926992746661730130859296680286239304823744866061292416201997556848407408511143222583039318110653649008185821494824023359488 rfl
  have hInt14 : (-501602651882584579266118489649455764990948305052111313457912187072026680087942272121626258335476745921516834599733685836482574221689773818606890168646872116008993136178267837 : Int) * 1099511627776 < ((-336633813245 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 305527838802453418350916165473886311907324442737008000143640668001984105803859328479771857464248969361602583408286967132704725757993056183872817404833679814178505175976640511 rfl
  have hBridge15 : (rdn (-q11EdgeS005G019082P04AtanPositive.hi)) = N3.frac (-336633813245) 1099511627776 := root129_rdn_cert (-336633813245 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G019082P04AtanPositive.lo) = N3.frac (-501602651881094481817733164854471996705599551875641108682201803002673037062032743352182710797057172854383749203073310589342292953754123815349163196395805022215893445588646211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (501602651881094481817733164854471996705599551875641108682201803002673037062032743352182710797057172854383749203073310589342292953754123815349163196395805022215893445588646211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-336633813243 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-501602651881094481817733164854471996705599551875641108682201803002673037062032743352182710797057172854383749203073310589342292953754123815349163196395805022215893445588646211 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1332851632216559189852140381448325745005480992168365374697522251611432014396117835227970824038218680745661238813901978793703004544530029925677945844607027142658318039215243263 rfl
  have hInt19 : (-501602651881094481817733164854471996705599551875641108682201803002673037062032743352182710797057172854383749203073310589342292953754123815349163196395805022215893445588646211 : Int) * 1099511627776 ≤ (-336633813243 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 305480367035459816089461061813887630678948351876188552438865078120682950704421779491105857170896349908357546591941836746410232356685609297512982213875660857341681960784756736 rfl
  have hBridge20 : (rup (-q11EdgeS005G019082P04AtanPositive.lo)) = N3.frac (-336633813243) 1099511627776 := root129_rup_cert (-336633813243 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G019082P04AtanValue.lo = N3.frac (-336633813245) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G019082P04AtanValue.hi = N3.frac (-336633813243) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-336633813245 : Int) * 1099511627776 = (-336633813245 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G019082P04AtanPositive.hi)) = q11EdgeS005G019082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-336633813243 : Int) * 1099511627776 = (-336633813243 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G019082P04AtanPositive.lo)) = q11EdgeS005G019082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G019082P04 : EV := ⟨⟨((1429784665 : Rat) / 274877906944), ((5719138663 : Rat) / 1099511627776)⟩, ⟨((15868993079 : Rat) / 1099511627776), ((1983624135 : Rat) / 137438953472)⟩, ⟨((-336633813245 : Rat) / 1099511627776), ((-336633813243 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G019082P04AtU_exact : edge q11EdgeS005G019082P04U q11EdgeS005G019082Y = q11EdgeS005G019082P04 := by
  refine q11Edge082_exact q11EdgeS005G019082P04U q11EdgeS005G019082Y q11EdgeS005G019082P04LogArgument q11EdgeS005G019082P04AtanArgument q11EdgeS005G019082P04LogValue q11EdgeS005G019082P04AtanValue q11EdgeS005G019082P04
    q11EdgeS005G019082P04LogArgument_exact q11EdgeS005G019082P04AtanArgument_exact q11EdgeS005G019082P04LogValue_exact q11EdgeS005G019082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P04U = N3.frac (-102750635890986964621) (336019785482100605000) := by simp only [q11EdgeS005G019082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-102750635890986964621 : Int) * 1 < (0 : Int) * 336019785482100605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G019082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (67203957096420121 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 67203957096420121 ≤ (65010240648750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G019082P04LogValue.lo = N3.frac (15868993079) (549755813888) := by simp only [q11EdgeS005G019082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G019082P04LogValue.hi = N3.frac (1983624135) (68719476736) := by simp only [q11EdgeS005G019082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (15868993079 : Int) * (1099511627776 : Int) = (15868993079 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P04LogValue.lo) = N3.frac (15868993079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1983624135 : Int) * (137438953472 : Int) = (1983624135 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P04LogValue.hi) = N3.frac (1983624135) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G019082P04AtanValue.lo = N3.frac (-336633813245) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G019082P04AtanValue.hi = N3.frac (-336633813243) (1099511627776) := by simp only [q11EdgeS005G019082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1983624135 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-135455329337 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P04LogValue.hi) - (1 : Rat)) = N3.frac (-135455329337) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (46182207662545846139418050560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-102750635890986964621 : Int) * (-135455329337 : Int) * (46182207662545846139418050560000 : Int) = (13918121224199811722711522386277 : Int) * 336019785482100605000 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P04LogValue.hi) - (1 : Rat))) = N3.frac (13918121224199811722711522386277) (46182207662545846139418050560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (65010240648750000 : Int) * (-336633813245 : Int) * (4618220766254584613941805056 : Int) = (-1367790325597738446418359375 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G019082Y * q11EdgeS005G019082P04AtanValue.lo) = N3.frac (-1367790325597738446418359375) (4618220766254584613941805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (46182207662545846139418050560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (46182207662545846139418050560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((13918121224199811722711522386277 : Int) * 4618220766254584613941805056 + (-1367790325597738446418359375 : Int) * 46182207662545846139418050560000) * (46182207662545846139418050560000 : Int) = (240217968222427258527928636277 : Int) * 46182207662545846139418050560000 * 4618220766254584613941805056 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P04AtanValue.lo)) = N3.frac (240217968222427258527928636277) (46182207662545846139418050560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((15868993079 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1083642634697 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1083642634697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-102750635890986964621 : Int) * (-1083642634697 : Int) * (369457661300366769115344404480000 : Int) = (111344969793701244417583166054837 : Int) * 336019785482100605000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P04LogValue.lo) - (1 : Rat))) = N3.frac (111344969793701244417583166054837) (369457661300366769115344404480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (65010240648750000 : Int) * (-336633813243 : Int) * (4618220766254584613941805056 : Int) = (-1367790325589612166337265625 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G019082Y * q11EdgeS005G019082P04AtanValue.hi) = N3.frac (-1367790325589612166337265625) (4618220766254584613941805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((111344969793701244417583166054837 : Int) * 4618220766254584613941805056 + (-1367790325589612166337265625 : Int) * 369457661300366769115344404480000) * (369457661300366769115344404480000 : Int) = (1921743746532271110601916054837 : Int) * 369457661300366769115344404480000 * 4618220766254584613941805056 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P04AtanValue.hi)) = N3.frac (1921743746532271110601916054837) (369457661300366769115344404480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (46182207662545846139418050560000 : Nat) := by decide +kernel
  have hInt79 : (5719138660 : Int) * 46182207662545846139418050560000 ≤ (240217968222427258527928636277 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (240217968222427258527928636277 : Int) * 1099511627776 < ((5719138660 : Int)+1) * 46182207662545846139418050560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P04AtanValue.lo))) = N3.frac (5719138660) 1099511627776 := root129_rdn_cert (5719138660 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (369457661300366769115344404480000 : Nat) := by decide +kernel
  have hInt83 : ((5719138663 : Int)-1) * 369457661300366769115344404480000 < (1921743746532271110601916054837 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1921743746532271110601916054837 : Int) * 1099511627776 ≤ (5719138663 : Int) * 369457661300366769115344404480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P04AtanValue.hi))) = N3.frac (5719138663) 1099511627776 := root129_rup_cert (5719138663 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G019082P04.g.lo = N3.frac (1429784665) (274877906944) := by simp only [q11EdgeS005G019082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5719138660 : Int) * 274877906944 = (1429784665 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P04AtanValue.lo))) = q11EdgeS005G019082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G019082P04.g.hi = N3.frac (5719138663) (1099511627776) := by simp only [q11EdgeS005G019082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5719138663 : Int) * 1099511627776 = (5719138663 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P04AtanValue.hi))) = q11EdgeS005G019082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G019082P04.l.lo = N3.frac (15868993079) (1099511627776) := by simp only [q11EdgeS005G019082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (15868993079 : Int) * 1099511627776 = (15868993079 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P04LogValue.lo) = q11EdgeS005G019082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G019082P04.l.hi = N3.frac (1983624135) (137438953472) := by simp only [q11EdgeS005G019082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1983624135 : Int) * 137438953472 = (1983624135 : Int) * 137438953472 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P04LogValue.hi) = q11EdgeS005G019082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G019082P04.a.lo = N3.frac (-336633813245) (1099511627776) := by simp only [q11EdgeS005G019082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-336633813245 : Int) * 1099511627776 = (-336633813245 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G019082P04AtanValue.lo = q11EdgeS005G019082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G019082P04.a.hi = N3.frac (-336633813243) (1099511627776) := by simp only [q11EdgeS005G019082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-336633813243 : Int) * 1099511627776 = (-336633813243 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G019082P04AtanValue.hi = q11EdgeS005G019082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G019082P04_exact : edge (q11EdgeS005G019082X - pinnedEdge 4) q11EdgeS005G019082Y = q11EdgeS005G019082P04 := by
  rw [q11EdgeS005G019082P04U_exact]
  exact q11EdgeS005G019082P04AtU_exact

end Li2Lean.P0.Q11Data
end
