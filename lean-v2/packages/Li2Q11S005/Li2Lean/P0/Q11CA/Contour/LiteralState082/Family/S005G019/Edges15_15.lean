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

def q11EdgeS005G019082E2U : Rat := ((-522775367743612720871 : Rat) / 336019785482100605000)
def q11EdgeS005G019082E2LogArgument : Rat := ((378952369849679186193285110455171758998641 : Rat) / 112909296235436908513360843341366025000000)
def q11EdgeS005G019082E2AtanArgument : Rat := ((-522775367743612720871 : Rat) / 325051203243750000000)
theorem q11EdgeS005G019082E2U_exact : q11EdgeS005G019082X - 2 = q11EdgeS005G019082E2U := by
  have hBridge1 : q11EdgeS005G019082X = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((149264203220588489129 : Int) * 1 - (2 : Int) * 336019785482100605000) * (336019785482100605000 : Int) = (-522775367743612720871 : Int) * 336019785482100605000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082X - (2 : Rat)) = N3.frac (-522775367743612720871) (336019785482100605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G019082E2U = N3.frac (-522775367743612720871) (336019785482100605000) := by simp only [q11EdgeS005G019082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-522775367743612720871 : Int) * 336019785482100605000 = (-522775367743612720871 : Int) * 336019785482100605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G019082X - (2 : Rat)) = q11EdgeS005G019082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G019082E2LogArgument_exact : q11EdgeS005G019082E2U ^ 2 + q11EdgeS005G019082Y ^ 2 = q11EdgeS005G019082E2LogArgument := by
  have hBridge1 : q11EdgeS005G019082E2U = N3.frac (-522775367743612720871) (336019785482100605000) := by simp only [q11EdgeS005G019082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-522775367743612720871 : Int) * (-522775367743612720871 : Int) * (112909296235436908513360843341366025000000 : Int) = (273294085119469515671371047955171758998641 : Int) * 336019785482100605000 * 336019785482100605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082E2U * q11EdgeS005G019082E2U) = N3.frac (273294085119469515671371047955171758998641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E2U ^ 2) = (q11EdgeS005G019082E2U * q11EdgeS005G019082E2U) := pow_two q11EdgeS005G019082E2U
  have hBridge8 : (q11EdgeS005G019082E2U ^ 2) = N3.frac (273294085119469515671371047955171758998641) (112909296235436908513360843341366025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((273294085119469515671371047955171758998641 : Int) * 4516371849417476340534433733654641 + (4226331389208386820876562500000000 : Int) * 112909296235436908513360843341366025000000) * (112909296235436908513360843341366025000000 : Int) = (378952369849679186193285110455171758998641 : Int) * 112909296235436908513360843341366025000000 * 4516371849417476340534433733654641 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G019082E2U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = N3.frac (378952369849679186193285110455171758998641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082E2LogArgument = N3.frac (378952369849679186193285110455171758998641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (378952369849679186193285110455171758998641 : Int) * 112909296235436908513360843341366025000000 = (378952369849679186193285110455171758998641 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G019082E2U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = q11EdgeS005G019082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G019082E2AtanArgument_exact : q11EdgeS005G019082E2U / q11EdgeS005G019082Y = q11EdgeS005G019082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G019082E2U = N3.frac (-522775367743612720871) (336019785482100605000) := by simp only [q11EdgeS005G019082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65010240648750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-522775367743612720871 : Int) * 67203957096420121 * (325051203243750000000 : Int) = (-522775367743612720871 : Int) * 336019785482100605000 * (65010240648750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082E2U / q11EdgeS005G019082Y) = N3.frac (-522775367743612720871) (325051203243750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G019082E2AtanArgument = N3.frac (-522775367743612720871) (325051203243750000000) := by simp only [q11EdgeS005G019082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-522775367743612720871 : Int) * 325051203243750000000 = (-522775367743612720871 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082E2U / q11EdgeS005G019082Y) = q11EdgeS005G019082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G019082E2LogK : Int := 2
def q11EdgeS005G019082E2LogDown : Rat := ((922560300425 : Rat) / 1099511627776)
def q11EdgeS005G019082E2LogUp : Rat := ((461280150213 : Rat) / 549755813888)
def q11EdgeS005G019082E2LogY : Rat := ((-176951327351 : Rat) / 2022071928201)
theorem q11EdgeS005G019082E2LogK_exact : logRed q11EdgeS005G019082E2LogArgument = q11EdgeS005G019082E2LogK := by
  have hBridge1 : q11EdgeS005G019082E2LogArgument = N3.frac (378952369849679186193285110455171758998641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (112909296235436908513360843341366025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (51953291063172095117594087216957887066961 : Int) * 378952369849679186193285110455171758998641 + (-174368483608528100708112294235595267903035 : Int) * 112909296235436908513360843341366025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G019082E2LogArgument.num = (378952369849679186193285110455171758998641 : Int) ∧ q11EdgeS005G019082E2LogArgument.den = (112909296235436908513360843341366025000000 : Nat) := N3.canonical hInt2 (51953291063172095117594087216957887066961) (-174368483608528100708112294235595267903035) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 378952369849679186193285110455171758998641 := by decide +kernel
  have hInt6 : (378952369849679186193285110455171758998641 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 378952369849679186193285110455171758998641 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (378952369849679186193285110455171758998641 : Int) * 1 * (451637184941747634053443373365464100000000 : Int) = (378952369849679186193285110455171758998641 : Int) * 112909296235436908513360843341366025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082E2LogArgument / pow2z (2 : Int)) = N3.frac (378952369849679186193285110455171758998641) (451637184941747634053443373365464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (378952369849679186193285110455171758998641 : Int) * 3 ≤ (4 : Int) * 451637184941747634053443373365464100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G019082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (451637184941747634053443373365464100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 451637184941747634053443373365464100000000 ≤ (378952369849679186193285110455171758998641 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G019082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G019082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G019082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 378952369849679186193285110455171758998641 : Int) - (Nat.log2 112909296235436908513360843341366025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G019082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G019082E2LogDown_exact : rdn (q11EdgeS005G019082E2LogArgument / pow2z q11EdgeS005G019082E2LogK) = q11EdgeS005G019082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G019082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G019082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082E2LogArgument = N3.frac (378952369849679186193285110455171758998641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (451637184941747634053443373365464100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (378952369849679186193285110455171758998641 : Int) * 1 * (451637184941747634053443373365464100000000 : Int) = (378952369849679186193285110455171758998641 : Int) * 112909296235436908513360843341366025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082E2LogArgument / pow2z q11EdgeS005G019082E2LogK) = N3.frac (378952369849679186193285110455171758998641) (451637184941747634053443373365464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (451637184941747634053443373365464100000000 : Nat) := by decide +kernel
  have hInt17 : (922560300425 : Int) * 451637184941747634053443373365464100000000 ≤ (378952369849679186193285110455171758998641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (378952369849679186193285110455171758998641 : Int) * 1099511627776 < ((922560300425 : Int)+1) * 451637184941747634053443373365464100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G019082E2LogArgument / pow2z q11EdgeS005G019082E2LogK)) = N3.frac (922560300425) 1099511627776 := root129_rdn_cert (922560300425 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082E2LogDown = N3.frac (922560300425) (1099511627776) := by simp only [q11EdgeS005G019082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (922560300425 : Int) * 1099511627776 = (922560300425 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G019082E2LogArgument / pow2z q11EdgeS005G019082E2LogK)) = q11EdgeS005G019082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082E2LogUp_exact : rup (q11EdgeS005G019082E2LogArgument / pow2z q11EdgeS005G019082E2LogK) = q11EdgeS005G019082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G019082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G019082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082E2LogArgument = N3.frac (378952369849679186193285110455171758998641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (451637184941747634053443373365464100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (378952369849679186193285110455171758998641 : Int) * 1 * (451637184941747634053443373365464100000000 : Int) = (378952369849679186193285110455171758998641 : Int) * 112909296235436908513360843341366025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082E2LogArgument / pow2z q11EdgeS005G019082E2LogK) = N3.frac (378952369849679186193285110455171758998641) (451637184941747634053443373365464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (451637184941747634053443373365464100000000 : Nat) := by decide +kernel
  have hInt17 : ((922560300426 : Int)-1) * 451637184941747634053443373365464100000000 < (378952369849679186193285110455171758998641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (378952369849679186193285110455171758998641 : Int) * 1099511627776 ≤ (922560300426 : Int) * 451637184941747634053443373365464100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G019082E2LogArgument / pow2z q11EdgeS005G019082E2LogK)) = N3.frac (922560300426) 1099511627776 := root129_rup_cert (922560300426 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082E2LogUp = N3.frac (461280150213) (549755813888) := by simp only [q11EdgeS005G019082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (922560300426 : Int) * 549755813888 = (461280150213 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G019082E2LogArgument / pow2z q11EdgeS005G019082E2LogK)) = q11EdgeS005G019082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082E2LogY_exact : logCoordinate q11EdgeS005G019082E2LogDown = q11EdgeS005G019082E2LogY := by
  have hBridge1 : q11EdgeS005G019082E2LogDown = N3.frac (922560300425) (1099511627776) := by simp only [q11EdgeS005G019082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((922560300425 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-176951327351 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082E2LogDown - (1 : Rat)) = N3.frac (-176951327351) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((922560300425 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2022071928201 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082E2LogDown + (1 : Rat)) = N3.frac (2022071928201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-176951327351 : Int) * 1099511627776 * (2022071928201 : Int) = (-176951327351 : Int) * 1099511627776 * (2022071928201 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G019082E2LogDown - (1 : Rat)) / (q11EdgeS005G019082E2LogDown + (1 : Rat))) = N3.frac (-176951327351) (2022071928201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G019082E2LogDown = ((q11EdgeS005G019082E2LogDown - (1 : Rat)) / (q11EdgeS005G019082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G019082E2LogDown = N3.frac (-176951327351) (2022071928201) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G019082E2LogY = N3.frac (-176951327351) (2022071928201) := by simp only [q11EdgeS005G019082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-176951327351 : Int) * 2022071928201 = (-176951327351 : Int) * 2022071928201 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G019082E2LogDown = q11EdgeS005G019082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G019082E2LogH0 : Rat := ((441102006141384186186104010964256653885202856146399906316354716351374429635665899332497002963035993718836142091815430785572812 : Rat) / 439973713445566879470540455671715407603772052510504491278224436531869730819621753962225418091560634816352277162533093056570385)
def q11EdgeS005G019082E2LogH1 : Rat := ((36034137153356294281958727861104986706674910323953827852615936443914516964617760905201596344081118027 : Rat) / 107605267116657776812176718627364090447893354789141903514817768259289488247746408844462130137106056385)
def q11EdgeS005G019082E2LogH2 : Rat := ((5292411422999444949282333946153428910004844305590761698251090368788246068832 : Rat) / 26317239319979967204375967110338009446987401823855563283007356840731265142385)
def q11EdgeS005G019082E2LogH3 : Rat := ((185001083752241445487604590805013936574670953566871 : Rat) / 1287292163262299116412285903270406642253985218765677)
def q11EdgeS005G019082E2LogH4 : Rat := ((5028703295696126437350580 : Rat) / 44976523711003611090060411)
def q11EdgeS005G019082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082E2LogP1 : Rat := ((31311772251280760677201 : Rat) / 4088774882818510099096401)
def q11EdgeS005G019082E2LogP2 : Rat := ((980427081516075835764187306856764364121194401 : Rat) / 16718080042367520992367349393122164185116691152801)
def q11EdgeS005G019082E2LogP3 : Rat := ((30698909485419243736045366975821281731752188399786717338261729551601 : Rat) / 68356465766181732998379135351527297264902342399624839696123004781120169201)
def q11EdgeS005G019082E2LogP4 : Rat := ((961237262170130011732169399457361971789321542797120384710002059232941995800940010833748801 : Rat) / 279494200303007212499160308123023611552969752699069879259266930543609060383756906089512026330145601)
def q11EdgeS005G019082E2LogP5 : Rat := ((30098042232515766567095367126928499001564021530995937558725144783406793353360777260288439497290380640994281786001 : Rat) / 1142788866092381505118286897848611448321485850676635042281102432550310989141874685616169917120936713808707213409176865082001)
def q11EdgeS005G019082E2LogP6 : Rat := ((942423043593963616235195670598904700176359694076990701088218035606001819722269286780244801620219633961763108749889447074457260521663201 : Rat) / 4672606412043175217720544825173412013417910225982684824854050932416263406298708374742628553801658768164228707852330982700221226525518340598868978401)
theorem q11EdgeS005G019082E2LogH6_exact : hsum (q11EdgeS005G019082E2LogY ^ 2) 6 0 = q11EdgeS005G019082E2LogH6 := by
  have hBridge1 : q11EdgeS005G019082E2LogY = N3.frac (-176951327351) (2022071928201) := by simp only [q11EdgeS005G019082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-176951327351 : Int) * (-176951327351 : Int) * (4088774882818510099096401 : Int) = (31311772251280760677201 : Int) * 2022071928201 * 2022071928201 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) = N3.frac (31311772251280760677201) (4088774882818510099096401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E2LogY ^ 2) = (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) := pow_two q11EdgeS005G019082E2LogY
  have hBridge8 : (q11EdgeS005G019082E2LogY ^ 2) = N3.frac (31311772251280760677201) (4088774882818510099096401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G019082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G019082E2LogH5_exact : hsum (q11EdgeS005G019082E2LogY ^ 2) 5 1 = q11EdgeS005G019082E2LogH5 := by
  have hBridge1 : q11EdgeS005G019082E2LogY = N3.frac (-176951327351) (2022071928201) := by simp only [q11EdgeS005G019082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-176951327351 : Int) * (-176951327351 : Int) * (4088774882818510099096401 : Int) = (31311772251280760677201 : Int) * 2022071928201 * 2022071928201 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) = N3.frac (31311772251280760677201) (4088774882818510099096401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E2LogY ^ 2) = (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) := pow_two q11EdgeS005G019082E2LogY
  have hBridge8 : (q11EdgeS005G019082E2LogY ^ 2) = N3.frac (31311772251280760677201) (4088774882818510099096401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31311772251280760677201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4088774882818510099096401 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082E2LogY ^ 2) * q11EdgeS005G019082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082E2LogY ^ 2) * q11EdgeS005G019082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082E2LogY ^ 2) * q11EdgeS005G019082E2LogH6)) = q11EdgeS005G019082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082E2LogY ^ 2) 5 0 q11EdgeS005G019082E2LogH6 q11EdgeS005G019082E2LogH5 q11EdgeS005G019082E2LogH6_exact hBridge32
theorem q11EdgeS005G019082E2LogH4_exact : hsum (q11EdgeS005G019082E2LogY ^ 2) 4 2 = q11EdgeS005G019082E2LogH4 := by
  have hBridge1 : q11EdgeS005G019082E2LogY = N3.frac (-176951327351) (2022071928201) := by simp only [q11EdgeS005G019082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-176951327351 : Int) * (-176951327351 : Int) * (4088774882818510099096401 : Int) = (31311772251280760677201 : Int) * 2022071928201 * 2022071928201 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) = N3.frac (31311772251280760677201) (4088774882818510099096401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E2LogY ^ 2) = (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) := pow_two q11EdgeS005G019082E2LogY
  have hBridge8 : (q11EdgeS005G019082E2LogY ^ 2) = N3.frac (31311772251280760677201) (4088774882818510099096401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082E2LogH4 = N3.frac (5028703295696126437350580) (44976523711003611090060411) := by simp only [q11EdgeS005G019082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44976523711003611090060411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31311772251280760677201 : Int) * (1 : Int) * (44976523711003611090060411 : Int) = (31311772251280760677201 : Int) * 4088774882818510099096401 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082E2LogY ^ 2) * q11EdgeS005G019082E2LogH5) = N3.frac (31311772251280760677201) (44976523711003611090060411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44976523711003611090060411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (44976523711003611090060411 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44976523711003611090060411 + (31311772251280760677201 : Int) * 9) * (44976523711003611090060411 : Int) = (5028703295696126437350580 : Int) * 9 * 44976523711003611090060411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082E2LogY ^ 2) * q11EdgeS005G019082E2LogH5)) = N3.frac (5028703295696126437350580) (44976523711003611090060411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44976523711003611090060411 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (44976523711003611090060411 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5028703295696126437350580 : Int) * 44976523711003611090060411 = (5028703295696126437350580 : Int) * 44976523711003611090060411 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082E2LogY ^ 2) * q11EdgeS005G019082E2LogH5)) = q11EdgeS005G019082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082E2LogY ^ 2) 4 1 q11EdgeS005G019082E2LogH5 q11EdgeS005G019082E2LogH4 q11EdgeS005G019082E2LogH5_exact hBridge32
theorem q11EdgeS005G019082E2LogH3_exact : hsum (q11EdgeS005G019082E2LogY ^ 2) 3 3 = q11EdgeS005G019082E2LogH3 := by
  have hBridge1 : q11EdgeS005G019082E2LogY = N3.frac (-176951327351) (2022071928201) := by simp only [q11EdgeS005G019082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-176951327351 : Int) * (-176951327351 : Int) * (4088774882818510099096401 : Int) = (31311772251280760677201 : Int) * 2022071928201 * 2022071928201 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) = N3.frac (31311772251280760677201) (4088774882818510099096401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E2LogY ^ 2) = (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) := pow_two q11EdgeS005G019082E2LogY
  have hBridge8 : (q11EdgeS005G019082E2LogY ^ 2) = N3.frac (31311772251280760677201) (4088774882818510099096401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082E2LogH3 = N3.frac (185001083752241445487604590805013936574670953566871) (1287292163262299116412285903270406642253985218765677) := by simp only [q11EdgeS005G019082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082E2LogH4 = N3.frac (5028703295696126437350580) (44976523711003611090060411) := by simp only [q11EdgeS005G019082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (44976523711003611090060411 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (183898880466042730916040843324343806036283602680811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31311772251280760677201 : Int) * (5028703295696126437350580 : Int) * (183898880466042730916040843324343806036283602680811 : Int) = (157457612314102081651963925810018648341050126580 : Int) * 4088774882818510099096401 * 44976523711003611090060411 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082E2LogY ^ 2) * q11EdgeS005G019082E2LogH4) = N3.frac (157457612314102081651963925810018648341050126580) (183898880466042730916040843324343806036283602680811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (183898880466042730916040843324343806036283602680811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1287292163262299116412285903270406642253985218765677 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 183898880466042730916040843324343806036283602680811 + (157457612314102081651963925810018648341050126580 : Int) * 7) * (1287292163262299116412285903270406642253985218765677 : Int) = (185001083752241445487604590805013936574670953566871 : Int) * 7 * 183898880466042730916040843324343806036283602680811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082E2LogY ^ 2) * q11EdgeS005G019082E2LogH4)) = N3.frac (185001083752241445487604590805013936574670953566871) (1287292163262299116412285903270406642253985218765677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1287292163262299116412285903270406642253985218765677 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1287292163262299116412285903270406642253985218765677 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (185001083752241445487604590805013936574670953566871 : Int) * 1287292163262299116412285903270406642253985218765677 = (185001083752241445487604590805013936574670953566871 : Int) * 1287292163262299116412285903270406642253985218765677 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082E2LogY ^ 2) * q11EdgeS005G019082E2LogH4)) = q11EdgeS005G019082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082E2LogY ^ 2) 3 2 q11EdgeS005G019082E2LogH4 q11EdgeS005G019082E2LogH3 q11EdgeS005G019082E2LogH4_exact hBridge32
theorem q11EdgeS005G019082E2LogH2_exact : hsum (q11EdgeS005G019082E2LogY ^ 2) 2 4 = q11EdgeS005G019082E2LogH2 := by
  have hBridge1 : q11EdgeS005G019082E2LogY = N3.frac (-176951327351) (2022071928201) := by simp only [q11EdgeS005G019082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-176951327351 : Int) * (-176951327351 : Int) * (4088774882818510099096401 : Int) = (31311772251280760677201 : Int) * 2022071928201 * 2022071928201 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) = N3.frac (31311772251280760677201) (4088774882818510099096401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E2LogY ^ 2) = (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) := pow_two q11EdgeS005G019082E2LogY
  have hBridge8 : (q11EdgeS005G019082E2LogY ^ 2) = N3.frac (31311772251280760677201) (4088774882818510099096401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082E2LogH2 = N3.frac (5292411422999444949282333946153428910004844305590761698251090368788246068832) (26317239319979967204375967110338009446987401823855563283007356840731265142385) := by simp only [q11EdgeS005G019082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082E2LogH3 = N3.frac (185001083752241445487604590805013936574670953566871) (1287292163262299116412285903270406642253985218765677) := by simp only [q11EdgeS005G019082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1287292163262299116412285903270406642253985218765677 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5263447863995993440875193422067601889397480364771112656601471368146253028477 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31311772251280760677201 : Int) * (185001083752241445487604590805013936574670953566871 : Int) * (5263447863995993440875193422067601889397480364771112656601471368146253028477 : Int) = (5792711800690301681428104817165404121472788163929808329923800128398608071 : Int) * 4088774882818510099096401 * 1287292163262299116412285903270406642253985218765677 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082E2LogY ^ 2) * q11EdgeS005G019082E2LogH3) = N3.frac (5792711800690301681428104817165404121472788163929808329923800128398608071) (5263447863995993440875193422067601889397480364771112656601471368146253028477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5263447863995993440875193422067601889397480364771112656601471368146253028477 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (26317239319979967204375967110338009446987401823855563283007356840731265142385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5263447863995993440875193422067601889397480364771112656601471368146253028477 + (5792711800690301681428104817165404121472788163929808329923800128398608071 : Int) * 5) * (26317239319979967204375967110338009446987401823855563283007356840731265142385 : Int) = (5292411422999444949282333946153428910004844305590761698251090368788246068832 : Int) * 5 * 5263447863995993440875193422067601889397480364771112656601471368146253028477 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082E2LogY ^ 2) * q11EdgeS005G019082E2LogH3)) = N3.frac (5292411422999444949282333946153428910004844305590761698251090368788246068832) (26317239319979967204375967110338009446987401823855563283007356840731265142385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26317239319979967204375967110338009446987401823855563283007356840731265142385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26317239319979967204375967110338009446987401823855563283007356840731265142385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5292411422999444949282333946153428910004844305590761698251090368788246068832 : Int) * 26317239319979967204375967110338009446987401823855563283007356840731265142385 = (5292411422999444949282333946153428910004844305590761698251090368788246068832 : Int) * 26317239319979967204375967110338009446987401823855563283007356840731265142385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082E2LogY ^ 2) * q11EdgeS005G019082E2LogH3)) = q11EdgeS005G019082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082E2LogY ^ 2) 2 3 q11EdgeS005G019082E2LogH3 q11EdgeS005G019082E2LogH2 q11EdgeS005G019082E2LogH3_exact hBridge32
theorem q11EdgeS005G019082E2LogH1_exact : hsum (q11EdgeS005G019082E2LogY ^ 2) 1 5 = q11EdgeS005G019082E2LogH1 := by
  have hBridge1 : q11EdgeS005G019082E2LogY = N3.frac (-176951327351) (2022071928201) := by simp only [q11EdgeS005G019082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-176951327351 : Int) * (-176951327351 : Int) * (4088774882818510099096401 : Int) = (31311772251280760677201 : Int) * 2022071928201 * 2022071928201 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) = N3.frac (31311772251280760677201) (4088774882818510099096401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E2LogY ^ 2) = (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) := pow_two q11EdgeS005G019082E2LogY
  have hBridge8 : (q11EdgeS005G019082E2LogY ^ 2) = N3.frac (31311772251280760677201) (4088774882818510099096401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082E2LogH1 = N3.frac (36034137153356294281958727861104986706674910323953827852615936443914516964617760905201596344081118027) (107605267116657776812176718627364090447893354789141903514817768259289488247746408844462130137106056385) := by simp only [q11EdgeS005G019082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082E2LogH2 = N3.frac (5292411422999444949282333946153428910004844305590761698251090368788246068832) (26317239319979967204375967110338009446987401823855563283007356840731265142385) := by simp only [q11EdgeS005G019082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26317239319979967204375967110338009446987401823855563283007356840731265142385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (107605267116657776812176718627364090447893354789141903514817768259289488247746408844462130137106056385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31311772251280760677201 : Int) * (5292411422999444949282333946153428910004844305590761698251090368788246068832 : Int) * (107605267116657776812176718627364090447893354789141903514817768259289488247746408844462130137106056385 : Int) = (165714781137035344566488318650289890710458727573193347676680357484687548702291290380886298379099232 : Int) * 4088774882818510099096401 * 26317239319979967204375967110338009446987401823855563283007356840731265142385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082E2LogY ^ 2) * q11EdgeS005G019082E2LogH2) = N3.frac (165714781137035344566488318650289890710458727573193347676680357484687548702291290380886298379099232) (107605267116657776812176718627364090447893354789141903514817768259289488247746408844462130137106056385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (107605267116657776812176718627364090447893354789141903514817768259289488247746408844462130137106056385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (107605267116657776812176718627364090447893354789141903514817768259289488247746408844462130137106056385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 107605267116657776812176718627364090447893354789141903514817768259289488247746408844462130137106056385 + (165714781137035344566488318650289890710458727573193347676680357484687548702291290380886298379099232 : Int) * 3) * (107605267116657776812176718627364090447893354789141903514817768259289488247746408844462130137106056385 : Int) = (36034137153356294281958727861104986706674910323953827852615936443914516964617760905201596344081118027 : Int) * 3 * 107605267116657776812176718627364090447893354789141903514817768259289488247746408844462130137106056385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082E2LogY ^ 2) * q11EdgeS005G019082E2LogH2)) = N3.frac (36034137153356294281958727861104986706674910323953827852615936443914516964617760905201596344081118027) (107605267116657776812176718627364090447893354789141903514817768259289488247746408844462130137106056385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107605267116657776812176718627364090447893354789141903514817768259289488247746408844462130137106056385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (107605267116657776812176718627364090447893354789141903514817768259289488247746408844462130137106056385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (36034137153356294281958727861104986706674910323953827852615936443914516964617760905201596344081118027 : Int) * 107605267116657776812176718627364090447893354789141903514817768259289488247746408844462130137106056385 = (36034137153356294281958727861104986706674910323953827852615936443914516964617760905201596344081118027 : Int) * 107605267116657776812176718627364090447893354789141903514817768259289488247746408844462130137106056385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082E2LogY ^ 2) * q11EdgeS005G019082E2LogH2)) = q11EdgeS005G019082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082E2LogY ^ 2) 1 4 q11EdgeS005G019082E2LogH2 q11EdgeS005G019082E2LogH1 q11EdgeS005G019082E2LogH2_exact hBridge32
theorem q11EdgeS005G019082E2LogH0_exact : hsum (q11EdgeS005G019082E2LogY ^ 2) 0 6 = q11EdgeS005G019082E2LogH0 := by
  have hBridge1 : q11EdgeS005G019082E2LogY = N3.frac (-176951327351) (2022071928201) := by simp only [q11EdgeS005G019082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-176951327351 : Int) * (-176951327351 : Int) * (4088774882818510099096401 : Int) = (31311772251280760677201 : Int) * 2022071928201 * 2022071928201 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) = N3.frac (31311772251280760677201) (4088774882818510099096401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E2LogY ^ 2) = (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) := pow_two q11EdgeS005G019082E2LogY
  have hBridge8 : (q11EdgeS005G019082E2LogY ^ 2) = N3.frac (31311772251280760677201) (4088774882818510099096401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082E2LogH0 = N3.frac (441102006141384186186104010964256653885202856146399906316354716351374429635665899332497002963035993718836142091815430785572812) (439973713445566879470540455671715407603772052510504491278224436531869730819621753962225418091560634816352277162533093056570385) := by simp only [q11EdgeS005G019082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082E2LogH1 = N3.frac (36034137153356294281958727861104986706674910323953827852615936443914516964617760905201596344081118027) (107605267116657776812176718627364090447893354789141903514817768259289488247746408844462130137106056385) := by simp only [q11EdgeS005G019082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (107605267116657776812176718627364090447893354789141903514817768259289488247746408844462130137106056385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (439973713445566879470540455671715407603772052510504491278224436531869730819621753962225418091560634816352277162533093056570385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31311772251280760677201 : Int) * (36034137153356294281958727861104986706674910323953827852615936443914516964617760905201596344081118027 : Int) * (439973713445566879470540455671715407603772052510504491278224436531869730819621753962225418091560634816352277162533093056570385 : Int) = (1128292695817306715563555292541246281430803635895415038130279819504698816044145370271584871475358902483864929282337729002427 : Int) * 4088774882818510099096401 * 107605267116657776812176718627364090447893354789141903514817768259289488247746408844462130137106056385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082E2LogY ^ 2) * q11EdgeS005G019082E2LogH1) = N3.frac (1128292695817306715563555292541246281430803635895415038130279819504698816044145370271584871475358902483864929282337729002427) (439973713445566879470540455671715407603772052510504491278224436531869730819621753962225418091560634816352277162533093056570385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (439973713445566879470540455671715407603772052510504491278224436531869730819621753962225418091560634816352277162533093056570385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (439973713445566879470540455671715407603772052510504491278224436531869730819621753962225418091560634816352277162533093056570385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 439973713445566879470540455671715407603772052510504491278224436531869730819621753962225418091560634816352277162533093056570385 + (1128292695817306715563555292541246281430803635895415038130279819504698816044145370271584871475358902483864929282337729002427 : Int) * 1) * (439973713445566879470540455671715407603772052510504491278224436531869730819621753962225418091560634816352277162533093056570385 : Int) = (441102006141384186186104010964256653885202856146399906316354716351374429635665899332497002963035993718836142091815430785572812 : Int) * 1 * 439973713445566879470540455671715407603772052510504491278224436531869730819621753962225418091560634816352277162533093056570385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082E2LogY ^ 2) * q11EdgeS005G019082E2LogH1)) = N3.frac (441102006141384186186104010964256653885202856146399906316354716351374429635665899332497002963035993718836142091815430785572812) (439973713445566879470540455671715407603772052510504491278224436531869730819621753962225418091560634816352277162533093056570385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (439973713445566879470540455671715407603772052510504491278224436531869730819621753962225418091560634816352277162533093056570385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (439973713445566879470540455671715407603772052510504491278224436531869730819621753962225418091560634816352277162533093056570385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (441102006141384186186104010964256653885202856146399906316354716351374429635665899332497002963035993718836142091815430785572812 : Int) * 439973713445566879470540455671715407603772052510504491278224436531869730819621753962225418091560634816352277162533093056570385 = (441102006141384186186104010964256653885202856146399906316354716351374429635665899332497002963035993718836142091815430785572812 : Int) * 439973713445566879470540455671715407603772052510504491278224436531869730819621753962225418091560634816352277162533093056570385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082E2LogY ^ 2) * q11EdgeS005G019082E2LogH1)) = q11EdgeS005G019082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082E2LogY ^ 2) 0 5 q11EdgeS005G019082E2LogH1 q11EdgeS005G019082E2LogH0 q11EdgeS005G019082E2LogH1_exact hBridge32
theorem q11EdgeS005G019082E2LogP0_exact : (q11EdgeS005G019082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G019082E2LogP0 := by
  have hBridge1 : q11EdgeS005G019082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G019082E2LogP1_exact : (q11EdgeS005G019082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G019082E2LogP1 := by
  have hBridge1 : q11EdgeS005G019082E2LogP1 = N3.frac (31311772251280760677201) (4088774882818510099096401) := by simp only [q11EdgeS005G019082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082E2LogY = N3.frac (-176951327351) (2022071928201) := by simp only [q11EdgeS005G019082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-176951327351 : Int) * (-176951327351 : Int) * (4088774882818510099096401 : Int) = (31311772251280760677201 : Int) * 2022071928201 * 2022071928201 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) = N3.frac (31311772251280760677201) (4088774882818510099096401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E2LogY ^ 2) = (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) := pow_two q11EdgeS005G019082E2LogY
  have hBridge10 : (q11EdgeS005G019082E2LogY ^ 2) = N3.frac (31311772251280760677201) (4088774882818510099096401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (31311772251280760677201 : Int) * (4088774882818510099096401 : Int) = (31311772251280760677201 : Int) * 1 * 4088774882818510099096401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082E2LogP0 * (q11EdgeS005G019082E2LogY ^ 2)) = N3.frac (31311772251280760677201) (4088774882818510099096401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31311772251280760677201 : Int) * 4088774882818510099096401 = (31311772251280760677201 : Int) * 4088774882818510099096401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082E2LogP0 * (q11EdgeS005G019082E2LogY ^ 2)) = q11EdgeS005G019082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E2LogY ^ 2) 0 q11EdgeS005G019082E2LogP0 q11EdgeS005G019082E2LogP1 q11EdgeS005G019082E2LogP0_exact hBridge19
theorem q11EdgeS005G019082E2LogP2_exact : (q11EdgeS005G019082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G019082E2LogP2 := by
  have hBridge1 : q11EdgeS005G019082E2LogP2 = N3.frac (980427081516075835764187306856764364121194401) (16718080042367520992367349393122164185116691152801) := by simp only [q11EdgeS005G019082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082E2LogP1 = N3.frac (31311772251280760677201) (4088774882818510099096401) := by simp only [q11EdgeS005G019082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082E2LogY = N3.frac (-176951327351) (2022071928201) := by simp only [q11EdgeS005G019082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-176951327351 : Int) * (-176951327351 : Int) * (4088774882818510099096401 : Int) = (31311772251280760677201 : Int) * 2022071928201 * 2022071928201 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) = N3.frac (31311772251280760677201) (4088774882818510099096401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E2LogY ^ 2) = (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) := pow_two q11EdgeS005G019082E2LogY
  have hBridge10 : (q11EdgeS005G019082E2LogY ^ 2) = N3.frac (31311772251280760677201) (4088774882818510099096401) := hBridge9.trans hBridge8
  have hInt11 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16718080042367520992367349393122164185116691152801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31311772251280760677201 : Int) * (31311772251280760677201 : Int) * (16718080042367520992367349393122164185116691152801 : Int) = (980427081516075835764187306856764364121194401 : Int) * 4088774882818510099096401 * 4088774882818510099096401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082E2LogP1 * (q11EdgeS005G019082E2LogY ^ 2)) = N3.frac (980427081516075835764187306856764364121194401) (16718080042367520992367349393122164185116691152801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16718080042367520992367349393122164185116691152801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16718080042367520992367349393122164185116691152801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (980427081516075835764187306856764364121194401 : Int) * 16718080042367520992367349393122164185116691152801 = (980427081516075835764187306856764364121194401 : Int) * 16718080042367520992367349393122164185116691152801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082E2LogP1 * (q11EdgeS005G019082E2LogY ^ 2)) = q11EdgeS005G019082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E2LogY ^ 2) 1 q11EdgeS005G019082E2LogP1 q11EdgeS005G019082E2LogP2 q11EdgeS005G019082E2LogP1_exact hBridge19
theorem q11EdgeS005G019082E2LogP3_exact : (q11EdgeS005G019082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G019082E2LogP3 := by
  have hBridge1 : q11EdgeS005G019082E2LogP3 = N3.frac (30698909485419243736045366975821281731752188399786717338261729551601) (68356465766181732998379135351527297264902342399624839696123004781120169201) := by simp only [q11EdgeS005G019082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082E2LogP2 = N3.frac (980427081516075835764187306856764364121194401) (16718080042367520992367349393122164185116691152801) := by simp only [q11EdgeS005G019082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082E2LogY = N3.frac (-176951327351) (2022071928201) := by simp only [q11EdgeS005G019082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-176951327351 : Int) * (-176951327351 : Int) * (4088774882818510099096401 : Int) = (31311772251280760677201 : Int) * 2022071928201 * 2022071928201 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) = N3.frac (31311772251280760677201) (4088774882818510099096401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E2LogY ^ 2) = (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) := pow_two q11EdgeS005G019082E2LogY
  have hBridge10 : (q11EdgeS005G019082E2LogY ^ 2) = N3.frac (31311772251280760677201) (4088774882818510099096401) := hBridge9.trans hBridge8
  have hInt11 : (16718080042367520992367349393122164185116691152801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (68356465766181732998379135351527297264902342399624839696123004781120169201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (980427081516075835764187306856764364121194401 : Int) * (31311772251280760677201 : Int) * (68356465766181732998379135351527297264902342399624839696123004781120169201 : Int) = (30698909485419243736045366975821281731752188399786717338261729551601 : Int) * 16718080042367520992367349393122164185116691152801 * 4088774882818510099096401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082E2LogP2 * (q11EdgeS005G019082E2LogY ^ 2)) = N3.frac (30698909485419243736045366975821281731752188399786717338261729551601) (68356465766181732998379135351527297264902342399624839696123004781120169201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68356465766181732998379135351527297264902342399624839696123004781120169201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (68356465766181732998379135351527297264902342399624839696123004781120169201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30698909485419243736045366975821281731752188399786717338261729551601 : Int) * 68356465766181732998379135351527297264902342399624839696123004781120169201 = (30698909485419243736045366975821281731752188399786717338261729551601 : Int) * 68356465766181732998379135351527297264902342399624839696123004781120169201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082E2LogP2 * (q11EdgeS005G019082E2LogY ^ 2)) = q11EdgeS005G019082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E2LogY ^ 2) 2 q11EdgeS005G019082E2LogP2 q11EdgeS005G019082E2LogP3 q11EdgeS005G019082E2LogP2_exact hBridge19
theorem q11EdgeS005G019082E2LogP4_exact : (q11EdgeS005G019082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G019082E2LogP4 := by
  have hBridge1 : q11EdgeS005G019082E2LogP4 = N3.frac (961237262170130011732169399457361971789321542797120384710002059232941995800940010833748801) (279494200303007212499160308123023611552969752699069879259266930543609060383756906089512026330145601) := by simp only [q11EdgeS005G019082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082E2LogP3 = N3.frac (30698909485419243736045366975821281731752188399786717338261729551601) (68356465766181732998379135351527297264902342399624839696123004781120169201) := by simp only [q11EdgeS005G019082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082E2LogY = N3.frac (-176951327351) (2022071928201) := by simp only [q11EdgeS005G019082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-176951327351 : Int) * (-176951327351 : Int) * (4088774882818510099096401 : Int) = (31311772251280760677201 : Int) * 2022071928201 * 2022071928201 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) = N3.frac (31311772251280760677201) (4088774882818510099096401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E2LogY ^ 2) = (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) := pow_two q11EdgeS005G019082E2LogY
  have hBridge10 : (q11EdgeS005G019082E2LogY ^ 2) = N3.frac (31311772251280760677201) (4088774882818510099096401) := hBridge9.trans hBridge8
  have hInt11 : (68356465766181732998379135351527297264902342399624839696123004781120169201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (279494200303007212499160308123023611552969752699069879259266930543609060383756906089512026330145601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30698909485419243736045366975821281731752188399786717338261729551601 : Int) * (31311772251280760677201 : Int) * (279494200303007212499160308123023611552969752699069879259266930543609060383756906089512026330145601 : Int) = (961237262170130011732169399457361971789321542797120384710002059232941995800940010833748801 : Int) * 68356465766181732998379135351527297264902342399624839696123004781120169201 * 4088774882818510099096401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082E2LogP3 * (q11EdgeS005G019082E2LogY ^ 2)) = N3.frac (961237262170130011732169399457361971789321542797120384710002059232941995800940010833748801) (279494200303007212499160308123023611552969752699069879259266930543609060383756906089512026330145601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (279494200303007212499160308123023611552969752699069879259266930543609060383756906089512026330145601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (279494200303007212499160308123023611552969752699069879259266930543609060383756906089512026330145601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (961237262170130011732169399457361971789321542797120384710002059232941995800940010833748801 : Int) * 279494200303007212499160308123023611552969752699069879259266930543609060383756906089512026330145601 = (961237262170130011732169399457361971789321542797120384710002059232941995800940010833748801 : Int) * 279494200303007212499160308123023611552969752699069879259266930543609060383756906089512026330145601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082E2LogP3 * (q11EdgeS005G019082E2LogY ^ 2)) = q11EdgeS005G019082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E2LogY ^ 2) 3 q11EdgeS005G019082E2LogP3 q11EdgeS005G019082E2LogP4 q11EdgeS005G019082E2LogP3_exact hBridge19
theorem q11EdgeS005G019082E2LogP5_exact : (q11EdgeS005G019082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G019082E2LogP5 := by
  have hBridge1 : q11EdgeS005G019082E2LogP5 = N3.frac (30098042232515766567095367126928499001564021530995937558725144783406793353360777260288439497290380640994281786001) (1142788866092381505118286897848611448321485850676635042281102432550310989141874685616169917120936713808707213409176865082001) := by simp only [q11EdgeS005G019082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082E2LogP4 = N3.frac (961237262170130011732169399457361971789321542797120384710002059232941995800940010833748801) (279494200303007212499160308123023611552969752699069879259266930543609060383756906089512026330145601) := by simp only [q11EdgeS005G019082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082E2LogY = N3.frac (-176951327351) (2022071928201) := by simp only [q11EdgeS005G019082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-176951327351 : Int) * (-176951327351 : Int) * (4088774882818510099096401 : Int) = (31311772251280760677201 : Int) * 2022071928201 * 2022071928201 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) = N3.frac (31311772251280760677201) (4088774882818510099096401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E2LogY ^ 2) = (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) := pow_two q11EdgeS005G019082E2LogY
  have hBridge10 : (q11EdgeS005G019082E2LogY ^ 2) = N3.frac (31311772251280760677201) (4088774882818510099096401) := hBridge9.trans hBridge8
  have hInt11 : (279494200303007212499160308123023611552969752699069879259266930543609060383756906089512026330145601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1142788866092381505118286897848611448321485850676635042281102432550310989141874685616169917120936713808707213409176865082001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (961237262170130011732169399457361971789321542797120384710002059232941995800940010833748801 : Int) * (31311772251280760677201 : Int) * (1142788866092381505118286897848611448321485850676635042281102432550310989141874685616169917120936713808707213409176865082001 : Int) = (30098042232515766567095367126928499001564021530995937558725144783406793353360777260288439497290380640994281786001 : Int) * 279494200303007212499160308123023611552969752699069879259266930543609060383756906089512026330145601 * 4088774882818510099096401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082E2LogP4 * (q11EdgeS005G019082E2LogY ^ 2)) = N3.frac (30098042232515766567095367126928499001564021530995937558725144783406793353360777260288439497290380640994281786001) (1142788866092381505118286897848611448321485850676635042281102432550310989141874685616169917120936713808707213409176865082001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1142788866092381505118286897848611448321485850676635042281102432550310989141874685616169917120936713808707213409176865082001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1142788866092381505118286897848611448321485850676635042281102432550310989141874685616169917120936713808707213409176865082001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30098042232515766567095367126928499001564021530995937558725144783406793353360777260288439497290380640994281786001 : Int) * 1142788866092381505118286897848611448321485850676635042281102432550310989141874685616169917120936713808707213409176865082001 = (30098042232515766567095367126928499001564021530995937558725144783406793353360777260288439497290380640994281786001 : Int) * 1142788866092381505118286897848611448321485850676635042281102432550310989141874685616169917120936713808707213409176865082001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082E2LogP4 * (q11EdgeS005G019082E2LogY ^ 2)) = q11EdgeS005G019082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E2LogY ^ 2) 4 q11EdgeS005G019082E2LogP4 q11EdgeS005G019082E2LogP5 q11EdgeS005G019082E2LogP4_exact hBridge19
theorem q11EdgeS005G019082E2LogP6_exact : (q11EdgeS005G019082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G019082E2LogP6 := by
  have hBridge1 : q11EdgeS005G019082E2LogP6 = N3.frac (942423043593963616235195670598904700176359694076990701088218035606001819722269286780244801620219633961763108749889447074457260521663201) (4672606412043175217720544825173412013417910225982684824854050932416263406298708374742628553801658768164228707852330982700221226525518340598868978401) := by simp only [q11EdgeS005G019082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082E2LogP5 = N3.frac (30098042232515766567095367126928499001564021530995937558725144783406793353360777260288439497290380640994281786001) (1142788866092381505118286897848611448321485850676635042281102432550310989141874685616169917120936713808707213409176865082001) := by simp only [q11EdgeS005G019082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082E2LogY = N3.frac (-176951327351) (2022071928201) := by simp only [q11EdgeS005G019082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-176951327351 : Int) * (-176951327351 : Int) * (4088774882818510099096401 : Int) = (31311772251280760677201 : Int) * 2022071928201 * 2022071928201 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) = N3.frac (31311772251280760677201) (4088774882818510099096401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E2LogY ^ 2) = (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) := pow_two q11EdgeS005G019082E2LogY
  have hBridge10 : (q11EdgeS005G019082E2LogY ^ 2) = N3.frac (31311772251280760677201) (4088774882818510099096401) := hBridge9.trans hBridge8
  have hInt11 : (1142788866092381505118286897848611448321485850676635042281102432550310989141874685616169917120936713808707213409176865082001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4672606412043175217720544825173412013417910225982684824854050932416263406298708374742628553801658768164228707852330982700221226525518340598868978401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30098042232515766567095367126928499001564021530995937558725144783406793353360777260288439497290380640994281786001 : Int) * (31311772251280760677201 : Int) * (4672606412043175217720544825173412013417910225982684824854050932416263406298708374742628553801658768164228707852330982700221226525518340598868978401 : Int) = (942423043593963616235195670598904700176359694076990701088218035606001819722269286780244801620219633961763108749889447074457260521663201 : Int) * 1142788866092381505118286897848611448321485850676635042281102432550310989141874685616169917120936713808707213409176865082001 * 4088774882818510099096401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082E2LogP5 * (q11EdgeS005G019082E2LogY ^ 2)) = N3.frac (942423043593963616235195670598904700176359694076990701088218035606001819722269286780244801620219633961763108749889447074457260521663201) (4672606412043175217720544825173412013417910225982684824854050932416263406298708374742628553801658768164228707852330982700221226525518340598868978401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4672606412043175217720544825173412013417910225982684824854050932416263406298708374742628553801658768164228707852330982700221226525518340598868978401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4672606412043175217720544825173412013417910225982684824854050932416263406298708374742628553801658768164228707852330982700221226525518340598868978401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (942423043593963616235195670598904700176359694076990701088218035606001819722269286780244801620219633961763108749889447074457260521663201 : Int) * 4672606412043175217720544825173412013417910225982684824854050932416263406298708374742628553801658768164228707852330982700221226525518340598868978401 = (942423043593963616235195670598904700176359694076990701088218035606001819722269286780244801620219633961763108749889447074457260521663201 : Int) * 4672606412043175217720544825173412013417910225982684824854050932416263406298708374742628553801658768164228707852330982700221226525518340598868978401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082E2LogP5 * (q11EdgeS005G019082E2LogY ^ 2)) = q11EdgeS005G019082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E2LogY ^ 2) 5 q11EdgeS005G019082E2LogP5 q11EdgeS005G019082E2LogP6 q11EdgeS005G019082E2LogP5_exact hBridge19
def q11EdgeS005G019082E2LogPositive : QI := ⟨((1331316953689 : Rat) / 1099511627776), ((1331316953691 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G019082E2LogPositive_exact : logPos q11EdgeS005G019082E2LogArgument q11EdgeS005G019082E2LogK = q11EdgeS005G019082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G019082E2LogArgument q11EdgeS005G019082E2LogK q11EdgeS005G019082E2LogDown q11EdgeS005G019082E2LogUp q11EdgeS005G019082E2LogY q11EdgeS005G019082E2LogH0 q11EdgeS005G019082E2LogP6 q11EdgeS005G019082E2LogPositive
    q11EdgeS005G019082E2LogDown_exact q11EdgeS005G019082E2LogUp_exact q11EdgeS005G019082E2LogY_exact q11EdgeS005G019082E2LogH0_exact q11EdgeS005G019082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082E2LogDown = N3.frac (922560300425) (1099511627776) := by simp only [q11EdgeS005G019082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082E2LogUp = N3.frac (461280150213) (549755813888) := by simp only [q11EdgeS005G019082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082E2LogY = N3.frac (-176951327351) (2022071928201) := by simp only [q11EdgeS005G019082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G019082E2LogH0 = N3.frac (441102006141384186186104010964256653885202856146399906316354716351374429635665899332497002963035993718836142091815430785572812) (439973713445566879470540455671715407603772052510504491278224436531869730819621753962225418091560634816352277162533093056570385) := by simp only [q11EdgeS005G019082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082E2LogP6 = N3.frac (942423043593963616235195670598904700176359694076990701088218035606001819722269286780244801620219633961763108749889447074457260521663201) (4672606412043175217720544825173412013417910225982684824854050932416263406298708374742628553801658768164228707852330982700221226525518340598868978401) := by simp only [q11EdgeS005G019082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (922560300425 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G019082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2022071928201 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-176951327351 : Int) * 1 < (0 : Int) * 2022071928201 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G019082E2LogY) = N3.frac (176951327351) (2022071928201) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-176951327351) (2022071928201))
  have hInt18 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (439973713445566879470540455671715407603772052510504491278224436531869730819621753962225418091560634816352277162533093056570385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (889658495104631659426498301175682740910680011220791239486229873541634571786179396159882762877415402408409062607320468550371843169022927385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-176951327351 : Int) * (441102006141384186186104010964256653885202856146399906316354716351374429635665899332497002963035993718836142091815430785572812 : Int) * (889658495104631659426498301175682740910680011220791239486229873541634571786179396159882762877415402408409062607320468550371843169022927385 : Int) = (-78053585483906885518072023051470272322020436573001772202741015978124809037231632217652489563538599077337354034018782190810977744257581012 : Int) * 2022071928201 * 439973713445566879470540455671715407603772052510504491278224436531869730819621753962225418091560634816352277162533093056570385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogH0) = N3.frac (-78053585483906885518072023051470272322020436573001772202741015978124809037231632217652489563538599077337354034018782190810977744257581012) (889658495104631659426498301175682740910680011220791239486229873541634571786179396159882762877415402408409062607320468550371843169022927385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (889658495104631659426498301175682740910680011220791239486229873541634571786179396159882762877415402408409062607320468550371843169022927385 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (889658495104631659426498301175682740910680011220791239486229873541634571786179396159882762877415402408409062607320468550371843169022927385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-78053585483906885518072023051470272322020436573001772202741015978124809037231632217652489563538599077337354034018782190810977744257581012 : Int) * (889658495104631659426498301175682740910680011220791239486229873541634571786179396159882762877415402408409062607320468550371843169022927385 : Int) = (-156107170967813771036144046102940544644040873146003544405482031956249618074463264435304979127077198154674708068037564381621955488515162024 : Int) * 1 * 889658495104631659426498301175682740910680011220791239486229873541634571786179396159882762877415402408409062607320468550371843169022927385 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogH0)) = N3.frac (-156107170967813771036144046102940544644040873146003544405482031956249618074463264435304979127077198154674708068037564381621955488515162024) (889658495104631659426498301175682740910680011220791239486229873541634571786179396159882762877415402408409062607320468550371843169022927385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4672606412043175217720544825173412013417910225982684824854050932416263406298708374742628553801658768164228707852330982700221226525518340598868978401 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9448346257324499620558680058610653674170171415080723153831492737316815681945945531891613806896840214254080376320921619761089509069724078705744856235073091786601 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (176951327351 : Int) * (942423043593963616235195670598904700176359694076990701088218035606001819722269286780244801620219633961763108749889447074457260521663201 : Int) * (9448346257324499620558680058610653674170171415080723153831492737316815681945945531891613806896840214254080376320921619761089509069724078705744856235073091786601 : Int) = (166763008490121199384017847315684751822959531658139797345244261547779801661976960469624394691415539629685340873517099934332675977227514107121510551 : Int) * 2022071928201 * 4672606412043175217720544825173412013417910225982684824854050932416263406298708374742628553801658768164228707852330982700221226525518340598868978401 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G019082E2LogY) * q11EdgeS005G019082E2LogP6) = N3.frac (166763008490121199384017847315684751822959531658139797345244261547779801661976960469624394691415539629685340873517099934332675977227514107121510551) (9448346257324499620558680058610653674170171415080723153831492737316815681945945531891613806896840214254080376320921619761089509069724078705744856235073091786601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2022071928201 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-176951327351 : Int) * (-176951327351 : Int) * (4088774882818510099096401 : Int) = (31311772251280760677201 : Int) * 2022071928201 * 2022071928201 := by decide +kernel
  have hBridge37 : (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) = N3.frac (31311772251280760677201) (4088774882818510099096401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G019082E2LogY ^ 2) = (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogY) := pow_two q11EdgeS005G019082E2LogY
  have hBridge39 : (q11EdgeS005G019082E2LogY ^ 2) = N3.frac (31311772251280760677201) (4088774882818510099096401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4088774882818510099096401 - (31311772251280760677201 : Int) * 1) * (4088774882818510099096401 : Int) = (4057463110567229338419200 : Int) * 1 * 4088774882818510099096401 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G019082E2LogY ^ 2)) = N3.frac (4057463110567229338419200) (4088774882818510099096401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9448346257324499620558680058610653674170171415080723153831492737316815681945945531891613806896840214254080376320921619761089509069724078705744856235073091786601 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4088774882818510099096401 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (9375990973739737526904732237808306579154200470702294192495875616075004267533876271017249873313680239046013229548626576614558319001771437090303483672389694259200 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4057463110567229338419200 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (166763008490121199384017847315684751822959531658139797345244261547779801661976960469624394691415539629685340873517099934332675977227514107121510551 : Int) * 4088774882818510099096401 * (9375990973739737526904732237808306579154200470702294192495875616075004267533876271017249873313680239046013229548626576614558319001771437090303483672389694259200 : Int) = (166763008490121199384017847315684751822959531658139797345244261547779801661976960469624394691415539629685340873517099934332675977227514107121510551 : Int) * 9448346257324499620558680058610653674170171415080723153831492737316815681945945531891613806896840214254080376320921619761089509069724078705744856235073091786601 * (4057463110567229338419200 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G019082E2LogY) * q11EdgeS005G019082E2LogP6) / ((1 : Rat) - (q11EdgeS005G019082E2LogY ^ 2))) = N3.frac (166763008490121199384017847315684751822959531658139797345244261547779801661976960469624394691415539629685340873517099934332675977227514107121510551) (9375990973739737526904732237808306579154200470702294192495875616075004267533876271017249873313680239046013229548626576614558319001771437090303483672389694259200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (9375990973739737526904732237808306579154200470702294192495875616075004267533876271017249873313680239046013229548626576614558319001771437090303483672389694259200 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (4687995486869868763452366118904153289577100235351147096247937808037502133766938135508624936656840119523006614774313288307279159500885718545151741836194847129600 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (166763008490121199384017847315684751822959531658139797345244261547779801661976960469624394691415539629685340873517099934332675977227514107121510551 : Int) * (4687995486869868763452366118904153289577100235351147096247937808037502133766938135508624936656840119523006614774313288307279159500885718545151741836194847129600 : Int) = (166763008490121199384017847315684751822959531658139797345244261547779801661976960469624394691415539629685340873517099934332675977227514107121510551 : Int) * 1 * 9375990973739737526904732237808306579154200470702294192495875616075004267533876271017249873313680239046013229548626576614558319001771437090303483672389694259200 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G019082E2LogY) * q11EdgeS005G019082E2LogP6) / ((1 : Rat) - (q11EdgeS005G019082E2LogY ^ 2)))) = N3.frac (166763008490121199384017847315684751822959531658139797345244261547779801661976960469624394691415539629685340873517099934332675977227514107121510551) (4687995486869868763452366118904153289577100235351147096247937808037502133766938135508624936656840119523006614774313288307279159500885718545151741836194847129600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G019082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G019082E2LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G019082E2LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G019082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((461280150213 : Int) * 1099511627776 - (922560300425 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G019082E2LogUp - q11EdgeS005G019082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (922560300425 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (922560300425 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (922560300425 : Int) = (1 : Int) * 1099511627776 * (922560300425 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082E2LogUp - q11EdgeS005G019082E2LogDown) / q11EdgeS005G019082E2LogDown) = N3.frac (1) (922560300425) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (889658495104631659426498301175682740910680011220791239486229873541634571786179396159882762877415402408409062607320468550371843169022927385 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4687995486869868763452366118904153289577100235351147096247937808037502133766938135508624936656840119523006614774313288307279159500885718545151741836194847129600 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (360975652488979894785832191155619803297436718122038326411091211218887664300054236434164120122576689203271509337622123199660495281568200327976684121387003228979200 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-156107170967813771036144046102940544644040873146003544405482031956249618074463264435304979127077198154674708068037564381621955488515162024 : Int) * 4687995486869868763452366118904153289577100235351147096247937808037502133766938135508624936656840119523006614774313288307279159500885718545151741836194847129600 - (166763008490121199384017847315684751822959531658139797345244261547779801661976960469624394691415539629685340873517099934332675977227514107121510551 : Int) * 889658495104631659426498301175682740910680011220791239486229873541634571786179396159882762877415402408409062607320468550371843169022927385) * (360975652488979894785832191155619803297436718122038326411091211218887664300054236434164120122576689203271509337622123199660495281568200327976684121387003228979200 : Int) = (-63339908749704434815624428775416931032090103049915413062819849593585965974233210256289512875476933200830075623583836301436949875310288291534724552448429959558507 : Int) * 889658495104631659426498301175682740910680011220791239486229873541634571786179396159882762877415402408409062607320468550371843169022927385 * 4687995486869868763452366118904153289577100235351147096247937808037502133766938135508624936656840119523006614774313288307279159500885718545151741836194847129600 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082E2LogY) * q11EdgeS005G019082E2LogP6) / ((1 : Rat) - (q11EdgeS005G019082E2LogY ^ 2))))) = N3.frac (-63339908749704434815624428775416931032090103049915413062819849593585965974233210256289512875476933200830075623583836301436949875310288291534724552448429959558507) (360975652488979894785832191155619803297436718122038326411091211218887664300054236434164120122576689203271509337622123199660495281568200327976684121387003228979200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G019082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (360975652488979894785832191155619803297436718122038326411091211218887664300054236434164120122576689203271509337622123199660495281568200327976684121387003228979200 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (6885064172534559150425571272957225862454161035958067444059204315545800481797299126323015596820386680665426432373468841546258836394657141265424425533046784000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-63339908749704434815624428775416931032090103049915413062819849593585965974233210256289512875476933200830075623583836301436949875310288291534724552448429959558507 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 360975652488979894785832191155619803297436718122038326411091211218887664300054236434164120122576689203271509337622123199660495281568200327976684121387003228979200) * (6885064172534559150425571272957225862454161035958067444059204315545800481797299126323015596820386680665426432373468841546258836394657141265424425533046784000000000000000000000 : Int) = (8336612754771072432122397851317415371559163376830441867224854691747843767769699768230730180069600023130982050444100683420341446618101119576794658580883379705440123325696420481 : Int) * 360975652488979894785832191155619803297436718122038326411091211218887664300054236434164120122576689203271509337622123199660495281568200327976684121387003228979200 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082E2LogY) * q11EdgeS005G019082E2LogP6) / ((1 : Rat) - (q11EdgeS005G019082E2LogY ^ 2))))) + ((q11EdgeS005G019082E2LogK : Rat) * L2.lo)) = N3.frac (8336612754771072432122397851317415371559163376830441867224854691747843767769699768230730180069600023130982050444100683420341446618101119576794658580883379705440123325696420481) (6885064172534559150425571272957225862454161035958067444059204315545800481797299126323015596820386680665426432373468841546258836394657141265424425533046784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (889658495104631659426498301175682740910680011220791239486229873541634571786179396159882762877415402408409062607320468550371843169022927385 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4687995486869868763452366118904153289577100235351147096247937808037502133766938135508624936656840119523006614774313288307279159500885718545151741836194847129600 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (120325217496326631595277397051873267765812239374012775470363737072962554766684745478054706707525563067757169779207374399886831760522733442658894707129001076326400 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-156107170967813771036144046102940544644040873146003544405482031956249618074463264435304979127077198154674708068037564381621955488515162024 : Int) * 4687995486869868763452366118904153289577100235351147096247937808037502133766938135508624936656840119523006614774313288307279159500885718545151741836194847129600 + (166763008490121199384017847315684751822959531658139797345244261547779801661976960469624394691415539629685340873517099934332675977227514107121510551 : Int) * 889658495104631659426498301175682740910680011220791239486229873541634571786179396159882762877415402408409062607320468550371843169022927385) * (120325217496326631595277397051873267765812239374012775470363737072962554766684745478054706707525563067757169779207374399886831760522733442658894707129001076326400 : Int) = (-21113302916559584437438983370237264094534495866044892431648165354931599452651617388944522807854870348015865876826954919647476080640133686478077171758644415644551 : Int) * 889658495104631659426498301175682740910680011220791239486229873541634571786179396159882762877415402408409062607320468550371843169022927385 * 4687995486869868763452366118904153289577100235351147096247937808037502133766938135508624936656840119523006614774313288307279159500885718545151741836194847129600 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082E2LogY) * q11EdgeS005G019082E2LogP6) / ((1 : Rat) - (q11EdgeS005G019082E2LogY ^ 2))))) = N3.frac (-21113302916559584437438983370237264094534495866044892431648165354931599452651617388944522807854870348015865876826954919647476080640133686478077171758644415644551) (120325217496326631595277397051873267765812239374012775470363737072962554766684745478054706707525563067757169779207374399886831760522733442658894707129001076326400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (120325217496326631595277397051873267765812239374012775470363737072962554766684745478054706707525563067757169779207374399886831760522733442658894707129001076326400 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (922560300425 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (120325217496326631595277397051873267765812239374012775470363737072962554766684745478054706707525563067757169779207374399886831760522733442658894707129001076326400 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-21113302916559584437438983370237264094534495866044892431648165354931599452651617388944522807854870348015865876826954919647476080640133686478077171758644415644551 : Int) * 922560300425 + (1 : Int) * 120325217496326631595277397051873267765812239374012775470363737072962554766684745478054706707525563067757169779207374399886831760522733442658894707129001076326400) * (120325217496326631595277397051873267765812239374012775470363737072962554766684745478054706707525563067757169779207374399886831760522733442658894707129001076326400 : Int) = (-21113302916429159122756684692464873000967379382710645625280106938843308085425606553993538963629309619994443045540314397090430050897533371767030533733504949371783 : Int) * 120325217496326631595277397051873267765812239374012775470363737072962554766684745478054706707525563067757169779207374399886831760522733442658894707129001076326400 * 922560300425 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082E2LogY) * q11EdgeS005G019082E2LogP6) / ((1 : Rat) - (q11EdgeS005G019082E2LogY ^ 2))))) + ((q11EdgeS005G019082E2LogUp - q11EdgeS005G019082E2LogDown) / q11EdgeS005G019082E2LogDown)) = N3.frac (-21113302916429159122756684692464873000967379382710645625280106938843308085425606553993538963629309619994443045540314397090430050897533371767030533733504949371783) (120325217496326631595277397051873267765812239374012775470363737072962554766684745478054706707525563067757169779207374399886831760522733442658894707129001076326400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G019082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (120325217496326631595277397051873267765812239374012775470363737072962554766684745478054706707525563067757169779207374399886831760522733442658894707129001076326400 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2295021390844853050141857090985741954151387011986022481353068105181933493932433042107671865606795560221808810791156280515419612131552380421808141844348928000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-21113302916429159122756684692464873000967379382710645625280106938843308085425606553993538963629309619994443045540314397090430050897533371767030533733504949371783 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 120325217496326631595277397051873267765812239374012775470363737072962554766684745478054706707525563067757169779207374399886831760522733442658894707129001076326400) * (2295021390844853050141857090985741954151387011986022481353068105181933493932433042107671865606795560221808810791156280515419612131552380421808141844348928000000000000000000000 : Int) = (2778870918259675088102563848305707161274977964625438603477051187362731105184063010059114950676105235458658259414238690690870923218689170841857946635033099174497544009278910933 : Int) * 120325217496326631595277397051873267765812239374012775470363737072962554766684745478054706707525563067757169779207374399886831760522733442658894707129001076326400 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082E2LogY) * q11EdgeS005G019082E2LogP6) / ((1 : Rat) - (q11EdgeS005G019082E2LogY ^ 2))))) + ((q11EdgeS005G019082E2LogUp - q11EdgeS005G019082E2LogDown) / q11EdgeS005G019082E2LogDown)) + ((q11EdgeS005G019082E2LogK : Rat) * L2.hi)) = N3.frac (2778870918259675088102563848305707161274977964625438603477051187362731105184063010059114950676105235458658259414238690690870923218689170841857946635033099174497544009278910933) (2295021390844853050141857090985741954151387011986022481353068105181933493932433042107671865606795560221808810791156280515419612131552380421808141844348928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6885064172534559150425571272957225862454161035958067444059204315545800481797299126323015596820386680665426432373468841546258836394657141265424425533046784000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1331316953689 : Int) * 6885064172534559150425571272957225862454161035958067444059204315545800481797299126323015596820386680665426432373468841546258836394657141265424425533046784000000000000000000000 ≤ (8336612754771072432122397851317415371559163376830441867224854691747843767769699768230730180069600023130982050444100683420341446618101119576794658580883379705440123325696420481 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (8336612754771072432122397851317415371559163376830441867224854691747843767769699768230730180069600023130982050444100683420341446618101119576794658580883379705440123325696420481 : Int) * 1099511627776 < ((1331316953689 : Int)+1) * 6885064172534559150425571272957225862454161035958067444059204315545800481797299126323015596820386680665426432373468841546258836394657141265424425533046784000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082E2LogY) * q11EdgeS005G019082E2LogP6) / ((1 : Rat) - (q11EdgeS005G019082E2LogY ^ 2))))) + ((q11EdgeS005G019082E2LogK : Rat) * L2.lo))) = N3.frac (1331316953689) 1099511627776 := root129_rdn_cert (1331316953689 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2295021390844853050141857090985741954151387011986022481353068105181933493932433042107671865606795560221808810791156280515419612131552380421808141844348928000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1331316953691 : Int)-1) * 2295021390844853050141857090985741954151387011986022481353068105181933493932433042107671865606795560221808810791156280515419612131552380421808141844348928000000000000000000000 < (2778870918259675088102563848305707161274977964625438603477051187362731105184063010059114950676105235458658259414238690690870923218689170841857946635033099174497544009278910933 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2778870918259675088102563848305707161274977964625438603477051187362731105184063010059114950676105235458658259414238690690870923218689170841857946635033099174497544009278910933 : Int) * 1099511627776 ≤ (1331316953691 : Int) * 2295021390844853050141857090985741954151387011986022481353068105181933493932433042107671865606795560221808810791156280515419612131552380421808141844348928000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082E2LogY) * q11EdgeS005G019082E2LogP6) / ((1 : Rat) - (q11EdgeS005G019082E2LogY ^ 2))))) + ((q11EdgeS005G019082E2LogUp - q11EdgeS005G019082E2LogDown) / q11EdgeS005G019082E2LogDown)) + ((q11EdgeS005G019082E2LogK : Rat) * L2.hi))) = N3.frac (1331316953691) 1099511627776 := root129_rup_cert (1331316953691 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G019082E2LogPositive.lo = N3.frac (1331316953689) (1099511627776) := by simp only [q11EdgeS005G019082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G019082E2LogPositive.hi = N3.frac (1331316953691) (1099511627776) := by simp only [q11EdgeS005G019082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1331316953689 : Int) * 1099511627776 = (1331316953689 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082E2LogY) * q11EdgeS005G019082E2LogP6) / ((1 : Rat) - (q11EdgeS005G019082E2LogY ^ 2))))) + ((q11EdgeS005G019082E2LogK : Rat) * L2.lo))) = q11EdgeS005G019082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1331316953691 : Int) * 1099511627776 = (1331316953691 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G019082E2LogY * q11EdgeS005G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082E2LogY) * q11EdgeS005G019082E2LogP6) / ((1 : Rat) - (q11EdgeS005G019082E2LogY ^ 2))))) + ((q11EdgeS005G019082E2LogUp - q11EdgeS005G019082E2LogDown) / q11EdgeS005G019082E2LogDown)) + ((q11EdgeS005G019082E2LogK : Rat) * L2.hi))) = q11EdgeS005G019082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G019082E2LogValue : QI := ⟨((1331316953689 : Rat) / 1099511627776), ((1331316953691 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G019082E2LogValue_exact : logI q11EdgeS005G019082E2LogArgument = q11EdgeS005G019082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G019082E2LogArgument q11EdgeS005G019082E2LogK q11EdgeS005G019082E2LogPositive q11EdgeS005G019082E2LogValue q11EdgeS005G019082E2LogK_exact q11EdgeS005G019082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082E2LogArgument = N3.frac (378952369849679186193285110455171758998641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 112909296235436908513360843341366025000000 < (378952369849679186193285110455171758998641 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G019082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082E2LogPositive.lo = N3.frac (1331316953689) (1099511627776) := by simp only [q11EdgeS005G019082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G019082E2LogPositive.hi = N3.frac (1331316953691) (1099511627776) := by simp only [q11EdgeS005G019082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G019082E2LogValue.lo = N3.frac (1331316953689) (1099511627776) := by simp only [q11EdgeS005G019082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G019082E2LogValue.hi = N3.frac (1331316953691) (1099511627776) := by simp only [q11EdgeS005G019082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1331316953689 : Int) * 1099511627776 = (1331316953689 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082E2LogPositive.lo = q11EdgeS005G019082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1331316953691 : Int) * 1099511627776 = (1331316953691 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G019082E2LogPositive.hi = q11EdgeS005G019082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G019082E2AtanMagnitude : Rat := ((522775367743612720871 : Rat) / 325051203243750000000)
def q11EdgeS005G019082E2AtanReduced : Rat := ((325051203243750000000 : Rat) / 522775367743612720871)
def q11EdgeS005G019082E2AtanRatio : Rat := ((127327038743887279129 : Rat) / 1370601938730975441742)
def q11EdgeS005G019082E2AtanDown : Rat := ((102143120969 : Rat) / 1099511627776)
def q11EdgeS005G019082E2AtanUp : Rat := ((51071560485 : Rat) / 549755813888)
def q11EdgeS005G019082E2AtanIndex : Nat := 2
theorem q11EdgeS005G019082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G019082E2AtanArgument = q11EdgeS005G019082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G019082E2AtanArgument = N3.frac (-522775367743612720871) (325051203243750000000) := by simp only [q11EdgeS005G019082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-522775367743612720871 : Int) * 1 < (0 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G019082E2AtanArgument) = N3.frac (522775367743612720871) (325051203243750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-522775367743612720871) (325051203243750000000))
  have hBridge8 : q11EdgeS005G019082E2AtanMagnitude = N3.frac (522775367743612720871) (325051203243750000000) := by simp only [q11EdgeS005G019082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (522775367743612720871 : Int) * 325051203243750000000 = (522775367743612720871 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G019082E2AtanArgument) = q11EdgeS005G019082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G019082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G019082E2AtanMagnitude = q11EdgeS005G019082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G019082E2AtanMagnitude = N3.frac (522775367743612720871) (325051203243750000000) := by simp only [q11EdgeS005G019082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 325051203243750000000 < (522775367743612720871 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G019082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (522775367743612720871 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (522775367743612720871 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 325051203243750000000 * (522775367743612720871 : Int) = (325051203243750000000 : Int) * 1 * (522775367743612720871 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G019082E2AtanMagnitude) = N3.frac (325051203243750000000) (522775367743612720871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G019082E2AtanReduced = N3.frac (325051203243750000000) (522775367743612720871) := by simp only [q11EdgeS005G019082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (522775367743612720871 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (522775367743612720871 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (325051203243750000000 : Int) * 522775367743612720871 = (325051203243750000000 : Int) * 522775367743612720871 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G019082E2AtanMagnitude) = q11EdgeS005G019082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G019082E2AtanIndex_exact : atIdx q11EdgeS005G019082E2AtanReduced = q11EdgeS005G019082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G019082E2AtanReduced = N3.frac (325051203243750000000) (522775367743612720871) := by simp only [q11EdgeS005G019082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (522775367743612720871 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 522775367743612720871 ≤ (325051203243750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (522775367743612720871 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 522775367743612720871 ≤ (325051203243750000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (522775367743612720871 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (325051203243750000000 : Int) * 8 < (5 : Int) * 522775367743612720871 := by decide +kernel
  have hBridge37 : q11EdgeS005G019082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G019082E2AtanIndex]
theorem q11EdgeS005G019082E2AtanRatio_exact : (q11EdgeS005G019082E2AtanReduced - (q11EdgeS005G019082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G019082E2AtanReduced * ((q11EdgeS005G019082E2AtanIndex : Rat) / 4)) = q11EdgeS005G019082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G019082E2AtanReduced = N3.frac (325051203243750000000) (522775367743612720871) := by simp only [q11EdgeS005G019082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G019082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G019082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G019082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G019082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (522775367743612720871 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1045550735487225441742 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((325051203243750000000 : Int) * 2 - (1 : Int) * 522775367743612720871) * (1045550735487225441742 : Int) = (127327038743887279129 : Int) * 522775367743612720871 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G019082E2AtanReduced - ((q11EdgeS005G019082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (127327038743887279129) (1045550735487225441742) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (522775367743612720871 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (522775367743612720871 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (325051203243750000000 : Int) * (1 : Int) * (522775367743612720871 : Int) = (162525601621875000000 : Int) * 522775367743612720871 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082E2AtanReduced * ((q11EdgeS005G019082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (162525601621875000000) (522775367743612720871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (522775367743612720871 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (522775367743612720871 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 522775367743612720871 + (162525601621875000000 : Int) * 1) * (522775367743612720871 : Int) = (685300969365487720871 : Int) * 1 * 522775367743612720871 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G019082E2AtanReduced * ((q11EdgeS005G019082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (685300969365487720871) (522775367743612720871) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1045550735487225441742 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (522775367743612720871 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1370601938730975441742 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (685300969365487720871 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (127327038743887279129 : Int) * 522775367743612720871 * (1370601938730975441742 : Int) = (127327038743887279129 : Int) * 1045550735487225441742 * (685300969365487720871 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G019082E2AtanReduced - ((q11EdgeS005G019082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082E2AtanReduced * ((q11EdgeS005G019082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (127327038743887279129) (1370601938730975441742) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G019082E2AtanRatio = N3.frac (127327038743887279129) (1370601938730975441742) := by simp only [q11EdgeS005G019082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1370601938730975441742 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1370601938730975441742 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (127327038743887279129 : Int) * 1370601938730975441742 = (127327038743887279129 : Int) * 1370601938730975441742 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G019082E2AtanReduced - ((q11EdgeS005G019082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082E2AtanReduced * ((q11EdgeS005G019082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G019082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G019082E2AtanDown_exact : rdn q11EdgeS005G019082E2AtanRatio = q11EdgeS005G019082E2AtanDown := by
  have hBridge1 : q11EdgeS005G019082E2AtanRatio = N3.frac (127327038743887279129) (1370601938730975441742) := by simp only [q11EdgeS005G019082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1370601938730975441742 : Nat) := by decide +kernel
  have hInt3 : (102143120969 : Int) * 1370601938730975441742 ≤ (127327038743887279129 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (127327038743887279129 : Int) * 1099511627776 < ((102143120969 : Int)+1) * 1370601938730975441742 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G019082E2AtanRatio) = N3.frac (102143120969) 1099511627776 := root129_rdn_cert (102143120969 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082E2AtanDown = N3.frac (102143120969) (1099511627776) := by simp only [q11EdgeS005G019082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (102143120969 : Int) * 1099511627776 = (102143120969 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G019082E2AtanRatio) = q11EdgeS005G019082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G019082E2AtanUp_exact : rup q11EdgeS005G019082E2AtanRatio = q11EdgeS005G019082E2AtanUp := by
  have hBridge1 : q11EdgeS005G019082E2AtanRatio = N3.frac (127327038743887279129) (1370601938730975441742) := by simp only [q11EdgeS005G019082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1370601938730975441742 : Nat) := by decide +kernel
  have hInt3 : ((102143120970 : Int)-1) * 1370601938730975441742 < (127327038743887279129 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (127327038743887279129 : Int) * 1099511627776 ≤ (102143120970 : Int) * 1370601938730975441742 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G019082E2AtanRatio) = N3.frac (102143120970) 1099511627776 := root129_rup_cert (102143120970 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082E2AtanUp = N3.frac (51071560485) (549755813888) := by simp only [q11EdgeS005G019082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (102143120970 : Int) * 549755813888 = (51071560485 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G019082E2AtanRatio) = q11EdgeS005G019082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G019082E2AtanH0 : Rat := ((8921888867413637580987729185343713585997259111451417874918942961626322910259917218372482293858617197581049254787911056245013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G019082E2AtanH1 : Rat := ((2454368557813094164600639908340411543684169288778225829490243903557701754882589038375248665954874107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G019082E2AtanH2 : Rat := ((1216927480688024029146886362125869204556950313020955598503099825585865659893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G019082E2AtanH3 : Rat := ((143724319881230071407278059586587908987096752962975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G019082E2AtanH4 : Rat := ((13204285061309331014277287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G019082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082E2AtanP1 : Rat := ((10433217161287767498961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G019082E2AtanP2 : Rat := ((108852020334589581538158719872900269136079521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G019082E2AtanP3 : Rat := ((1135676766595685057644263090797378340994941421008533264926980877681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G019082E2AtanP4 : Rat := ((11848762330921903754716755551438837585166777868259740896151865264827259991099934035589441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G019082E2AtanP5 : Rat := ((123620710490994455906253893590421294487451792579047054422361312326367089736246929575413067728430653999990070801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G019082E2AtanP6 : Rat := ((1289761718185230115994761258720511032503500505916896235974409496649790922821882867368338093958550107049836691365700909154237083937761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G019082E2AtanH6_exact : hsum (-q11EdgeS005G019082E2AtanDown ^ 2) 6 0 = q11EdgeS005G019082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G019082E2AtanDown = N3.frac (102143120969) (1099511627776) := by simp only [q11EdgeS005G019082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102143120969 : Int) * (102143120969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10433217161287767498961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E2AtanDown ^ 2) = (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) := pow_two q11EdgeS005G019082E2AtanDown
  have hBridge8 : (q11EdgeS005G019082E2AtanDown ^ 2) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082E2AtanDown ^ 2)) = N3.frac (-10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G019082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G019082E2AtanH5_exact : hsum (-q11EdgeS005G019082E2AtanDown ^ 2) 5 1 = q11EdgeS005G019082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G019082E2AtanDown = N3.frac (102143120969) (1099511627776) := by simp only [q11EdgeS005G019082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102143120969 : Int) * (102143120969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10433217161287767498961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E2AtanDown ^ 2) = (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) := pow_two q11EdgeS005G019082E2AtanDown
  have hBridge8 : (q11EdgeS005G019082E2AtanDown ^ 2) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082E2AtanDown ^ 2)) = N3.frac (-10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10433217161287767498961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082E2AtanDown ^ 2)) * q11EdgeS005G019082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082E2AtanDown ^ 2)) * q11EdgeS005G019082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082E2AtanDown ^ 2)) * q11EdgeS005G019082E2AtanH6)) = q11EdgeS005G019082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082E2AtanDown ^ 2) 5 0 q11EdgeS005G019082E2AtanH6 q11EdgeS005G019082E2AtanH5 q11EdgeS005G019082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_03859f9c95c91656 : q11EdgeS005G019082E2AtanH4 = N3.frac (13204285061309331014277287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G019082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E2AtanH4_exact : hsum (-q11EdgeS005G019082E2AtanDown ^ 2) 4 2 = q11EdgeS005G019082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G019082E2AtanDown = N3.frac (102143120969) (1099511627776) := by simp only [q11EdgeS005G019082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102143120969 : Int) * (102143120969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10433217161287767498961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E2AtanDown ^ 2) = (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) := pow_two q11EdgeS005G019082E2AtanDown
  have hBridge8 : (q11EdgeS005G019082E2AtanDown ^ 2) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082E2AtanDown ^ 2)) = N3.frac (-10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082E2AtanH4 = N3.frac (13204285061309331014277287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_03859f9c95c91656
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10433217161287767498961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10433217161287767498961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082E2AtanDown ^ 2)) * q11EdgeS005G019082E2AtanH5) = N3.frac (-10433217161287767498961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10433217161287767498961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13204285061309331014277287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082E2AtanDown ^ 2)) * q11EdgeS005G019082E2AtanH5)) = N3.frac (13204285061309331014277287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13204285061309331014277287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13204285061309331014277287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082E2AtanDown ^ 2)) * q11EdgeS005G019082E2AtanH5)) = q11EdgeS005G019082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082E2AtanDown ^ 2) 4 1 q11EdgeS005G019082E2AtanH5 q11EdgeS005G019082E2AtanH4 q11EdgeS005G019082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_69a3c245068c2da8 : q11EdgeS005G019082E2AtanH3 = N3.frac (143724319881230071407278059586587908987096752962975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G019082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E2AtanH3_exact : hsum (-q11EdgeS005G019082E2AtanDown ^ 2) 3 3 = q11EdgeS005G019082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G019082E2AtanDown = N3.frac (102143120969) (1099511627776) := by simp only [q11EdgeS005G019082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102143120969 : Int) * (102143120969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10433217161287767498961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E2AtanDown ^ 2) = (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) := pow_two q11EdgeS005G019082E2AtanDown
  have hBridge8 : (q11EdgeS005G019082E2AtanDown ^ 2) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082E2AtanDown ^ 2)) = N3.frac (-10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082E2AtanH3 = N3.frac (143724319881230071407278059586587908987096752962975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_69a3c245068c2da8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082E2AtanH4 = N3.frac (13204285061309331014277287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_03859f9c95c91656
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10433217161287767498961 : Int) * (13204285061309331014277287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-137763173504188213555248407474872851262938398807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082E2AtanDown ^ 2)) * q11EdgeS005G019082E2AtanH4) = N3.frac (-137763173504188213555248407474872851262938398807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-137763173504188213555248407474872851262938398807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143724319881230071407278059586587908987096752962975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082E2AtanDown ^ 2)) * q11EdgeS005G019082E2AtanH4)) = N3.frac (143724319881230071407278059586587908987096752962975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143724319881230071407278059586587908987096752962975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143724319881230071407278059586587908987096752962975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082E2AtanDown ^ 2)) * q11EdgeS005G019082E2AtanH4)) = q11EdgeS005G019082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082E2AtanDown ^ 2) 3 2 q11EdgeS005G019082E2AtanH4 q11EdgeS005G019082E2AtanH3 q11EdgeS005G019082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_be6de3e3635cc4ca : q11EdgeS005G019082E2AtanH2 = N3.frac (1216927480688024029146886362125869204556950313020955598503099825585865659893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G019082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E2AtanH2_exact : hsum (-q11EdgeS005G019082E2AtanDown ^ 2) 2 4 = q11EdgeS005G019082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G019082E2AtanDown = N3.frac (102143120969) (1099511627776) := by simp only [q11EdgeS005G019082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102143120969 : Int) * (102143120969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10433217161287767498961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E2AtanDown ^ 2) = (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) := pow_two q11EdgeS005G019082E2AtanDown
  have hBridge8 : (q11EdgeS005G019082E2AtanDown ^ 2) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082E2AtanDown ^ 2)) = N3.frac (-10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082E2AtanH2 = N3.frac (1216927480688024029146886362125869204556950313020955598503099825585865659893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_be6de3e3635cc4ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082E2AtanH3 = N3.frac (143724319881230071407278059586587908987096752962975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_69a3c245068c2da8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10433217161287767498961 : Int) * (143724319881230071407278059586587908987096752962975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1499507040679262250867761177794665382299205502769667895034654381983968975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082E2AtanDown ^ 2)) * q11EdgeS005G019082E2AtanH3) = N3.frac (-1499507040679262250867761177794665382299205502769667895034654381983968975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1499507040679262250867761177794665382299205502769667895034654381983968975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216927480688024029146886362125869204556950313020955598503099825585865659893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082E2AtanDown ^ 2)) * q11EdgeS005G019082E2AtanH3)) = N3.frac (1216927480688024029146886362125869204556950313020955598503099825585865659893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216927480688024029146886362125869204556950313020955598503099825585865659893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216927480688024029146886362125869204556950313020955598503099825585865659893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082E2AtanDown ^ 2)) * q11EdgeS005G019082E2AtanH3)) = q11EdgeS005G019082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082E2AtanDown ^ 2) 2 3 q11EdgeS005G019082E2AtanH3 q11EdgeS005G019082E2AtanH2 q11EdgeS005G019082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ac2f6b323169e4cb : q11EdgeS005G019082E2AtanH1 = N3.frac (2454368557813094164600639908340411543684169288778225829490243903557701754882589038375248665954874107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G019082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E2AtanH1_exact : hsum (-q11EdgeS005G019082E2AtanDown ^ 2) 1 5 = q11EdgeS005G019082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G019082E2AtanDown = N3.frac (102143120969) (1099511627776) := by simp only [q11EdgeS005G019082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102143120969 : Int) * (102143120969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10433217161287767498961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E2AtanDown ^ 2) = (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) := pow_two q11EdgeS005G019082E2AtanDown
  have hBridge8 : (q11EdgeS005G019082E2AtanDown ^ 2) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082E2AtanDown ^ 2)) = N3.frac (-10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082E2AtanH1 = N3.frac (2454368557813094164600639908340411543684169288778225829490243903557701754882589038375248665954874107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ac2f6b323169e4cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082E2AtanH2 = N3.frac (1216927480688024029146886362125869204556950313020955598503099825585865659893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_be6de3e3635cc4ca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10433217161287767498961 : Int) * (1216927480688024029146886362125869204556950313020955598503099825585865659893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12696468675556980565610162285421148681954434543708119798589153476962028394050796901272544456871173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082E2AtanDown ^ 2)) * q11EdgeS005G019082E2AtanH2) = N3.frac (-12696468675556980565610162285421148681954434543708119798589153476962028394050796901272544456871173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12696468675556980565610162285421148681954434543708119798589153476962028394050796901272544456871173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454368557813094164600639908340411543684169288778225829490243903557701754882589038375248665954874107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082E2AtanDown ^ 2)) * q11EdgeS005G019082E2AtanH2)) = N3.frac (2454368557813094164600639908340411543684169288778225829490243903557701754882589038375248665954874107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454368557813094164600639908340411543684169288778225829490243903557701754882589038375248665954874107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454368557813094164600639908340411543684169288778225829490243903557701754882589038375248665954874107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082E2AtanDown ^ 2)) * q11EdgeS005G019082E2AtanH2)) = q11EdgeS005G019082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082E2AtanDown ^ 2) 1 4 q11EdgeS005G019082E2AtanH2 q11EdgeS005G019082E2AtanH1 q11EdgeS005G019082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6ea9e2be9790bbda : q11EdgeS005G019082E2AtanH0 = N3.frac (8921888867413637580987729185343713585997259111451417874918942961626322910259917218372482293858617197581049254787911056245013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G019082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E2AtanH0_exact : hsum (-q11EdgeS005G019082E2AtanDown ^ 2) 0 6 = q11EdgeS005G019082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G019082E2AtanDown = N3.frac (102143120969) (1099511627776) := by simp only [q11EdgeS005G019082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102143120969 : Int) * (102143120969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10433217161287767498961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E2AtanDown ^ 2) = (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) := pow_two q11EdgeS005G019082E2AtanDown
  have hBridge8 : (q11EdgeS005G019082E2AtanDown ^ 2) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082E2AtanDown ^ 2)) = N3.frac (-10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082E2AtanH0 = N3.frac (8921888867413637580987729185343713585997259111451417874918942961626322910259917218372482293858617197581049254787911056245013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6ea9e2be9790bbda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082E2AtanH1 = N3.frac (2454368557813094164600639908340411543684169288778225829490243903557701754882589038375248665954874107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ac2f6b323169e4cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10433217161287767498961 : Int) * (2454368557813094164600639908340411543684169288778225829490243903557701754882589038375248665954874107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-25606960157500682170030745646722558555171460701841597039291708787021100028437521019238855257060388344355236097659008302827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082E2AtanDown ^ 2)) * q11EdgeS005G019082E2AtanH1) = N3.frac (-25606960157500682170030745646722558555171460701841597039291708787021100028437521019238855257060388344355236097659008302827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-25606960157500682170030745646722558555171460701841597039291708787021100028437521019238855257060388344355236097659008302827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8921888867413637580987729185343713585997259111451417874918942961626322910259917218372482293858617197581049254787911056245013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082E2AtanDown ^ 2)) * q11EdgeS005G019082E2AtanH1)) = N3.frac (8921888867413637580987729185343713585997259111451417874918942961626322910259917218372482293858617197581049254787911056245013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8921888867413637580987729185343713585997259111451417874918942961626322910259917218372482293858617197581049254787911056245013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8921888867413637580987729185343713585997259111451417874918942961626322910259917218372482293858617197581049254787911056245013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082E2AtanDown ^ 2)) * q11EdgeS005G019082E2AtanH1)) = q11EdgeS005G019082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082E2AtanDown ^ 2) 0 5 q11EdgeS005G019082E2AtanH1 q11EdgeS005G019082E2AtanH0 q11EdgeS005G019082E2AtanH1_exact hBridge33
theorem q11EdgeS005G019082E2AtanP0_exact : (q11EdgeS005G019082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G019082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G019082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7621b9fd661e962c : q11EdgeS005G019082E2AtanP1 = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G019082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E2AtanP1_exact : (q11EdgeS005G019082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G019082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G019082E2AtanP1 = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7621b9fd661e962c
  have hBridge2 : q11EdgeS005G019082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082E2AtanDown = N3.frac (102143120969) (1099511627776) := by simp only [q11EdgeS005G019082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102143120969 : Int) * (102143120969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10433217161287767498961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E2AtanDown ^ 2) = (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) := pow_two q11EdgeS005G019082E2AtanDown
  have hBridge10 : (q11EdgeS005G019082E2AtanDown ^ 2) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10433217161287767498961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10433217161287767498961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082E2AtanP0 * (q11EdgeS005G019082E2AtanDown ^ 2)) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10433217161287767498961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10433217161287767498961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082E2AtanP0 * (q11EdgeS005G019082E2AtanDown ^ 2)) = q11EdgeS005G019082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E2AtanDown ^ 2) 0 q11EdgeS005G019082E2AtanP0 q11EdgeS005G019082E2AtanP1 q11EdgeS005G019082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e44a906761ba000f : q11EdgeS005G019082E2AtanP2 = N3.frac (108852020334589581538158719872900269136079521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G019082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E2AtanP2_exact : (q11EdgeS005G019082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G019082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G019082E2AtanP2 = N3.frac (108852020334589581538158719872900269136079521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e44a906761ba000f
  have hBridge2 : q11EdgeS005G019082E2AtanP1 = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7621b9fd661e962c
  have hBridge3 : q11EdgeS005G019082E2AtanDown = N3.frac (102143120969) (1099511627776) := by simp only [q11EdgeS005G019082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102143120969 : Int) * (102143120969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10433217161287767498961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E2AtanDown ^ 2) = (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) := pow_two q11EdgeS005G019082E2AtanDown
  have hBridge10 : (q11EdgeS005G019082E2AtanDown ^ 2) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10433217161287767498961 : Int) * (10433217161287767498961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (108852020334589581538158719872900269136079521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082E2AtanP1 * (q11EdgeS005G019082E2AtanDown ^ 2)) = N3.frac (108852020334589581538158719872900269136079521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108852020334589581538158719872900269136079521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (108852020334589581538158719872900269136079521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082E2AtanP1 * (q11EdgeS005G019082E2AtanDown ^ 2)) = q11EdgeS005G019082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E2AtanDown ^ 2) 1 q11EdgeS005G019082E2AtanP1 q11EdgeS005G019082E2AtanP2 q11EdgeS005G019082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d5314af06111d369 : q11EdgeS005G019082E2AtanP3 = N3.frac (1135676766595685057644263090797378340994941421008533264926980877681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G019082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E2AtanP3_exact : (q11EdgeS005G019082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G019082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G019082E2AtanP3 = N3.frac (1135676766595685057644263090797378340994941421008533264926980877681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5314af06111d369
  have hBridge2 : q11EdgeS005G019082E2AtanP2 = N3.frac (108852020334589581538158719872900269136079521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e44a906761ba000f
  have hBridge3 : q11EdgeS005G019082E2AtanDown = N3.frac (102143120969) (1099511627776) := by simp only [q11EdgeS005G019082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102143120969 : Int) * (102143120969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10433217161287767498961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E2AtanDown ^ 2) = (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) := pow_two q11EdgeS005G019082E2AtanDown
  have hBridge10 : (q11EdgeS005G019082E2AtanDown ^ 2) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108852020334589581538158719872900269136079521 : Int) * (10433217161287767498961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1135676766595685057644263090797378340994941421008533264926980877681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082E2AtanP2 * (q11EdgeS005G019082E2AtanDown ^ 2)) = N3.frac (1135676766595685057644263090797378340994941421008533264926980877681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1135676766595685057644263090797378340994941421008533264926980877681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1135676766595685057644263090797378340994941421008533264926980877681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082E2AtanP2 * (q11EdgeS005G019082E2AtanDown ^ 2)) = q11EdgeS005G019082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E2AtanDown ^ 2) 2 q11EdgeS005G019082E2AtanP2 q11EdgeS005G019082E2AtanP3 q11EdgeS005G019082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_00e78acce867212d : q11EdgeS005G019082E2AtanP4 = N3.frac (11848762330921903754716755551438837585166777868259740896151865264827259991099934035589441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G019082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E2AtanP4_exact : (q11EdgeS005G019082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G019082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G019082E2AtanP4 = N3.frac (11848762330921903754716755551438837585166777868259740896151865264827259991099934035589441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_00e78acce867212d
  have hBridge2 : q11EdgeS005G019082E2AtanP3 = N3.frac (1135676766595685057644263090797378340994941421008533264926980877681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5314af06111d369
  have hBridge3 : q11EdgeS005G019082E2AtanDown = N3.frac (102143120969) (1099511627776) := by simp only [q11EdgeS005G019082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102143120969 : Int) * (102143120969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10433217161287767498961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E2AtanDown ^ 2) = (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) := pow_two q11EdgeS005G019082E2AtanDown
  have hBridge10 : (q11EdgeS005G019082E2AtanDown ^ 2) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1135676766595685057644263090797378340994941421008533264926980877681 : Int) * (10433217161287767498961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11848762330921903754716755551438837585166777868259740896151865264827259991099934035589441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082E2AtanP3 * (q11EdgeS005G019082E2AtanDown ^ 2)) = N3.frac (11848762330921903754716755551438837585166777868259740896151865264827259991099934035589441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11848762330921903754716755551438837585166777868259740896151865264827259991099934035589441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11848762330921903754716755551438837585166777868259740896151865264827259991099934035589441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082E2AtanP3 * (q11EdgeS005G019082E2AtanDown ^ 2)) = q11EdgeS005G019082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E2AtanDown ^ 2) 3 q11EdgeS005G019082E2AtanP3 q11EdgeS005G019082E2AtanP4 q11EdgeS005G019082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4d5d04ed1bdd0060 : q11EdgeS005G019082E2AtanP5 = N3.frac (123620710490994455906253893590421294487451792579047054422361312326367089736246929575413067728430653999990070801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G019082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E2AtanP5_exact : (q11EdgeS005G019082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G019082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G019082E2AtanP5 = N3.frac (123620710490994455906253893590421294487451792579047054422361312326367089736246929575413067728430653999990070801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4d5d04ed1bdd0060
  have hBridge2 : q11EdgeS005G019082E2AtanP4 = N3.frac (11848762330921903754716755551438837585166777868259740896151865264827259991099934035589441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_00e78acce867212d
  have hBridge3 : q11EdgeS005G019082E2AtanDown = N3.frac (102143120969) (1099511627776) := by simp only [q11EdgeS005G019082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102143120969 : Int) * (102143120969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10433217161287767498961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E2AtanDown ^ 2) = (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) := pow_two q11EdgeS005G019082E2AtanDown
  have hBridge10 : (q11EdgeS005G019082E2AtanDown ^ 2) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11848762330921903754716755551438837585166777868259740896151865264827259991099934035589441 : Int) * (10433217161287767498961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (123620710490994455906253893590421294487451792579047054422361312326367089736246929575413067728430653999990070801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082E2AtanP4 * (q11EdgeS005G019082E2AtanDown ^ 2)) = N3.frac (123620710490994455906253893590421294487451792579047054422361312326367089736246929575413067728430653999990070801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123620710490994455906253893590421294487451792579047054422361312326367089736246929575413067728430653999990070801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (123620710490994455906253893590421294487451792579047054422361312326367089736246929575413067728430653999990070801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082E2AtanP4 * (q11EdgeS005G019082E2AtanDown ^ 2)) = q11EdgeS005G019082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E2AtanDown ^ 2) 4 q11EdgeS005G019082E2AtanP4 q11EdgeS005G019082E2AtanP5 q11EdgeS005G019082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1199362a507f133d : q11EdgeS005G019082E2AtanP6 = N3.frac (1289761718185230115994761258720511032503500505916896235974409496649790922821882867368338093958550107049836691365700909154237083937761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G019082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E2AtanP6_exact : (q11EdgeS005G019082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G019082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G019082E2AtanP6 = N3.frac (1289761718185230115994761258720511032503500505916896235974409496649790922821882867368338093958550107049836691365700909154237083937761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1199362a507f133d
  have hBridge2 : q11EdgeS005G019082E2AtanP5 = N3.frac (123620710490994455906253893590421294487451792579047054422361312326367089736246929575413067728430653999990070801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4d5d04ed1bdd0060
  have hBridge3 : q11EdgeS005G019082E2AtanDown = N3.frac (102143120969) (1099511627776) := by simp only [q11EdgeS005G019082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102143120969 : Int) * (102143120969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10433217161287767498961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E2AtanDown ^ 2) = (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanDown) := pow_two q11EdgeS005G019082E2AtanDown
  have hBridge10 : (q11EdgeS005G019082E2AtanDown ^ 2) = N3.frac (10433217161287767498961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123620710490994455906253893590421294487451792579047054422361312326367089736246929575413067728430653999990070801 : Int) * (10433217161287767498961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1289761718185230115994761258720511032503500505916896235974409496649790922821882867368338093958550107049836691365700909154237083937761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082E2AtanP5 * (q11EdgeS005G019082E2AtanDown ^ 2)) = N3.frac (1289761718185230115994761258720511032503500505916896235974409496649790922821882867368338093958550107049836691365700909154237083937761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1289761718185230115994761258720511032503500505916896235974409496649790922821882867368338093958550107049836691365700909154237083937761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1289761718185230115994761258720511032503500505916896235974409496649790922821882867368338093958550107049836691365700909154237083937761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082E2AtanP5 * (q11EdgeS005G019082E2AtanDown ^ 2)) = q11EdgeS005G019082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E2AtanDown ^ 2) 5 q11EdgeS005G019082E2AtanP5 q11EdgeS005G019082E2AtanP6 q11EdgeS005G019082E2AtanP5_exact hBridge19
def q11EdgeS005G019082E2AtanSeries : QI := ⟨((14322173755457576621932793856990738334212635044357690772683912635159528291006608181895885319507778097134196088225676878977841025325871012552007115835656317940751 : Rat) / (45045 * 2 ^ 520)), ((14322173755599108745572086057234250364199735184181499089731882588721149649563049220892618053177311618039130158633149021916528366889260283225829531111099931053041 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G019082E2AtanShifted : QI := ⟨((8202347354393135652652430348951084880861765033638197726044176488579501594664977169874545950403644478080192522268670542631869903443933060055950447638147811102313743676790538463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1640469470881326641558659604289267186882740808862556213066652390804223892133975197811888848780100371395359496349681941647734063271960438196396760198142090281806107701273532781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G019082E2AtanPositive : QI := ⟨((2991805124810772744435934121283812504503145753923829098510904074530299538702965132709832340759877098901975868849888677234311779819985980885023994197580898546890876245155669651 : Rat) / (859165191650390625 * 2 ^ 520)), ((14959025624067361277394263218880654431335039845240528433749405158575120486240861912572005170725767156068842754383592728157790157359062007050458420001021836806214767817987194657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G019082E2AtanValue : QI := ⟨((-139434011589 : Rat) / 137438953472), ((-557736046355 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a9c1070bbd3f4e71 : q11EdgeS005G019082E2AtanSeries.lo = N3.frac (14322173755457576621932793856990738334212635044357690772683912635159528291006608181895885319507778097134196088225676878977841025325871012552007115835656317940751) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_101df375f590ec7f : q11EdgeS005G019082E2AtanSeries.hi = N3.frac (14322173755599108745572086057234250364199735184181499089731882588721149649563049220892618053177311618039130158633149021916528366889260283225829531111099931053041) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E2AtanSeries_exact : atser q11EdgeS005G019082E2AtanRatio = q11EdgeS005G019082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G019082E2AtanRatio q11EdgeS005G019082E2AtanDown q11EdgeS005G019082E2AtanUp q11EdgeS005G019082E2AtanH0 q11EdgeS005G019082E2AtanP6 q11EdgeS005G019082E2AtanSeries
    q11EdgeS005G019082E2AtanDown_exact q11EdgeS005G019082E2AtanUp_exact q11EdgeS005G019082E2AtanH0_exact q11EdgeS005G019082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082E2AtanDown = N3.frac (102143120969) (1099511627776) := by simp only [q11EdgeS005G019082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082E2AtanUp = N3.frac (51071560485) (549755813888) := by simp only [q11EdgeS005G019082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082E2AtanH0 = N3.frac (8921888867413637580987729185343713585997259111451417874918942961626322910259917218372482293858617197581049254787911056245013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6ea9e2be9790bbda
  have hBridge7 : q11EdgeS005G019082E2AtanP6 = N3.frac (1289761718185230115994761258720511032503500505916896235974409496649790922821882867368338093958550107049836691365700909154237083937761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1199362a507f133d
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (102143120969 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G019082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (102143120969 : Int) * (8921888867413637580987729185343713585997259111451417874918942961626322910259917218372482293858617197581049254787911056245013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (911309573856205585595154156683174758658206821923419629164414501999008625997334855668146448242411342195584888213748901456846925761977597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanH0) = N3.frac (911309573856205585595154156683174758658206821923419629164414501999008625997334855668146448242411342195584888213748901456846925761977597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (102143120969 : Int) * (1289761718185230115994761258720511032503500505916896235974409496649790922821882867368338093958550107049836691365700909154237083937761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (131740287201779246887154801019763864554504143091822232492154878804641994458353724561952740611699071656239368877861505781214517943560528690010409 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanP6) = N3.frac (131740287201779246887154801019763864554504143091822232492154878804641994458353724561952740611699071656239368877861505781214517943560528690010409) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (131740287201779246887154801019763864554504143091822232492154878804641994458353724561952740611699071656239368877861505781214517943560528690010409 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (131740287201779246887154801019763864554504143091822232492154878804641994458353724561952740611699071656239368877861505781214517943560528690010409 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanP6) / (13 : Rat)) = N3.frac (131740287201779246887154801019763864554504143091822232492154878804641994458353724561952740611699071656239368877861505781214517943560528690010409) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((911309573856205585595154156683174758658206821923419629164414501999008625997334855668146448242411342195584888213748901456846925761977597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (131740287201779246887154801019763864554504143091822232492154878804641994458353724561952740611699071656239368877861505781214517943560528690010409 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14322173755457576621932793856990738334212635044357690772683912635159528291006608181895885319507778097134196088225676878977841025325871012552007115835656317940751 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanH0) - ((q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanP6) / (13 : Rat))) = N3.frac (14322173755457576621932793856990738334212635044357690772683912635159528291006608181895885319507778097134196088225676878977841025325871012552007115835656317940751) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((911309573856205585595154156683174758658206821923419629164414501999008625997334855668146448242411342195584888213748901456846925761977597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (131740287201779246887154801019763864554504143091822232492154878804641994458353724561952740611699071656239368877861505781214517943560528690010409 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14322173755458489582123102187171666316983702007939053486395538963230698924316724350917481710818992429626635162792254617804164605560934829161355990299478090075121 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanH0) + ((q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanP6) / (13 : Rat))) = N3.frac (14322173755458489582123102187171666316983702007939053486395538963230698924316724350917481710818992429626635162792254617804164605560934829161355990299478090075121) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((51071560485 : Int) * 1099511627776 - (102143120969 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G019082E2AtanUp - q11EdgeS005G019082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14322173755458489582123102187171666316983702007939053486395538963230698924316724350917481710818992429626635162792254617804164605560934829161355990299478090075121 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14322173755599108745572086057234250364199735184181499089731882588721149649563049220892618053177311618039130158633149021916528366889260283225829531111099931053041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanH0) + ((q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G019082E2AtanUp - q11EdgeS005G019082E2AtanDown)) = N3.frac (14322173755599108745572086057234250364199735184181499089731882588721149649563049220892618053177311618039130158633149021916528366889260283225829531111099931053041) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G019082E2AtanSeries.lo = N3.frac (14322173755457576621932793856990738334212635044357690772683912635159528291006608181895885319507778097134196088225676878977841025325871012552007115835656317940751) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9c1070bbd3f4e71
  have hBridge52 : q11EdgeS005G019082E2AtanSeries.hi = N3.frac (14322173755599108745572086057234250364199735184181499089731882588721149649563049220892618053177311618039130158633149021916528366889260283225829531111099931053041) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_101df375f590ec7f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14322173755457576621932793856990738334212635044357690772683912635159528291006608181895885319507778097134196088225676878977841025325871012552007115835656317940751 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14322173755457576621932793856990738334212635044357690772683912635159528291006608181895885319507778097134196088225676878977841025325871012552007115835656317940751 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanH0) - ((q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanP6) / (13 : Rat))) = q11EdgeS005G019082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14322173755599108745572086057234250364199735184181499089731882588721149649563049220892618053177311618039130158633149021916528366889260283225829531111099931053041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14322173755599108745572086057234250364199735184181499089731882588721149649563049220892618053177311618039130158633149021916528366889260283225829531111099931053041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanH0) + ((q11EdgeS005G019082E2AtanDown * q11EdgeS005G019082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G019082E2AtanUp - q11EdgeS005G019082E2AtanDown)) = q11EdgeS005G019082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_23b40a200fb1f559 : q11EdgeS005G019082E2AtanShifted.lo = N3.frac (8202347354393135652652430348951084880861765033638197726044176488579501594664977169874545950403644478080192522268670542631869903443933060055950447638147811102313743676790538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6836ad42f46ea160 : q11EdgeS005G019082E2AtanShifted.hi = N3.frac (1640469470881326641558659604289267186882740808862556213066652390804223892133975197811888848780100371395359496349681941647734063271960438196396760198142090281806107701273532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E2AtanShifted_exact : atanS q11EdgeS005G019082E2AtanReduced = q11EdgeS005G019082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G019082E2AtanReduced q11EdgeS005G019082E2AtanRatio q11EdgeS005G019082E2AtanIndex q11EdgeS005G019082E2AtanSeries q11EdgeS005G019082E2AtanShifted
    q11EdgeS005G019082E2AtanIndex_exact q11EdgeS005G019082E2AtanRatio_exact q11EdgeS005G019082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082E2AtanSeries.lo = N3.frac (14322173755457576621932793856990738334212635044357690772683912635159528291006608181895885319507778097134196088225676878977841025325871012552007115835656317940751) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9c1070bbd3f4e71
  have hBridge9 : q11EdgeS005G019082E2AtanSeries.hi = N3.frac (14322173755599108745572086057234250364199735184181499089731882588721149649563049220892618053177311618039130158633149021916528366889260283225829531111099931053041) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_101df375f590ec7f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14322173755457576621932793856990738334212635044357690772683912635159528291006608181895885319507778097134196088225676878977841025325871012552007115835656317940751 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8202347354393135652652430348951084880861765033638197726044176488579501594664977169874545950403644478080192522268670542631869903443933060055950447638147811102313743676790538463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G019082E2AtanSeries.lo) = N3.frac (8202347354393135652652430348951084880861765033638197726044176488579501594664977169874545950403644478080192522268670542631869903443933060055950447638147811102313743676790538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14322173755599108745572086057234250364199735184181499089731882588721149649563049220892618053177311618039130158633149021916528366889260283225829531111099931053041 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1640469470881326641558659604289267186882740808862556213066652390804223892133975197811888848780100371395359496349681941647734063271960438196396760198142090281806107701273532781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G019082E2AtanSeries.hi) = N3.frac (1640469470881326641558659604289267186882740808862556213066652390804223892133975197811888848780100371395359496349681941647734063271960438196396760198142090281806107701273532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G019082E2AtanShifted.lo = N3.frac (8202347354393135652652430348951084880861765033638197726044176488579501594664977169874545950403644478080192522268670542631869903443933060055950447638147811102313743676790538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23b40a200fb1f559
  have hBridge21 : q11EdgeS005G019082E2AtanShifted.hi = N3.frac (1640469470881326641558659604289267186882740808862556213066652390804223892133975197811888848780100371395359496349681941647734063271960438196396760198142090281806107701273532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6836ad42f46ea160
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8202347354393135652652430348951084880861765033638197726044176488579501594664977169874545950403644478080192522268670542631869903443933060055950447638147811102313743676790538463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8202347354393135652652430348951084880861765033638197726044176488579501594664977169874545950403644478080192522268670542631869903443933060055950447638147811102313743676790538463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G019082E2AtanSeries.lo) = q11EdgeS005G019082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1640469470881326641558659604289267186882740808862556213066652390804223892133975197811888848780100371395359496349681941647734063271960438196396760198142090281806107701273532781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1640469470881326641558659604289267186882740808862556213066652390804223892133975197811888848780100371395359496349681941647734063271960438196396760198142090281806107701273532781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G019082E2AtanSeries.hi) = q11EdgeS005G019082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G019082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c12837692eec1976 : q11EdgeS005G019082E2AtanPositive.lo = N3.frac (2991805124810772744435934121283812504503145753923829098510904074530299538702965132709832340759877098901975868849888677234311779819985980885023994197580898546890876245155669651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34d82f5c0230fba2 : q11EdgeS005G019082E2AtanPositive.hi = N3.frac (14959025624067361277394263218880654431335039845240528433749405158575120486240861912572005170725767156068842754383592728157790157359062007050458420001021836806214767817987194657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E2AtanPositive_exact : atanP q11EdgeS005G019082E2AtanMagnitude = q11EdgeS005G019082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G019082E2AtanMagnitude q11EdgeS005G019082E2AtanReduced q11EdgeS005G019082E2AtanShifted q11EdgeS005G019082E2AtanPositive
    q11EdgeS005G019082E2AtanReduced_exact q11EdgeS005G019082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082E2AtanMagnitude = N3.frac (522775367743612720871) (325051203243750000000) := by simp only [q11EdgeS005G019082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 325051203243750000000 < (522775367743612720871 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G019082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G019082E2AtanShifted.lo = N3.frac (8202347354393135652652430348951084880861765033638197726044176488579501594664977169874545950403644478080192522268670542631869903443933060055950447638147811102313743676790538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23b40a200fb1f559
  have hBridge24 : q11EdgeS005G019082E2AtanShifted.hi = N3.frac (1640469470881326641558659604289267186882740808862556213066652390804223892133975197811888848780100371395359496349681941647734063271960438196396760198142090281806107701273532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6836ad42f46ea160
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1640469470881326641558659604289267186882740808862556213066652390804223892133975197811888848780100371395359496349681941647734063271960438196396760198142090281806107701273532781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (2991805124810772744435934121283812504503145753923829098510904074530299538702965132709832340759877098901975868849888677234311779819985980885023994197580898546890876245155669651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G019082E2AtanShifted.hi) = N3.frac (2991805124810772744435934121283812504503145753923829098510904074530299538702965132709832340759877098901975868849888677234311779819985980885023994197580898546890876245155669651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8202347354393135652652430348951084880861765033638197726044176488579501594664977169874545950403644478080192522268670542631869903443933060055950447638147811102313743676790538463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14959025624067361277394263218880654431335039845240528433749405158575120486240861912572005170725767156068842754383592728157790157359062007050458420001021836806214767817987194657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G019082E2AtanShifted.lo) = N3.frac (14959025624067361277394263218880654431335039845240528433749405158575120486240861912572005170725767156068842754383592728157790157359062007050458420001021836806214767817987194657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G019082E2AtanPositive.lo = N3.frac (2991805124810772744435934121283812504503145753923829098510904074530299538702965132709832340759877098901975868849888677234311779819985980885023994197580898546890876245155669651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c12837692eec1976
  have hBridge46 : q11EdgeS005G019082E2AtanPositive.hi = N3.frac (14959025624067361277394263218880654431335039845240528433749405158575120486240861912572005170725767156068842754383592728157790157359062007050458420001021836806214767817987194657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34d82f5c0230fba2
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (2991805124810772744435934121283812504503145753923829098510904074530299538702965132709832340759877098901975868849888677234311779819985980885023994197580898546890876245155669651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (2991805124810772744435934121283812504503145753923829098510904074530299538702965132709832340759877098901975868849888677234311779819985980885023994197580898546890876245155669651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G019082E2AtanShifted.hi) = q11EdgeS005G019082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (14959025624067361277394263218880654431335039845240528433749405158575120486240861912572005170725767156068842754383592728157790157359062007050458420001021836806214767817987194657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14959025624067361277394263218880654431335039845240528433749405158575120486240861912572005170725767156068842754383592728157790157359062007050458420001021836806214767817987194657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G019082E2AtanShifted.lo) = q11EdgeS005G019082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G019082E2AtanValue_exact : atanI q11EdgeS005G019082E2AtanArgument = q11EdgeS005G019082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G019082E2AtanArgument q11EdgeS005G019082E2AtanMagnitude q11EdgeS005G019082E2AtanPositive q11EdgeS005G019082E2AtanValue
    q11EdgeS005G019082E2AtanMagnitude_exact q11EdgeS005G019082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082E2AtanArgument = N3.frac (-522775367743612720871) (325051203243750000000) := by simp only [q11EdgeS005G019082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-522775367743612720871 : Int) * 1 < (0 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082E2AtanPositive.lo = N3.frac (2991805124810772744435934121283812504503145753923829098510904074530299538702965132709832340759877098901975868849888677234311779819985980885023994197580898546890876245155669651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c12837692eec1976
  have hBridge10 : q11EdgeS005G019082E2AtanPositive.hi = N3.frac (14959025624067361277394263218880654431335039845240528433749405158575120486240861912572005170725767156068842754383592728157790157359062007050458420001021836806214767817987194657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34d82f5c0230fba2
  have hBridge11 : (-q11EdgeS005G019082E2AtanPositive.hi) = N3.frac (-14959025624067361277394263218880654431335039845240528433749405158575120486240861912572005170725767156068842754383592728157790157359062007050458420001021836806214767817987194657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (14959025624067361277394263218880654431335039845240528433749405158575120486240861912572005170725767156068842754383592728157790157359062007050458420001021836806214767817987194657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1115472092712 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-14959025624067361277394263218880654431335039845240528433749405158575120486240861912572005170725767156068842754383592728157790157359062007050458420001021836806214767817987194657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2961493259048092271392446476757020367687484986055220480492595668231232903033968117604038522939747317666006348968644835967627233113045131233512590924100267394999910758160007168 rfl
  have hInt14 : (-14959025624067361277394263218880654431335039845240528433749405158575120486240861912572005170725767156068842754383592728157790157359062007050458420001021836806214767817987194657 : Int) * 1099511627776 < ((-1115472092712 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11783494734220078782081966512602900013472379110345764863734890299357801782870888414867651607942287958220162719683949503893391898997895621775205761602243924605000089241839992831 rfl
  have hBridge15 : (rdn (-q11EdgeS005G019082E2AtanPositive.hi)) = N3.frac (-1115472092712) 1099511627776 := root129_rdn_cert (-1115472092712 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G019082E2AtanPositive.lo) = N3.frac (-2991805124810772744435934121283812504503145753923829098510904074530299538702965132709832340759877098901975868849888677234311779819985980885023994197580898546890876245155669651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (2991805124810772744435934121283812504503145753923829098510904074530299538702965132709832340759877098901975868849888677234311779819985980885023994197580898546890876245155669651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1115472092710 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (-2991805124810772744435934121283812504503145753923829098510904074530299538702965132709832340759877098901975868849888677234311779819985980885023994197580898546890876245155669651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 611444834154616306853459086709758201179961847016098510384979628372273359323404262681093730117819384320454962535296448835518055121093103111325198967376498245918827513668173823 rfl
  have hInt19 : (-2991805124810772744435934121283812504503145753923829098510904074530299538702965132709832340759877098901975868849888677234311779819985980885023994197580898546890876245155669651 : Int) * 1099511627776 ≤ (-1115472092710 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2337552764499017903841423511162225875052010972264098558460517565145533577857567043813244296058587670856778851195222419136685771301095047490418471537892340154081172486331826176 rfl
  have hBridge20 : (rup (-q11EdgeS005G019082E2AtanPositive.lo)) = N3.frac (-1115472092710) 1099511627776 := root129_rup_cert (-1115472092710 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G019082E2AtanValue.lo = N3.frac (-139434011589) (137438953472) := by simp only [q11EdgeS005G019082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G019082E2AtanValue.hi = N3.frac (-557736046355) (549755813888) := by simp only [q11EdgeS005G019082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1115472092712 : Int) * 137438953472 = (-139434011589 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G019082E2AtanPositive.hi)) = q11EdgeS005G019082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1115472092710 : Int) * 549755813888 = (-557736046355 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G019082E2AtanPositive.lo)) = q11EdgeS005G019082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G019082E2 : EV := ⟨⟨((-404076817089 : Rat) / 1099511627776), ((-404076817085 : Rat) / 1099511627776)⟩, ⟨((1331316953689 : Rat) / 2199023255552), ((1331316953691 : Rat) / 2199023255552)⟩, ⟨((-139434011589 : Rat) / 137438953472), ((-557736046355 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G019082E2AtU_exact : edge q11EdgeS005G019082E2U q11EdgeS005G019082Y = q11EdgeS005G019082E2 := by
  refine q11Edge082_exact q11EdgeS005G019082E2U q11EdgeS005G019082Y q11EdgeS005G019082E2LogArgument q11EdgeS005G019082E2AtanArgument q11EdgeS005G019082E2LogValue q11EdgeS005G019082E2AtanValue q11EdgeS005G019082E2
    q11EdgeS005G019082E2LogArgument_exact q11EdgeS005G019082E2AtanArgument_exact q11EdgeS005G019082E2LogValue_exact q11EdgeS005G019082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082E2U = N3.frac (-522775367743612720871) (336019785482100605000) := by simp only [q11EdgeS005G019082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-522775367743612720871 : Int) * 1 < (0 : Int) * 336019785482100605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G019082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (67203957096420121 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 67203957096420121 ≤ (65010240648750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G019082E2LogValue.lo = N3.frac (1331316953689) (1099511627776) := by simp only [q11EdgeS005G019082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G019082E2LogValue.hi = N3.frac (1331316953691) (1099511627776) := by simp only [q11EdgeS005G019082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1331316953689 : Int) * (2199023255552 : Int) = (1331316953689 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E2LogValue.lo) = N3.frac (1331316953689) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1331316953691 : Int) * (2199023255552 : Int) = (1331316953691 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E2LogValue.hi) = N3.frac (1331316953691) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G019082E2AtanValue.lo = N3.frac (-139434011589) (137438953472) := by simp only [q11EdgeS005G019082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G019082E2AtanValue.hi = N3.frac (-557736046355) (549755813888) := by simp only [q11EdgeS005G019082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1331316953691 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-867706301861 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E2LogValue.hi) - (1 : Rat)) = N3.frac (-867706301861) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-522775367743612720871 : Int) * (-867706301861 : Int) * (738915322600733538230688808960000 : Int) = (453615481048834502030771460840931 : Int) * 336019785482100605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E2LogValue.hi) - (1 : Rat))) = N3.frac (453615481048834502030771460840931) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (577277595781823076742725632 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (65010240648750000 : Int) * (-139434011589 : Int) * (577277595781823076742725632 : Int) = (-566539915501342898647734375 : Int) * 67203957096420121 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G019082Y * q11EdgeS005G019082E2AtanValue.lo) = N3.frac (-566539915501342898647734375) (577277595781823076742725632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (577277595781823076742725632 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((453615481048834502030771460840931 : Int) * 577277595781823076742725632 + (-566539915501342898647734375 : Int) * 738915322600733538230688808960000) * (738915322600733538230688808960000 : Int) = (-271555610792884408238328539159069 : Int) * 738915322600733538230688808960000 * 577277595781823076742725632 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082E2AtanValue.lo)) = N3.frac (-271555610792884408238328539159069) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1331316953689 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-867706301863 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E2LogValue.lo) - (1 : Rat)) = N3.frac (-867706301863) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-522775367743612720871 : Int) * (-867706301863 : Int) * (738915322600733538230688808960000 : Int) = (453615481049880052766258686282673 : Int) * 336019785482100605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E2LogValue.lo) - (1 : Rat))) = N3.frac (453615481049880052766258686282673) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (65010240648750000 : Int) * (-557736046355 : Int) * (2309110383127292306970902528 : Int) = (-2266159662001308454550390625 : Int) * 67203957096420121 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G019082Y * q11EdgeS005G019082E2AtanValue.hi) = N3.frac (-2266159662001308454550390625) (2309110383127292306970902528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((453615481049880052766258686282673 : Int) * 2309110383127292306970902528 + (-2266159662001308454550390625 : Int) * 738915322600733538230688808960000) * (738915322600733538230688808960000 : Int) = (-271555610790538652689866313717327 : Int) * 738915322600733538230688808960000 * 2309110383127292306970902528 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082E2AtanValue.hi)) = N3.frac (-271555610790538652689866313717327) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (738915322600733538230688808960000 : Nat) := by decide +kernel
  have hInt79 : (-404076817089 : Int) * 738915322600733538230688808960000 ≤ (-271555610792884408238328539159069 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-271555610792884408238328539159069 : Int) * 1099511627776 < ((-404076817089 : Int)+1) * 738915322600733538230688808960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082E2AtanValue.lo))) = N3.frac (-404076817089) 1099511627776 := root129_rdn_cert (-404076817089 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (738915322600733538230688808960000 : Nat) := by decide +kernel
  have hInt83 : ((-404076817085 : Int)-1) * 738915322600733538230688808960000 < (-271555610790538652689866313717327 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-271555610790538652689866313717327 : Int) * 1099511627776 ≤ (-404076817085 : Int) * 738915322600733538230688808960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082E2AtanValue.hi))) = N3.frac (-404076817085) 1099511627776 := root129_rup_cert (-404076817085 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G019082E2.g.lo = N3.frac (-404076817089) (1099511627776) := by simp only [q11EdgeS005G019082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-404076817089 : Int) * 1099511627776 = (-404076817089 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082E2AtanValue.lo))) = q11EdgeS005G019082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G019082E2.g.hi = N3.frac (-404076817085) (1099511627776) := by simp only [q11EdgeS005G019082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-404076817085 : Int) * 1099511627776 = (-404076817085 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082E2AtanValue.hi))) = q11EdgeS005G019082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G019082E2.l.lo = N3.frac (1331316953689) (2199023255552) := by simp only [q11EdgeS005G019082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1331316953689 : Int) * 2199023255552 = (1331316953689 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E2LogValue.lo) = q11EdgeS005G019082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G019082E2.l.hi = N3.frac (1331316953691) (2199023255552) := by simp only [q11EdgeS005G019082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1331316953691 : Int) * 2199023255552 = (1331316953691 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E2LogValue.hi) = q11EdgeS005G019082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G019082E2.a.lo = N3.frac (-139434011589) (137438953472) := by simp only [q11EdgeS005G019082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-139434011589 : Int) * 137438953472 = (-139434011589 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G019082E2AtanValue.lo = q11EdgeS005G019082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G019082E2.a.hi = N3.frac (-557736046355) (549755813888) := by simp only [q11EdgeS005G019082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-557736046355 : Int) * 549755813888 = (-557736046355 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G019082E2AtanValue.hi = q11EdgeS005G019082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G019082E2_exact : edge (q11EdgeS005G019082X - 2) q11EdgeS005G019082Y = q11EdgeS005G019082E2 := by
  rw [q11EdgeS005G019082E2U_exact]
  exact q11EdgeS005G019082E2AtU_exact

end Li2Lean.P0.Q11Data
end
