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

def q11EdgeS005G019082E0U : Rat := ((149264203220588489129 : Rat) / 336019785482100605000)
def q11EdgeS005G019082E0LogArgument : Rat := ((127938087093286809612202042410214951178641 : Rat) / 112909296235436908513360843341366025000000)
def q11EdgeS005G019082E0AtanArgument : Rat := ((149264203220588489129 : Rat) / 325051203243750000000)
theorem q11EdgeS005G019082E0U_exact : q11EdgeS005G019082X = q11EdgeS005G019082E0U := by
  have hBridge1 : q11EdgeS005G019082X = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082E0U = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (149264203220588489129 : Int) * 336019785482100605000 = (149264203220588489129 : Int) * 336019785482100605000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082X = q11EdgeS005G019082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G019082E0LogArgument_exact : q11EdgeS005G019082E0U ^ 2 + q11EdgeS005G019082Y ^ 2 = q11EdgeS005G019082E0LogArgument := by
  have hBridge1 : q11EdgeS005G019082E0U = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (149264203220588489129 : Int) * (149264203220588489129 : Int) * (112909296235436908513360843341366025000000 : Int) = (22279802363077139090287979910214951178641 : Int) * 336019785482100605000 * 336019785482100605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082E0U * q11EdgeS005G019082E0U) = N3.frac (22279802363077139090287979910214951178641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E0U ^ 2) = (q11EdgeS005G019082E0U * q11EdgeS005G019082E0U) := pow_two q11EdgeS005G019082E0U
  have hBridge8 : (q11EdgeS005G019082E0U ^ 2) = N3.frac (22279802363077139090287979910214951178641) (112909296235436908513360843341366025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((22279802363077139090287979910214951178641 : Int) * 4516371849417476340534433733654641 + (4226331389208386820876562500000000 : Int) * 112909296235436908513360843341366025000000) * (112909296235436908513360843341366025000000 : Int) = (127938087093286809612202042410214951178641 : Int) * 112909296235436908513360843341366025000000 * 4516371849417476340534433733654641 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G019082E0U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = N3.frac (127938087093286809612202042410214951178641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082E0LogArgument = N3.frac (127938087093286809612202042410214951178641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (127938087093286809612202042410214951178641 : Int) * 112909296235436908513360843341366025000000 = (127938087093286809612202042410214951178641 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G019082E0U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = q11EdgeS005G019082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G019082E0AtanArgument_exact : q11EdgeS005G019082E0U / q11EdgeS005G019082Y = q11EdgeS005G019082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G019082E0U = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65010240648750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (149264203220588489129 : Int) * 67203957096420121 * (325051203243750000000 : Int) = (149264203220588489129 : Int) * 336019785482100605000 * (65010240648750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082E0U / q11EdgeS005G019082Y) = N3.frac (149264203220588489129) (325051203243750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G019082E0AtanArgument = N3.frac (149264203220588489129) (325051203243750000000) := by simp only [q11EdgeS005G019082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (149264203220588489129 : Int) * 325051203243750000000 = (149264203220588489129 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082E0U / q11EdgeS005G019082Y) = q11EdgeS005G019082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G019082E0LogK : Int := 0
def q11EdgeS005G019082E0LogDown : Rat := ((622931056541 : Rat) / 549755813888)
def q11EdgeS005G019082E0LogUp : Rat := ((1245862113083 : Rat) / 1099511627776)
def q11EdgeS005G019082E0LogY : Rat := ((73175242653 : Rat) / 1172686870429)
theorem q11EdgeS005G019082E0LogK_exact : logRed q11EdgeS005G019082E0LogArgument = q11EdgeS005G019082E0LogK := by
  have hBridge1 : q11EdgeS005G019082E0LogArgument = N3.frac (127938087093286809612202042410214951178641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (112909296235436908513360843341366025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (53598242610986401697039508699794111286961 : Int) * 127938087093286809612202042410214951178641 + (-60732436210680451343926499616785065617213 : Int) * 112909296235436908513360843341366025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G019082E0LogArgument.num = (127938087093286809612202042410214951178641 : Int) ∧ q11EdgeS005G019082E0LogArgument.den = (112909296235436908513360843341366025000000 : Nat) := N3.canonical hInt2 (53598242610986401697039508699794111286961) (-60732436210680451343926499616785065617213) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 127938087093286809612202042410214951178641 := by decide +kernel
  have hInt6 : (127938087093286809612202042410214951178641 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 127938087093286809612202042410214951178641 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (127938087093286809612202042410214951178641 : Int) * 1 * (112909296235436908513360843341366025000000 : Int) = (127938087093286809612202042410214951178641 : Int) * 112909296235436908513360843341366025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082E0LogArgument / pow2z (0 : Int)) = N3.frac (127938087093286809612202042410214951178641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (127938087093286809612202042410214951178641 : Int) * 3 ≤ (4 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G019082E0LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 112909296235436908513360843341366025000000 ≤ (127938087093286809612202042410214951178641 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G019082E0LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 136 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G019082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G019082E0LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 127938087093286809612202042410214951178641 : Int) - (Nat.log2 112909296235436908513360843341366025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G019082E0LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G019082E0LogDown_exact : rdn (q11EdgeS005G019082E0LogArgument / pow2z q11EdgeS005G019082E0LogK) = q11EdgeS005G019082E0LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082E0LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G019082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G019082E0LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082E0LogArgument = N3.frac (127938087093286809612202042410214951178641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (127938087093286809612202042410214951178641 : Int) * 1 * (112909296235436908513360843341366025000000 : Int) = (127938087093286809612202042410214951178641 : Int) * 112909296235436908513360843341366025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082E0LogArgument / pow2z q11EdgeS005G019082E0LogK) = N3.frac (127938087093286809612202042410214951178641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (112909296235436908513360843341366025000000 : Nat) := by decide +kernel
  have hInt17 : (1245862113082 : Int) * 112909296235436908513360843341366025000000 ≤ (127938087093286809612202042410214951178641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (127938087093286809612202042410214951178641 : Int) * 1099511627776 < ((1245862113082 : Int)+1) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G019082E0LogArgument / pow2z q11EdgeS005G019082E0LogK)) = N3.frac (1245862113082) 1099511627776 := root129_rdn_cert (1245862113082 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082E0LogDown = N3.frac (622931056541) (549755813888) := by simp only [q11EdgeS005G019082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1245862113082 : Int) * 549755813888 = (622931056541 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G019082E0LogArgument / pow2z q11EdgeS005G019082E0LogK)) = q11EdgeS005G019082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082E0LogUp_exact : rup (q11EdgeS005G019082E0LogArgument / pow2z q11EdgeS005G019082E0LogK) = q11EdgeS005G019082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082E0LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G019082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G019082E0LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082E0LogArgument = N3.frac (127938087093286809612202042410214951178641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (127938087093286809612202042410214951178641 : Int) * 1 * (112909296235436908513360843341366025000000 : Int) = (127938087093286809612202042410214951178641 : Int) * 112909296235436908513360843341366025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082E0LogArgument / pow2z q11EdgeS005G019082E0LogK) = N3.frac (127938087093286809612202042410214951178641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (112909296235436908513360843341366025000000 : Nat) := by decide +kernel
  have hInt17 : ((1245862113083 : Int)-1) * 112909296235436908513360843341366025000000 < (127938087093286809612202042410214951178641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (127938087093286809612202042410214951178641 : Int) * 1099511627776 ≤ (1245862113083 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G019082E0LogArgument / pow2z q11EdgeS005G019082E0LogK)) = N3.frac (1245862113083) 1099511627776 := root129_rup_cert (1245862113083 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082E0LogUp = N3.frac (1245862113083) (1099511627776) := by simp only [q11EdgeS005G019082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1245862113083 : Int) * 1099511627776 = (1245862113083 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G019082E0LogArgument / pow2z q11EdgeS005G019082E0LogK)) = q11EdgeS005G019082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082E0LogY_exact : logCoordinate q11EdgeS005G019082E0LogDown = q11EdgeS005G019082E0LogY := by
  have hBridge1 : q11EdgeS005G019082E0LogDown = N3.frac (622931056541) (549755813888) := by simp only [q11EdgeS005G019082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((622931056541 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (73175242653 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082E0LogDown - (1 : Rat)) = N3.frac (73175242653) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((622931056541 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1172686870429 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082E0LogDown + (1 : Rat)) = N3.frac (1172686870429) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (73175242653 : Int) * 549755813888 * (1172686870429 : Int) = (73175242653 : Int) * 549755813888 * (1172686870429 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G019082E0LogDown - (1 : Rat)) / (q11EdgeS005G019082E0LogDown + (1 : Rat))) = N3.frac (73175242653) (1172686870429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G019082E0LogDown = ((q11EdgeS005G019082E0LogDown - (1 : Rat)) / (q11EdgeS005G019082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G019082E0LogDown = N3.frac (73175242653) (1172686870429) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G019082E0LogY = N3.frac (73175242653) (1172686870429) := by simp only [q11EdgeS005G019082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (73175242653 : Int) * 1172686870429 = (73175242653 : Int) * 1172686870429 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G019082E0LogDown = q11EdgeS005G019082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G019082E0LogH0 : Rat := ((1896033399935936005730313999089278378162614987693521404953928407624281526283876775754640358832240826710190675637479475699692 : Rat) / 1893569967977286802754762483860365335244710883096783986963680223805576357473082295036264437939826990574464278255078566337385)
def q11EdgeS005G019082E0LogH1 : Rat := ((1380172861399356480533878960682304093202819977999263505419856071168648985591159952092871927627906369 : Rat) / 4130841070218764157247584697487278587531811004204417333234288916727290569260408734315588584096633955)
def q11EdgeS005G019082E0LogH2 : Rat := ((200813523034540102815861090565203968254869188311103870806174205250893962592 : Rat) / 1001274385066761432609732450410662393177678270316755944950721471307537954585)
def q11EdgeS005G019082E0LogH3 : Rat := ((20865959645310955658721883906486101013582576419815 : Rat) / 145619312457023785639778994903917811777068214345437)
def q11EdgeS005G019082E0LogH4 : Rat := ((15175331002078113455390132 : Rat) / 136144255111579661229760059)
def q11EdgeS005G019082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082E0LogP1 : Rat := ((5354616137325430478409 : Rat) / 1375194496076562234644041)
def q11EdgeS005G019082E0LogP2 : Rat := ((28671913978105913351426827968343510615171281 : Rat) / 1891159902039269943373753180570361191909976809681)
def q11EdgeS005G019082E0LogP3 : Rat := ((153527093275172503009470546747641820267722308428307256869307371929 : Rat) / 2600712688485094630155149221845876345916047455368197259612263561837760921)
def q11EdgeS005G019082E0LogP4 : Rat := ((822078651167905261486474607777509749787479409507405608519183237225109367908324967180961 : Rat) / 3576485775081181088526047357131842932927974895415079942194189538292026466892128774299210895321761)
def q11EdgeS005G019082E0LogP5 : Rat := ((4401915611694388858382078377878131085978735196807586602695355066314277289935887485132922955491196362306371049 : Rat) / 4918363553187757929233149308728221649986262034017620745360208373520977551878135831263024514129420754738868255207996276201)
def q11EdgeS005G019082E0LogP6 : Rat := ((23570568369523517996875435435069183648607684805284648613915375610666982698296108002120016712675695795403431202658140538104737181041 : Rat) / 6763706488047368863285644779781155795362181087107543706347351318959425640127173306219760918629944330886040131044359926773292769218042722754768241)
theorem q11EdgeS005G019082E0LogH6_exact : hsum (q11EdgeS005G019082E0LogY ^ 2) 6 0 = q11EdgeS005G019082E0LogH6 := by
  have hBridge1 : q11EdgeS005G019082E0LogY = N3.frac (73175242653) (1172686870429) := by simp only [q11EdgeS005G019082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (73175242653 : Int) * (73175242653 : Int) * (1375194496076562234644041 : Int) = (5354616137325430478409 : Int) * 1172686870429 * 1172686870429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) = N3.frac (5354616137325430478409) (1375194496076562234644041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E0LogY ^ 2) = (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) := pow_two q11EdgeS005G019082E0LogY
  have hBridge8 : (q11EdgeS005G019082E0LogY ^ 2) = N3.frac (5354616137325430478409) (1375194496076562234644041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G019082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G019082E0LogH5_exact : hsum (q11EdgeS005G019082E0LogY ^ 2) 5 1 = q11EdgeS005G019082E0LogH5 := by
  have hBridge1 : q11EdgeS005G019082E0LogY = N3.frac (73175242653) (1172686870429) := by simp only [q11EdgeS005G019082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (73175242653 : Int) * (73175242653 : Int) * (1375194496076562234644041 : Int) = (5354616137325430478409 : Int) * 1172686870429 * 1172686870429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) = N3.frac (5354616137325430478409) (1375194496076562234644041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E0LogY ^ 2) = (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) := pow_two q11EdgeS005G019082E0LogY
  have hBridge8 : (q11EdgeS005G019082E0LogY ^ 2) = N3.frac (5354616137325430478409) (1375194496076562234644041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5354616137325430478409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1375194496076562234644041 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082E0LogY ^ 2) * q11EdgeS005G019082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082E0LogY ^ 2) * q11EdgeS005G019082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082E0LogY ^ 2) * q11EdgeS005G019082E0LogH6)) = q11EdgeS005G019082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082E0LogY ^ 2) 5 0 q11EdgeS005G019082E0LogH6 q11EdgeS005G019082E0LogH5 q11EdgeS005G019082E0LogH6_exact hBridge32
theorem q11EdgeS005G019082E0LogH4_exact : hsum (q11EdgeS005G019082E0LogY ^ 2) 4 2 = q11EdgeS005G019082E0LogH4 := by
  have hBridge1 : q11EdgeS005G019082E0LogY = N3.frac (73175242653) (1172686870429) := by simp only [q11EdgeS005G019082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (73175242653 : Int) * (73175242653 : Int) * (1375194496076562234644041 : Int) = (5354616137325430478409 : Int) * 1172686870429 * 1172686870429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) = N3.frac (5354616137325430478409) (1375194496076562234644041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E0LogY ^ 2) = (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) := pow_two q11EdgeS005G019082E0LogY
  have hBridge8 : (q11EdgeS005G019082E0LogY ^ 2) = N3.frac (5354616137325430478409) (1375194496076562234644041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082E0LogH4 = N3.frac (15175331002078113455390132) (136144255111579661229760059) := by simp only [q11EdgeS005G019082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15127139456842184581084451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5354616137325430478409 : Int) * (1 : Int) * (15127139456842184581084451 : Int) = (5354616137325430478409 : Int) * 1375194496076562234644041 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082E0LogY ^ 2) * q11EdgeS005G019082E0LogH5) = N3.frac (5354616137325430478409) (15127139456842184581084451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15127139456842184581084451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (136144255111579661229760059 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15127139456842184581084451 + (5354616137325430478409 : Int) * 9) * (136144255111579661229760059 : Int) = (15175331002078113455390132 : Int) * 9 * 15127139456842184581084451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082E0LogY ^ 2) * q11EdgeS005G019082E0LogH5)) = N3.frac (15175331002078113455390132) (136144255111579661229760059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136144255111579661229760059 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (136144255111579661229760059 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15175331002078113455390132 : Int) * 136144255111579661229760059 = (15175331002078113455390132 : Int) * 136144255111579661229760059 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082E0LogY ^ 2) * q11EdgeS005G019082E0LogH5)) = q11EdgeS005G019082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082E0LogY ^ 2) 4 1 q11EdgeS005G019082E0LogH5 q11EdgeS005G019082E0LogH4 q11EdgeS005G019082E0LogH5_exact hBridge32
theorem q11EdgeS005G019082E0LogH3_exact : hsum (q11EdgeS005G019082E0LogY ^ 2) 3 3 = q11EdgeS005G019082E0LogH3 := by
  have hBridge1 : q11EdgeS005G019082E0LogY = N3.frac (73175242653) (1172686870429) := by simp only [q11EdgeS005G019082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (73175242653 : Int) * (73175242653 : Int) * (1375194496076562234644041 : Int) = (5354616137325430478409 : Int) * 1172686870429 * 1172686870429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) = N3.frac (5354616137325430478409) (1375194496076562234644041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E0LogY ^ 2) = (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) := pow_two q11EdgeS005G019082E0LogY
  have hBridge8 : (q11EdgeS005G019082E0LogY ^ 2) = N3.frac (5354616137325430478409) (1375194496076562234644041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082E0LogH3 = N3.frac (20865959645310955658721883906486101013582576419815) (145619312457023785639778994903917811777068214345437) := by simp only [q11EdgeS005G019082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082E0LogH4 = N3.frac (15175331002078113455390132) (136144255111579661229760059) := by simp only [q11EdgeS005G019082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (136144255111579661229760059 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20802758922431969377111284986273973111009744906491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5354616137325430478409 : Int) * (15175331002078113455390132 : Int) * (20802758922431969377111284986273973111009744906491 : Int) = (9028674696998040230085560030303986081833073332 : Int) * 1375194496076562234644041 * 136144255111579661229760059 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082E0LogY ^ 2) * q11EdgeS005G019082E0LogH4) = N3.frac (9028674696998040230085560030303986081833073332) (20802758922431969377111284986273973111009744906491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20802758922431969377111284986273973111009744906491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (145619312457023785639778994903917811777068214345437 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20802758922431969377111284986273973111009744906491 + (9028674696998040230085560030303986081833073332 : Int) * 7) * (145619312457023785639778994903917811777068214345437 : Int) = (20865959645310955658721883906486101013582576419815 : Int) * 7 * 20802758922431969377111284986273973111009744906491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082E0LogY ^ 2) * q11EdgeS005G019082E0LogH4)) = N3.frac (20865959645310955658721883906486101013582576419815) (145619312457023785639778994903917811777068214345437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (145619312457023785639778994903917811777068214345437 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (145619312457023785639778994903917811777068214345437 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20865959645310955658721883906486101013582576419815 : Int) * 145619312457023785639778994903917811777068214345437 = (20865959645310955658721883906486101013582576419815 : Int) * 145619312457023785639778994903917811777068214345437 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082E0LogY ^ 2) * q11EdgeS005G019082E0LogH4)) = q11EdgeS005G019082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082E0LogY ^ 2) 3 2 q11EdgeS005G019082E0LogH4 q11EdgeS005G019082E0LogH3 q11EdgeS005G019082E0LogH4_exact hBridge32
theorem q11EdgeS005G019082E0LogH2_exact : hsum (q11EdgeS005G019082E0LogY ^ 2) 2 4 = q11EdgeS005G019082E0LogH2 := by
  have hBridge1 : q11EdgeS005G019082E0LogY = N3.frac (73175242653) (1172686870429) := by simp only [q11EdgeS005G019082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (73175242653 : Int) * (73175242653 : Int) * (1375194496076562234644041 : Int) = (5354616137325430478409 : Int) * 1172686870429 * 1172686870429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) = N3.frac (5354616137325430478409) (1375194496076562234644041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E0LogY ^ 2) = (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) := pow_two q11EdgeS005G019082E0LogY
  have hBridge8 : (q11EdgeS005G019082E0LogY ^ 2) = N3.frac (5354616137325430478409) (1375194496076562234644041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082E0LogH2 = N3.frac (200813523034540102815861090565203968254869188311103870806174205250893962592) (1001274385066761432609732450410662393177678270316755944950721471307537954585) := by simp only [q11EdgeS005G019082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082E0LogH3 = N3.frac (20865959645310955658721883906486101013582576419815) (145619312457023785639778994903917811777068214345437) := by simp only [q11EdgeS005G019082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (145619312457023785639778994903917811777068214345437 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (200254877013352286521946490082132478635535654063351188990144294261507590917 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5354616137325430478409 : Int) * (20865959645310955658721883906486101013582576419815 : Int) * (200254877013352286521946490082132478635535654063351188990144294261507590917 : Int) = (111729204237563258782920096614297923866706849550536363205982197877274335 : Int) * 1375194496076562234644041 * 145619312457023785639778994903917811777068214345437 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082E0LogY ^ 2) * q11EdgeS005G019082E0LogH3) = N3.frac (111729204237563258782920096614297923866706849550536363205982197877274335) (200254877013352286521946490082132478635535654063351188990144294261507590917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (200254877013352286521946490082132478635535654063351188990144294261507590917 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1001274385066761432609732450410662393177678270316755944950721471307537954585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 200254877013352286521946490082132478635535654063351188990144294261507590917 + (111729204237563258782920096614297923866706849550536363205982197877274335 : Int) * 5) * (1001274385066761432609732450410662393177678270316755944950721471307537954585 : Int) = (200813523034540102815861090565203968254869188311103870806174205250893962592 : Int) * 5 * 200254877013352286521946490082132478635535654063351188990144294261507590917 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082E0LogY ^ 2) * q11EdgeS005G019082E0LogH3)) = N3.frac (200813523034540102815861090565203968254869188311103870806174205250893962592) (1001274385066761432609732450410662393177678270316755944950721471307537954585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1001274385066761432609732450410662393177678270316755944950721471307537954585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1001274385066761432609732450410662393177678270316755944950721471307537954585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (200813523034540102815861090565203968254869188311103870806174205250893962592 : Int) * 1001274385066761432609732450410662393177678270316755944950721471307537954585 = (200813523034540102815861090565203968254869188311103870806174205250893962592 : Int) * 1001274385066761432609732450410662393177678270316755944950721471307537954585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082E0LogY ^ 2) * q11EdgeS005G019082E0LogH3)) = q11EdgeS005G019082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082E0LogY ^ 2) 2 3 q11EdgeS005G019082E0LogH3 q11EdgeS005G019082E0LogH2 q11EdgeS005G019082E0LogH3_exact hBridge32
theorem q11EdgeS005G019082E0LogH1_exact : hsum (q11EdgeS005G019082E0LogY ^ 2) 1 5 = q11EdgeS005G019082E0LogH1 := by
  have hBridge1 : q11EdgeS005G019082E0LogY = N3.frac (73175242653) (1172686870429) := by simp only [q11EdgeS005G019082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (73175242653 : Int) * (73175242653 : Int) * (1375194496076562234644041 : Int) = (5354616137325430478409 : Int) * 1172686870429 * 1172686870429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) = N3.frac (5354616137325430478409) (1375194496076562234644041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E0LogY ^ 2) = (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) := pow_two q11EdgeS005G019082E0LogY
  have hBridge8 : (q11EdgeS005G019082E0LogY ^ 2) = N3.frac (5354616137325430478409) (1375194496076562234644041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082E0LogH1 = N3.frac (1380172861399356480533878960682304093202819977999263505419856071168648985591159952092871927627906369) (4130841070218764157247584697487278587531811004204417333234288916727290569260408734315588584096633955) := by simp only [q11EdgeS005G019082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082E0LogH2 = N3.frac (200813523034540102815861090565203968254869188311103870806174205250893962592) (1001274385066761432609732450410662393177678270316755944950721471307537954585) := by simp only [q11EdgeS005G019082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1001274385066761432609732450410662393177678270316755944950721471307537954585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1376947023406254719082528232495759529177270334734805777744762972242430189753469578105196194698877985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5354616137325430478409 : Int) * (200813523034540102815861090565203968254869188311103870806174205250893962592 : Int) * (1376947023406254719082528232495759529177270334734805777744762972242430189753469578105196194698877985 : Int) = (1075279331033920483783576062181521341849881088152575891697699642072931945896791329225244309676128 : Int) * 1375194496076562234644041 * 1001274385066761432609732450410662393177678270316755944950721471307537954585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082E0LogY ^ 2) * q11EdgeS005G019082E0LogH2) = N3.frac (1075279331033920483783576062181521341849881088152575891697699642072931945896791329225244309676128) (1376947023406254719082528232495759529177270334734805777744762972242430189753469578105196194698877985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1376947023406254719082528232495759529177270334734805777744762972242430189753469578105196194698877985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4130841070218764157247584697487278587531811004204417333234288916727290569260408734315588584096633955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1376947023406254719082528232495759529177270334734805777744762972242430189753469578105196194698877985 + (1075279331033920483783576062181521341849881088152575891697699642072931945896791329225244309676128 : Int) * 3) * (4130841070218764157247584697487278587531811004204417333234288916727290569260408734315588584096633955 : Int) = (1380172861399356480533878960682304093202819977999263505419856071168648985591159952092871927627906369 : Int) * 3 * 1376947023406254719082528232495759529177270334734805777744762972242430189753469578105196194698877985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082E0LogY ^ 2) * q11EdgeS005G019082E0LogH2)) = N3.frac (1380172861399356480533878960682304093202819977999263505419856071168648985591159952092871927627906369) (4130841070218764157247584697487278587531811004204417333234288916727290569260408734315588584096633955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4130841070218764157247584697487278587531811004204417333234288916727290569260408734315588584096633955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4130841070218764157247584697487278587531811004204417333234288916727290569260408734315588584096633955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1380172861399356480533878960682304093202819977999263505419856071168648985591159952092871927627906369 : Int) * 4130841070218764157247584697487278587531811004204417333234288916727290569260408734315588584096633955 = (1380172861399356480533878960682304093202819977999263505419856071168648985591159952092871927627906369 : Int) * 4130841070218764157247584697487278587531811004204417333234288916727290569260408734315588584096633955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082E0LogY ^ 2) * q11EdgeS005G019082E0LogH2)) = q11EdgeS005G019082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082E0LogY ^ 2) 1 4 q11EdgeS005G019082E0LogH2 q11EdgeS005G019082E0LogH1 q11EdgeS005G019082E0LogH2_exact hBridge32
theorem q11EdgeS005G019082E0LogH0_exact : hsum (q11EdgeS005G019082E0LogY ^ 2) 0 6 = q11EdgeS005G019082E0LogH0 := by
  have hBridge1 : q11EdgeS005G019082E0LogY = N3.frac (73175242653) (1172686870429) := by simp only [q11EdgeS005G019082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (73175242653 : Int) * (73175242653 : Int) * (1375194496076562234644041 : Int) = (5354616137325430478409 : Int) * 1172686870429 * 1172686870429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) = N3.frac (5354616137325430478409) (1375194496076562234644041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E0LogY ^ 2) = (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) := pow_two q11EdgeS005G019082E0LogY
  have hBridge8 : (q11EdgeS005G019082E0LogY ^ 2) = N3.frac (5354616137325430478409) (1375194496076562234644041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082E0LogH0 = N3.frac (1896033399935936005730313999089278378162614987693521404953928407624281526283876775754640358832240826710190675637479475699692) (1893569967977286802754762483860365335244710883096783986963680223805576357473082295036264437939826990574464278255078566337385) := by simp only [q11EdgeS005G019082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082E0LogH1 = N3.frac (1380172861399356480533878960682304093202819977999263505419856071168648985591159952092871927627906369) (4130841070218764157247584697487278587531811004204417333234288916727290569260408734315588584096633955) := by simp only [q11EdgeS005G019082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4130841070218764157247584697487278587531811004204417333234288916727290569260408734315588584096633955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1893569967977286802754762483860365335244710883096783986963680223805576357473082295036264437939826990574464278255078566337385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5354616137325430478409 : Int) * (1380172861399356480533878960682304093202819977999263505419856071168648985591159952092871927627906369 : Int) * (1893569967977286802754762483860365335244710883096783986963680223805576357473082295036264437939826990574464278255078566337385 : Int) = (2463431958649202975551515228913042917904104596737417990248183818705168810794480718375920892413836135726397382400909362307 : Int) * 1375194496076562234644041 * 4130841070218764157247584697487278587531811004204417333234288916727290569260408734315588584096633955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082E0LogY ^ 2) * q11EdgeS005G019082E0LogH1) = N3.frac (2463431958649202975551515228913042917904104596737417990248183818705168810794480718375920892413836135726397382400909362307) (1893569967977286802754762483860365335244710883096783986963680223805576357473082295036264437939826990574464278255078566337385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1893569967977286802754762483860365335244710883096783986963680223805576357473082295036264437939826990574464278255078566337385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1893569967977286802754762483860365335244710883096783986963680223805576357473082295036264437939826990574464278255078566337385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1893569967977286802754762483860365335244710883096783986963680223805576357473082295036264437939826990574464278255078566337385 + (2463431958649202975551515228913042917904104596737417990248183818705168810794480718375920892413836135726397382400909362307 : Int) * 1) * (1893569967977286802754762483860365335244710883096783986963680223805576357473082295036264437939826990574464278255078566337385 : Int) = (1896033399935936005730313999089278378162614987693521404953928407624281526283876775754640358832240826710190675637479475699692 : Int) * 1 * 1893569967977286802754762483860365335244710883096783986963680223805576357473082295036264437939826990574464278255078566337385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082E0LogY ^ 2) * q11EdgeS005G019082E0LogH1)) = N3.frac (1896033399935936005730313999089278378162614987693521404953928407624281526283876775754640358832240826710190675637479475699692) (1893569967977286802754762483860365335244710883096783986963680223805576357473082295036264437939826990574464278255078566337385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1893569967977286802754762483860365335244710883096783986963680223805576357473082295036264437939826990574464278255078566337385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1893569967977286802754762483860365335244710883096783986963680223805576357473082295036264437939826990574464278255078566337385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1896033399935936005730313999089278378162614987693521404953928407624281526283876775754640358832240826710190675637479475699692 : Int) * 1893569967977286802754762483860365335244710883096783986963680223805576357473082295036264437939826990574464278255078566337385 = (1896033399935936005730313999089278378162614987693521404953928407624281526283876775754640358832240826710190675637479475699692 : Int) * 1893569967977286802754762483860365335244710883096783986963680223805576357473082295036264437939826990574464278255078566337385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082E0LogY ^ 2) * q11EdgeS005G019082E0LogH1)) = q11EdgeS005G019082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082E0LogY ^ 2) 0 5 q11EdgeS005G019082E0LogH1 q11EdgeS005G019082E0LogH0 q11EdgeS005G019082E0LogH1_exact hBridge32
theorem q11EdgeS005G019082E0LogP0_exact : (q11EdgeS005G019082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G019082E0LogP0 := by
  have hBridge1 : q11EdgeS005G019082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G019082E0LogP1_exact : (q11EdgeS005G019082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G019082E0LogP1 := by
  have hBridge1 : q11EdgeS005G019082E0LogP1 = N3.frac (5354616137325430478409) (1375194496076562234644041) := by simp only [q11EdgeS005G019082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082E0LogY = N3.frac (73175242653) (1172686870429) := by simp only [q11EdgeS005G019082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (73175242653 : Int) * (73175242653 : Int) * (1375194496076562234644041 : Int) = (5354616137325430478409 : Int) * 1172686870429 * 1172686870429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) = N3.frac (5354616137325430478409) (1375194496076562234644041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E0LogY ^ 2) = (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) := pow_two q11EdgeS005G019082E0LogY
  have hBridge10 : (q11EdgeS005G019082E0LogY ^ 2) = N3.frac (5354616137325430478409) (1375194496076562234644041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5354616137325430478409 : Int) * (1375194496076562234644041 : Int) = (5354616137325430478409 : Int) * 1 * 1375194496076562234644041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082E0LogP0 * (q11EdgeS005G019082E0LogY ^ 2)) = N3.frac (5354616137325430478409) (1375194496076562234644041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5354616137325430478409 : Int) * 1375194496076562234644041 = (5354616137325430478409 : Int) * 1375194496076562234644041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082E0LogP0 * (q11EdgeS005G019082E0LogY ^ 2)) = q11EdgeS005G019082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E0LogY ^ 2) 0 q11EdgeS005G019082E0LogP0 q11EdgeS005G019082E0LogP1 q11EdgeS005G019082E0LogP0_exact hBridge19
theorem q11EdgeS005G019082E0LogP2_exact : (q11EdgeS005G019082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G019082E0LogP2 := by
  have hBridge1 : q11EdgeS005G019082E0LogP2 = N3.frac (28671913978105913351426827968343510615171281) (1891159902039269943373753180570361191909976809681) := by simp only [q11EdgeS005G019082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082E0LogP1 = N3.frac (5354616137325430478409) (1375194496076562234644041) := by simp only [q11EdgeS005G019082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082E0LogY = N3.frac (73175242653) (1172686870429) := by simp only [q11EdgeS005G019082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (73175242653 : Int) * (73175242653 : Int) * (1375194496076562234644041 : Int) = (5354616137325430478409 : Int) * 1172686870429 * 1172686870429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) = N3.frac (5354616137325430478409) (1375194496076562234644041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E0LogY ^ 2) = (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) := pow_two q11EdgeS005G019082E0LogY
  have hBridge10 : (q11EdgeS005G019082E0LogY ^ 2) = N3.frac (5354616137325430478409) (1375194496076562234644041) := hBridge9.trans hBridge8
  have hInt11 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1891159902039269943373753180570361191909976809681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5354616137325430478409 : Int) * (5354616137325430478409 : Int) * (1891159902039269943373753180570361191909976809681 : Int) = (28671913978105913351426827968343510615171281 : Int) * 1375194496076562234644041 * 1375194496076562234644041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082E0LogP1 * (q11EdgeS005G019082E0LogY ^ 2)) = N3.frac (28671913978105913351426827968343510615171281) (1891159902039269943373753180570361191909976809681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1891159902039269943373753180570361191909976809681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1891159902039269943373753180570361191909976809681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28671913978105913351426827968343510615171281 : Int) * 1891159902039269943373753180570361191909976809681 = (28671913978105913351426827968343510615171281 : Int) * 1891159902039269943373753180570361191909976809681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082E0LogP1 * (q11EdgeS005G019082E0LogY ^ 2)) = q11EdgeS005G019082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E0LogY ^ 2) 1 q11EdgeS005G019082E0LogP1 q11EdgeS005G019082E0LogP2 q11EdgeS005G019082E0LogP1_exact hBridge19
theorem q11EdgeS005G019082E0LogP3_exact : (q11EdgeS005G019082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G019082E0LogP3 := by
  have hBridge1 : q11EdgeS005G019082E0LogP3 = N3.frac (153527093275172503009470546747641820267722308428307256869307371929) (2600712688485094630155149221845876345916047455368197259612263561837760921) := by simp only [q11EdgeS005G019082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082E0LogP2 = N3.frac (28671913978105913351426827968343510615171281) (1891159902039269943373753180570361191909976809681) := by simp only [q11EdgeS005G019082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082E0LogY = N3.frac (73175242653) (1172686870429) := by simp only [q11EdgeS005G019082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (73175242653 : Int) * (73175242653 : Int) * (1375194496076562234644041 : Int) = (5354616137325430478409 : Int) * 1172686870429 * 1172686870429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) = N3.frac (5354616137325430478409) (1375194496076562234644041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E0LogY ^ 2) = (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) := pow_two q11EdgeS005G019082E0LogY
  have hBridge10 : (q11EdgeS005G019082E0LogY ^ 2) = N3.frac (5354616137325430478409) (1375194496076562234644041) := hBridge9.trans hBridge8
  have hInt11 : (1891159902039269943373753180570361191909976809681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2600712688485094630155149221845876345916047455368197259612263561837760921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28671913978105913351426827968343510615171281 : Int) * (5354616137325430478409 : Int) * (2600712688485094630155149221845876345916047455368197259612263561837760921 : Int) = (153527093275172503009470546747641820267722308428307256869307371929 : Int) * 1891159902039269943373753180570361191909976809681 * 1375194496076562234644041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082E0LogP2 * (q11EdgeS005G019082E0LogY ^ 2)) = N3.frac (153527093275172503009470546747641820267722308428307256869307371929) (2600712688485094630155149221845876345916047455368197259612263561837760921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2600712688485094630155149221845876345916047455368197259612263561837760921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2600712688485094630155149221845876345916047455368197259612263561837760921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (153527093275172503009470546747641820267722308428307256869307371929 : Int) * 2600712688485094630155149221845876345916047455368197259612263561837760921 = (153527093275172503009470546747641820267722308428307256869307371929 : Int) * 2600712688485094630155149221845876345916047455368197259612263561837760921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082E0LogP2 * (q11EdgeS005G019082E0LogY ^ 2)) = q11EdgeS005G019082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E0LogY ^ 2) 2 q11EdgeS005G019082E0LogP2 q11EdgeS005G019082E0LogP3 q11EdgeS005G019082E0LogP2_exact hBridge19
theorem q11EdgeS005G019082E0LogP4_exact : (q11EdgeS005G019082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G019082E0LogP4 := by
  have hBridge1 : q11EdgeS005G019082E0LogP4 = N3.frac (822078651167905261486474607777509749787479409507405608519183237225109367908324967180961) (3576485775081181088526047357131842932927974895415079942194189538292026466892128774299210895321761) := by simp only [q11EdgeS005G019082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082E0LogP3 = N3.frac (153527093275172503009470546747641820267722308428307256869307371929) (2600712688485094630155149221845876345916047455368197259612263561837760921) := by simp only [q11EdgeS005G019082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082E0LogY = N3.frac (73175242653) (1172686870429) := by simp only [q11EdgeS005G019082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (73175242653 : Int) * (73175242653 : Int) * (1375194496076562234644041 : Int) = (5354616137325430478409 : Int) * 1172686870429 * 1172686870429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) = N3.frac (5354616137325430478409) (1375194496076562234644041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E0LogY ^ 2) = (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) := pow_two q11EdgeS005G019082E0LogY
  have hBridge10 : (q11EdgeS005G019082E0LogY ^ 2) = N3.frac (5354616137325430478409) (1375194496076562234644041) := hBridge9.trans hBridge8
  have hInt11 : (2600712688485094630155149221845876345916047455368197259612263561837760921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3576485775081181088526047357131842932927974895415079942194189538292026466892128774299210895321761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (153527093275172503009470546747641820267722308428307256869307371929 : Int) * (5354616137325430478409 : Int) * (3576485775081181088526047357131842932927974895415079942194189538292026466892128774299210895321761 : Int) = (822078651167905261486474607777509749787479409507405608519183237225109367908324967180961 : Int) * 2600712688485094630155149221845876345916047455368197259612263561837760921 * 1375194496076562234644041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082E0LogP3 * (q11EdgeS005G019082E0LogY ^ 2)) = N3.frac (822078651167905261486474607777509749787479409507405608519183237225109367908324967180961) (3576485775081181088526047357131842932927974895415079942194189538292026466892128774299210895321761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3576485775081181088526047357131842932927974895415079942194189538292026466892128774299210895321761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3576485775081181088526047357131842932927974895415079942194189538292026466892128774299210895321761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (822078651167905261486474607777509749787479409507405608519183237225109367908324967180961 : Int) * 3576485775081181088526047357131842932927974895415079942194189538292026466892128774299210895321761 = (822078651167905261486474607777509749787479409507405608519183237225109367908324967180961 : Int) * 3576485775081181088526047357131842932927974895415079942194189538292026466892128774299210895321761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082E0LogP3 * (q11EdgeS005G019082E0LogY ^ 2)) = q11EdgeS005G019082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E0LogY ^ 2) 3 q11EdgeS005G019082E0LogP3 q11EdgeS005G019082E0LogP4 q11EdgeS005G019082E0LogP3_exact hBridge19
theorem q11EdgeS005G019082E0LogP5_exact : (q11EdgeS005G019082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G019082E0LogP5 := by
  have hBridge1 : q11EdgeS005G019082E0LogP5 = N3.frac (4401915611694388858382078377878131085978735196807586602695355066314277289935887485132922955491196362306371049) (4918363553187757929233149308728221649986262034017620745360208373520977551878135831263024514129420754738868255207996276201) := by simp only [q11EdgeS005G019082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082E0LogP4 = N3.frac (822078651167905261486474607777509749787479409507405608519183237225109367908324967180961) (3576485775081181088526047357131842932927974895415079942194189538292026466892128774299210895321761) := by simp only [q11EdgeS005G019082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082E0LogY = N3.frac (73175242653) (1172686870429) := by simp only [q11EdgeS005G019082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (73175242653 : Int) * (73175242653 : Int) * (1375194496076562234644041 : Int) = (5354616137325430478409 : Int) * 1172686870429 * 1172686870429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) = N3.frac (5354616137325430478409) (1375194496076562234644041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E0LogY ^ 2) = (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) := pow_two q11EdgeS005G019082E0LogY
  have hBridge10 : (q11EdgeS005G019082E0LogY ^ 2) = N3.frac (5354616137325430478409) (1375194496076562234644041) := hBridge9.trans hBridge8
  have hInt11 : (3576485775081181088526047357131842932927974895415079942194189538292026466892128774299210895321761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4918363553187757929233149308728221649986262034017620745360208373520977551878135831263024514129420754738868255207996276201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (822078651167905261486474607777509749787479409507405608519183237225109367908324967180961 : Int) * (5354616137325430478409 : Int) * (4918363553187757929233149308728221649986262034017620745360208373520977551878135831263024514129420754738868255207996276201 : Int) = (4401915611694388858382078377878131085978735196807586602695355066314277289935887485132922955491196362306371049 : Int) * 3576485775081181088526047357131842932927974895415079942194189538292026466892128774299210895321761 * 1375194496076562234644041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082E0LogP4 * (q11EdgeS005G019082E0LogY ^ 2)) = N3.frac (4401915611694388858382078377878131085978735196807586602695355066314277289935887485132922955491196362306371049) (4918363553187757929233149308728221649986262034017620745360208373520977551878135831263024514129420754738868255207996276201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4918363553187757929233149308728221649986262034017620745360208373520977551878135831263024514129420754738868255207996276201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4918363553187757929233149308728221649986262034017620745360208373520977551878135831263024514129420754738868255207996276201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4401915611694388858382078377878131085978735196807586602695355066314277289935887485132922955491196362306371049 : Int) * 4918363553187757929233149308728221649986262034017620745360208373520977551878135831263024514129420754738868255207996276201 = (4401915611694388858382078377878131085978735196807586602695355066314277289935887485132922955491196362306371049 : Int) * 4918363553187757929233149308728221649986262034017620745360208373520977551878135831263024514129420754738868255207996276201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082E0LogP4 * (q11EdgeS005G019082E0LogY ^ 2)) = q11EdgeS005G019082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E0LogY ^ 2) 4 q11EdgeS005G019082E0LogP4 q11EdgeS005G019082E0LogP5 q11EdgeS005G019082E0LogP4_exact hBridge19
theorem q11EdgeS005G019082E0LogP6_exact : (q11EdgeS005G019082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G019082E0LogP6 := by
  have hBridge1 : q11EdgeS005G019082E0LogP6 = N3.frac (23570568369523517996875435435069183648607684805284648613915375610666982698296108002120016712675695795403431202658140538104737181041) (6763706488047368863285644779781155795362181087107543706347351318959425640127173306219760918629944330886040131044359926773292769218042722754768241) := by simp only [q11EdgeS005G019082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082E0LogP5 = N3.frac (4401915611694388858382078377878131085978735196807586602695355066314277289935887485132922955491196362306371049) (4918363553187757929233149308728221649986262034017620745360208373520977551878135831263024514129420754738868255207996276201) := by simp only [q11EdgeS005G019082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082E0LogY = N3.frac (73175242653) (1172686870429) := by simp only [q11EdgeS005G019082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (73175242653 : Int) * (73175242653 : Int) * (1375194496076562234644041 : Int) = (5354616137325430478409 : Int) * 1172686870429 * 1172686870429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) = N3.frac (5354616137325430478409) (1375194496076562234644041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E0LogY ^ 2) = (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) := pow_two q11EdgeS005G019082E0LogY
  have hBridge10 : (q11EdgeS005G019082E0LogY ^ 2) = N3.frac (5354616137325430478409) (1375194496076562234644041) := hBridge9.trans hBridge8
  have hInt11 : (4918363553187757929233149308728221649986262034017620745360208373520977551878135831263024514129420754738868255207996276201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6763706488047368863285644779781155795362181087107543706347351318959425640127173306219760918629944330886040131044359926773292769218042722754768241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4401915611694388858382078377878131085978735196807586602695355066314277289935887485132922955491196362306371049 : Int) * (5354616137325430478409 : Int) * (6763706488047368863285644779781155795362181087107543706347351318959425640127173306219760918629944330886040131044359926773292769218042722754768241 : Int) = (23570568369523517996875435435069183648607684805284648613915375610666982698296108002120016712675695795403431202658140538104737181041 : Int) * 4918363553187757929233149308728221649986262034017620745360208373520977551878135831263024514129420754738868255207996276201 * 1375194496076562234644041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082E0LogP5 * (q11EdgeS005G019082E0LogY ^ 2)) = N3.frac (23570568369523517996875435435069183648607684805284648613915375610666982698296108002120016712675695795403431202658140538104737181041) (6763706488047368863285644779781155795362181087107543706347351318959425640127173306219760918629944330886040131044359926773292769218042722754768241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6763706488047368863285644779781155795362181087107543706347351318959425640127173306219760918629944330886040131044359926773292769218042722754768241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6763706488047368863285644779781155795362181087107543706347351318959425640127173306219760918629944330886040131044359926773292769218042722754768241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23570568369523517996875435435069183648607684805284648613915375610666982698296108002120016712675695795403431202658140538104737181041 : Int) * 6763706488047368863285644779781155795362181087107543706347351318959425640127173306219760918629944330886040131044359926773292769218042722754768241 = (23570568369523517996875435435069183648607684805284648613915375610666982698296108002120016712675695795403431202658140538104737181041 : Int) * 6763706488047368863285644779781155795362181087107543706347351318959425640127173306219760918629944330886040131044359926773292769218042722754768241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082E0LogP5 * (q11EdgeS005G019082E0LogY ^ 2)) = q11EdgeS005G019082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E0LogY ^ 2) 5 q11EdgeS005G019082E0LogP5 q11EdgeS005G019082E0LogP6 q11EdgeS005G019082E0LogP5_exact hBridge19
def q11EdgeS005G019082E0LogPositive : QI := ⟨((137396780729 : Rat) / 1099511627776), ((137396780731 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G019082E0LogPositive_exact : logPos q11EdgeS005G019082E0LogArgument q11EdgeS005G019082E0LogK = q11EdgeS005G019082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G019082E0LogArgument q11EdgeS005G019082E0LogK q11EdgeS005G019082E0LogDown q11EdgeS005G019082E0LogUp q11EdgeS005G019082E0LogY q11EdgeS005G019082E0LogH0 q11EdgeS005G019082E0LogP6 q11EdgeS005G019082E0LogPositive
    q11EdgeS005G019082E0LogDown_exact q11EdgeS005G019082E0LogUp_exact q11EdgeS005G019082E0LogY_exact q11EdgeS005G019082E0LogH0_exact q11EdgeS005G019082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082E0LogDown = N3.frac (622931056541) (549755813888) := by simp only [q11EdgeS005G019082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082E0LogUp = N3.frac (1245862113083) (1099511627776) := by simp only [q11EdgeS005G019082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082E0LogY = N3.frac (73175242653) (1172686870429) := by simp only [q11EdgeS005G019082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G019082E0LogH0 = N3.frac (1896033399935936005730313999089278378162614987693521404953928407624281526283876775754640358832240826710190675637479475699692) (1893569967977286802754762483860365335244710883096783986963680223805576357473082295036264437939826990574464278255078566337385) := by simp only [q11EdgeS005G019082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082E0LogP6 = N3.frac (23570568369523517996875435435069183648607684805284648613915375610666982698296108002120016712675695795403431202658140538104737181041) (6763706488047368863285644779781155795362181087107543706347351318959425640127173306219760918629944330886040131044359926773292769218042722754768241) := by simp only [q11EdgeS005G019082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (622931056541 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G019082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1172686870429 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1172686870429 ≤ (73175242653 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G019082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1893569967977286802754762483860365335244710883096783986963680223805576357473082295036264437939826990574464278255078566337385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2220564639685626208077045833173430447620717418373684489587079295742879643203702243174445784790522405794473795350202320933704084593688165 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (73175242653 : Int) * (1896033399935936005730313999089278378162614987693521404953928407624281526283876775754640358832240826710190675637479475699692 : Int) * (2220564639685626208077045833173430447620717418373684489587079295742879643203702243174445784790522405794473795350202320933704084593688165 : Int) = (138742704118504711873995325361240766332715648017488037603553187513496695940607880427397075448296214214251526397670576095632179057362876 : Int) * 1172686870429 * 1893569967977286802754762483860365335244710883096783986963680223805576357473082295036264437939826990574464278255078566337385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogH0) = N3.frac (138742704118504711873995325361240766332715648017488037603553187513496695940607880427397075448296214214251526397670576095632179057362876) (2220564639685626208077045833173430447620717418373684489587079295742879643203702243174445784790522405794473795350202320933704084593688165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2220564639685626208077045833173430447620717418373684489587079295742879643203702243174445784790522405794473795350202320933704084593688165 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2220564639685626208077045833173430447620717418373684489587079295742879643203702243174445784790522405794473795350202320933704084593688165 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (138742704118504711873995325361240766332715648017488037603553187513496695940607880427397075448296214214251526397670576095632179057362876 : Int) * (2220564639685626208077045833173430447620717418373684489587079295742879643203702243174445784790522405794473795350202320933704084593688165 : Int) = (277485408237009423747990650722481532665431296034976075207106375026993391881215760854794150896592428428503052795341152191264358114725752 : Int) * 1 * 2220564639685626208077045833173430447620717418373684489587079295742879643203702243174445784790522405794473795350202320933704084593688165 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogH0)) = N3.frac (277485408237009423747990650722481532665431296034976075207106375026993391881215760854794150896592428428503052795341152191264358114725752) (2220564639685626208077045833173430447620717418373684489587079295742879643203702243174445784790522405794473795350202320933704084593688165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (6763706488047368863285644779781155795362181087107543706347351318959425640127173306219760918629944330886040131044359926773292769218042722754768241 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7931709793968591487394221935082944485171752491623718468753810801043914226752074866032960312184751539753240845918911489899232305713681466068107274175491245389 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (73175242653 : Int) * (23570568369523517996875435435069183648607684805284648613915375610666982698296108002120016712675695795403431202658140538104737181041 : Int) * (7931709793968591487394221935082944485171752491623718468753810801043914226752074866032960312184751539753240845918911489899232305713681466068107274175491245389 : Int) = (1724782059909009999411572483776222139329487221227245219059097722718194514123170392700627261378459420724257920283301052481590135951466366141773 : Int) * 1172686870429 * 6763706488047368863285644779781155795362181087107543706347351318959425640127173306219760918629944330886040131044359926773292769218042722754768241 := by decide +kernel
  have hBridge31 : (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogP6) = N3.frac (1724782059909009999411572483776222139329487221227245219059097722718194514123170392700627261378459420724257920283301052481590135951466366141773) (7931709793968591487394221935082944485171752491623718468753810801043914226752074866032960312184751539753240845918911489899232305713681466068107274175491245389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1172686870429 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (73175242653 : Int) * (73175242653 : Int) * (1375194496076562234644041 : Int) = (5354616137325430478409 : Int) * 1172686870429 * 1172686870429 := by decide +kernel
  have hBridge36 : (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) = N3.frac (5354616137325430478409) (1375194496076562234644041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G019082E0LogY ^ 2) = (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogY) := pow_two q11EdgeS005G019082E0LogY
  have hBridge38 : (q11EdgeS005G019082E0LogY ^ 2) = N3.frac (5354616137325430478409) (1375194496076562234644041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1375194496076562234644041 - (5354616137325430478409 : Int) * 1) * (1375194496076562234644041 : Int) = (1369839879939236804165632 : Int) * 1 * 1375194496076562234644041 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G019082E0LogY ^ 2)) = N3.frac (1369839879939236804165632) (1375194496076562234644041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7931709793968591487394221935082944485171752491623718468753810801043914226752074866032960312184751539753240845918911489899232305713681466068107274175491245389 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1375194496076562234644041 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (7900825972530578801384480450922283908029160085864815589924380331397509642506812604919225056206291262388786391756904845341217513247331925256479534043237449728 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1369839879939236804165632 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1724782059909009999411572483776222139329487221227245219059097722718194514123170392700627261378459420724257920283301052481590135951466366141773 : Int) * 1375194496076562234644041 * (7900825972530578801384480450922283908029160085864815589924380331397509642506812604919225056206291262388786391756904845341217513247331925256479534043237449728 : Int) = (1724782059909009999411572483776222139329487221227245219059097722718194514123170392700627261378459420724257920283301052481590135951466366141773 : Int) * 7931709793968591487394221935082944485171752491623718468753810801043914226752074866032960312184751539753240845918911489899232305713681466068107274175491245389 * (1369839879939236804165632 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogP6) / ((1 : Rat) - (q11EdgeS005G019082E0LogY ^ 2))) = N3.frac (1724782059909009999411572483776222139329487221227245219059097722718194514123170392700627261378459420724257920283301052481590135951466366141773) (7900825972530578801384480450922283908029160085864815589924380331397509642506812604919225056206291262388786391756904845341217513247331925256479534043237449728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (7900825972530578801384480450922283908029160085864815589924380331397509642506812604919225056206291262388786391756904845341217513247331925256479534043237449728 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3950412986265289400692240225461141954014580042932407794962190165698754821253406302459612528103145631194393195878452422670608756623665962628239767021618724864 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1724782059909009999411572483776222139329487221227245219059097722718194514123170392700627261378459420724257920283301052481590135951466366141773 : Int) * (3950412986265289400692240225461141954014580042932407794962190165698754821253406302459612528103145631194393195878452422670608756623665962628239767021618724864 : Int) = (1724782059909009999411572483776222139329487221227245219059097722718194514123170392700627261378459420724257920283301052481590135951466366141773 : Int) * 1 * 7900825972530578801384480450922283908029160085864815589924380331397509642506812604919225056206291262388786391756904845341217513247331925256479534043237449728 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogP6) / ((1 : Rat) - (q11EdgeS005G019082E0LogY ^ 2)))) = N3.frac (1724782059909009999411572483776222139329487221227245219059097722718194514123170392700627261378459420724257920283301052481590135951466366141773) (3950412986265289400692240225461141954014580042932407794962190165698754821253406302459612528103145631194393195878452422670608756623665962628239767021618724864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G019082E0LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G019082E0LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G019082E0LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G019082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1245862113083 : Int) * 549755813888 - (622931056541 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G019082E0LogUp - q11EdgeS005G019082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1245862113082 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (622931056541 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1245862113082 : Int) = (1 : Int) * 1099511627776 * (622931056541 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G019082E0LogUp - q11EdgeS005G019082E0LogDown) / q11EdgeS005G019082E0LogDown) = N3.frac (1) (1245862113082) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2220564639685626208077045833173430447620717418373684489587079295742879643203702243174445784790522405794473795350202320933704084593688165 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3950412986265289400692240225461141954014580042932407794962190165698754821253406302459612528103145631194393195878452422670608756623665962628239767021618724864 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((277485408237009423747990650722481532665431296034976075207106375026993391881215760854794150896592428428503052795341152191264358114725752 : Int) * 3950412986265289400692240225461141954014580042932407794962190165698754821253406302459612528103145631194393195878452422670608756623665962628239767021618724864 - (1724782059909009999411572483776222139329487221227245219059097722718194514123170392700627261378459420724257920283301052481590135951466366141773 : Int) * 2220564639685626208077045833173430447620717418373684489587079295742879643203702243174445784790522405794473795350202320933704084593688165) * (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 : Int) = (190055289152136886150872789178586301728013739751242437956173334623568980610099908720275944868324114727867996173818562460006421274738429783994652089566467295027 : Int) * 2220564639685626208077045833173430447620717418373684489587079295742879643203702243174445784790522405794473795350202320933704084593688165 * 3950412986265289400692240225461141954014580042932407794962190165698754821253406302459612528103145631194393195878452422670608756623665962628239767021618724864 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogP6) / ((1 : Rat) - (q11EdgeS005G019082E0LogY ^ 2))))) = N3.frac (190055289152136886150872789178586301728013739751242437956173334623568980610099908720275944868324114727867996173818562460006421274738429783994652089566467295027) (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G019082E0LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((190055289152136886150872789178586301728013739751242437956173334623568980610099908720275944868324114727867996173818562460006421274738429783994652089566467295027 : Int) * 1 + (0 : Int) * 1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640) * (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 : Int) = (190055289152136886150872789178586301728013739751242437956173334623568980610099908720275944868324114727867996173818562460006421274738429783994652089566467295027 : Int) * 1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogP6) / ((1 : Rat) - (q11EdgeS005G019082E0LogY ^ 2))))) + ((q11EdgeS005G019082E0LogK : Rat) * L2.lo)) = N3.frac (190055289152136886150872789178586301728013739751242437956173334623568980610099908720275944868324114727867996173818562460006421274738429783994652089566467295027) (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2220564639685626208077045833173430447620717418373684489587079295742879643203702243174445784790522405794473795350202320933704084593688165 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (3950412986265289400692240225461141954014580042932407794962190165698754821253406302459612528103145631194393195878452422670608756623665962628239767021618724864 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((277485408237009423747990650722481532665431296034976075207106375026993391881215760854794150896592428428503052795341152191264358114725752 : Int) * 3950412986265289400692240225461141954014580042932407794962190165698754821253406302459612528103145631194393195878452422670608756623665962628239767021618724864 + (1724782059909009999411572483776222139329487221227245219059097722718194514123170392700627261378459420724257920283301052481590135951466366141773 : Int) * 2220564639685626208077045833173430447620717418373684489587079295742879643203702243174445784790522405794473795350202320933704084593688165) * (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 : Int) = (190055289152138214233058919116285848638826247442289721661333679602387656115346401730051819709526494210859257587572520138605039416548840608399334718668396460237 : Int) * 2220564639685626208077045833173430447620717418373684489587079295742879643203702243174445784790522405794473795350202320933704084593688165 * 3950412986265289400692240225461141954014580042932407794962190165698754821253406302459612528103145631194393195878452422670608756623665962628239767021618724864 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogP6) / ((1 : Rat) - (q11EdgeS005G019082E0LogY ^ 2))))) = N3.frac (190055289152138214233058919116285848638826247442289721661333679602387656115346401730051819709526494210859257587572520138605039416548840608399334718668396460237) (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1245862113082 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((190055289152138214233058919116285848638826247442289721661333679602387656115346401730051819709526494210859257587572520138605039416548840608399334718668396460237 : Int) * 1245862113082 + (1 : Int) * 1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640) * (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 : Int) = (190055289153358982553840204016762188210253185767878409318802162724281922754626322381882098083997672946040102124358760887220478243479215677515687757605644695757 : Int) * 1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 * 1245862113082 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogP6) / ((1 : Rat) - (q11EdgeS005G019082E0LogY ^ 2))))) + ((q11EdgeS005G019082E0LogUp - q11EdgeS005G019082E0LogDown) / q11EdgeS005G019082E0LogDown)) = N3.frac (190055289153358982553840204016762188210253185767878409318802162724281922754626322381882098083997672946040102124358760887220478243479215677515687757605644695757) (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G019082E0LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((190055289153358982553840204016762188210253185767878409318802162724281922754626322381882098083997672946040102124358760887220478243479215677515687757605644695757 : Int) * 1 + (0 : Int) * 1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640) * (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 : Int) = (190055289153358982553840204016762188210253185767878409318802162724281922754626322381882098083997672946040102124358760887220478243479215677515687757605644695757 : Int) * 1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogP6) / ((1 : Rat) - (q11EdgeS005G019082E0LogY ^ 2))))) + ((q11EdgeS005G019082E0LogUp - q11EdgeS005G019082E0LogDown) / q11EdgeS005G019082E0LogDown)) + ((q11EdgeS005G019082E0LogK : Rat) * L2.hi)) = N3.frac (190055289153358982553840204016762188210253185767878409318802162724281922754626322381882098083997672946040102124358760887220478243479215677515687757605644695757) (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 : Nat) := by decide +kernel
  have hInt113 : (137396780729 : Int) * 1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 ≤ (190055289152136886150872789178586301728013739751242437956173334623568980610099908720275944868324114727867996173818562460006421274738429783994652089566467295027 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (190055289152136886150872789178586301728013739751242437956173334623568980610099908720275944868324114727867996173818562460006421274738429783994652089566467295027 : Int) * 1099511627776 < ((137396780729 : Int)+1) * 1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogP6) / ((1 : Rat) - (q11EdgeS005G019082E0LogY ^ 2))))) + ((q11EdgeS005G019082E0LogK : Rat) * L2.lo))) = N3.frac (137396780729) 1099511627776 := root129_rdn_cert (137396780729 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 : Nat) := by decide +kernel
  have hInt117 : ((137396780731 : Int)-1) * 1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 < (190055289153358982553840204016762188210253185767878409318802162724281922754626322381882098083997672946040102124358760887220478243479215677515687757605644695757 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (190055289153358982553840204016762188210253185767878409318802162724281922754626322381882098083997672946040102124358760887220478243479215677515687757605644695757 : Int) * 1099511627776 ≤ (137396780731 : Int) * 1520908999712136419266512486802539652295613316528977001060443213794020606182561426446950823319711068009841380413204182728184371300111395611872310303323209072640 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogP6) / ((1 : Rat) - (q11EdgeS005G019082E0LogY ^ 2))))) + ((q11EdgeS005G019082E0LogUp - q11EdgeS005G019082E0LogDown) / q11EdgeS005G019082E0LogDown)) + ((q11EdgeS005G019082E0LogK : Rat) * L2.hi))) = N3.frac (137396780731) 1099511627776 := root129_rup_cert (137396780731 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G019082E0LogPositive.lo = N3.frac (137396780729) (1099511627776) := by simp only [q11EdgeS005G019082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G019082E0LogPositive.hi = N3.frac (137396780731) (1099511627776) := by simp only [q11EdgeS005G019082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137396780729 : Int) * 1099511627776 = (137396780729 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogP6) / ((1 : Rat) - (q11EdgeS005G019082E0LogY ^ 2))))) + ((q11EdgeS005G019082E0LogK : Rat) * L2.lo))) = q11EdgeS005G019082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (137396780731 : Int) * 1099511627776 = (137396780731 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082E0LogY * q11EdgeS005G019082E0LogP6) / ((1 : Rat) - (q11EdgeS005G019082E0LogY ^ 2))))) + ((q11EdgeS005G019082E0LogUp - q11EdgeS005G019082E0LogDown) / q11EdgeS005G019082E0LogDown)) + ((q11EdgeS005G019082E0LogK : Rat) * L2.hi))) = q11EdgeS005G019082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G019082E0LogValue : QI := ⟨((137396780729 : Rat) / 1099511627776), ((137396780731 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G019082E0LogValue_exact : logI q11EdgeS005G019082E0LogArgument = q11EdgeS005G019082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G019082E0LogArgument q11EdgeS005G019082E0LogK q11EdgeS005G019082E0LogPositive q11EdgeS005G019082E0LogValue q11EdgeS005G019082E0LogK_exact q11EdgeS005G019082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082E0LogArgument = N3.frac (127938087093286809612202042410214951178641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 112909296235436908513360843341366025000000 < (127938087093286809612202042410214951178641 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G019082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082E0LogPositive.lo = N3.frac (137396780729) (1099511627776) := by simp only [q11EdgeS005G019082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G019082E0LogPositive.hi = N3.frac (137396780731) (1099511627776) := by simp only [q11EdgeS005G019082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G019082E0LogValue.lo = N3.frac (137396780729) (1099511627776) := by simp only [q11EdgeS005G019082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G019082E0LogValue.hi = N3.frac (137396780731) (1099511627776) := by simp only [q11EdgeS005G019082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137396780729 : Int) * 1099511627776 = (137396780729 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082E0LogPositive.lo = q11EdgeS005G019082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (137396780731 : Int) * 1099511627776 = (137396780731 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G019082E0LogPositive.hi = q11EdgeS005G019082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G019082E0AtanMagnitude : Rat := ((149264203220588489129 : Rat) / 325051203243750000000)
def q11EdgeS005G019082E0AtanReduced : Rat := ((149264203220588489129 : Rat) / 325051203243750000000)
def q11EdgeS005G019082E0AtanRatio : Rat := ((-26522796802573021742 : Rat) / 799366609708088489129)
def q11EdgeS005G019082E0AtanDown : Rat := ((-36481538173 : Rat) / 1099511627776)
def q11EdgeS005G019082E0AtanUp : Rat := ((-9120384543 : Rat) / 274877906944)
def q11EdgeS005G019082E0AtanIndex : Nat := 2
theorem q11EdgeS005G019082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G019082E0AtanArgument = q11EdgeS005G019082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G019082E0AtanArgument = N3.frac (149264203220588489129) (325051203243750000000) := by simp only [q11EdgeS005G019082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 325051203243750000000 ≤ (149264203220588489129 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G019082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082E0AtanMagnitude = N3.frac (149264203220588489129) (325051203243750000000) := by simp only [q11EdgeS005G019082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (149264203220588489129 : Int) * 325051203243750000000 = (149264203220588489129 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082E0AtanArgument = q11EdgeS005G019082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G019082E0AtanMagnitude = q11EdgeS005G019082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G019082E0AtanMagnitude = N3.frac (149264203220588489129) (325051203243750000000) := by simp only [q11EdgeS005G019082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (149264203220588489129 : Int) * 1 ≤ (1 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082E0AtanReduced = N3.frac (149264203220588489129) (325051203243750000000) := by simp only [q11EdgeS005G019082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (149264203220588489129 : Int) * 325051203243750000000 = (149264203220588489129 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082E0AtanMagnitude = q11EdgeS005G019082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082E0AtanIndex_exact : atIdx q11EdgeS005G019082E0AtanReduced = q11EdgeS005G019082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G019082E0AtanReduced = N3.frac (149264203220588489129) (325051203243750000000) := by simp only [q11EdgeS005G019082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 325051203243750000000 ≤ (149264203220588489129 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 325051203243750000000 ≤ (149264203220588489129 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (149264203220588489129 : Int) * 8 < (5 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G019082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G019082E0AtanIndex]
theorem q11EdgeS005G019082E0AtanRatio_exact : (q11EdgeS005G019082E0AtanReduced - (q11EdgeS005G019082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G019082E0AtanReduced * ((q11EdgeS005G019082E0AtanIndex : Rat) / 4)) = q11EdgeS005G019082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G019082E0AtanReduced = N3.frac (149264203220588489129) (325051203243750000000) := by simp only [q11EdgeS005G019082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G019082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G019082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G019082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G019082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((149264203220588489129 : Int) * 2 - (1 : Int) * 325051203243750000000) * (325051203243750000000 : Int) = (-13261398401286510871 : Int) * 325051203243750000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G019082E0AtanReduced - ((q11EdgeS005G019082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-13261398401286510871) (325051203243750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (650102406487500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (149264203220588489129 : Int) * (1 : Int) * (650102406487500000000 : Int) = (149264203220588489129 : Int) * 325051203243750000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082E0AtanReduced * ((q11EdgeS005G019082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (149264203220588489129) (650102406487500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (650102406487500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (650102406487500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 650102406487500000000 + (149264203220588489129 : Int) * 1) * (650102406487500000000 : Int) = (799366609708088489129 : Int) * 1 * 650102406487500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G019082E0AtanReduced * ((q11EdgeS005G019082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (799366609708088489129) (650102406487500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (650102406487500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (799366609708088489129 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (799366609708088489129 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-13261398401286510871 : Int) * 650102406487500000000 * (799366609708088489129 : Int) = (-26522796802573021742 : Int) * 325051203243750000000 * (799366609708088489129 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G019082E0AtanReduced - ((q11EdgeS005G019082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082E0AtanReduced * ((q11EdgeS005G019082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-26522796802573021742) (799366609708088489129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G019082E0AtanRatio = N3.frac (-26522796802573021742) (799366609708088489129) := by simp only [q11EdgeS005G019082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (799366609708088489129 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (799366609708088489129 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-26522796802573021742 : Int) * 799366609708088489129 = (-26522796802573021742 : Int) * 799366609708088489129 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G019082E0AtanReduced - ((q11EdgeS005G019082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082E0AtanReduced * ((q11EdgeS005G019082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G019082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G019082E0AtanDown_exact : rdn q11EdgeS005G019082E0AtanRatio = q11EdgeS005G019082E0AtanDown := by
  have hBridge1 : q11EdgeS005G019082E0AtanRatio = N3.frac (-26522796802573021742) (799366609708088489129) := by simp only [q11EdgeS005G019082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (799366609708088489129 : Nat) := by decide +kernel
  have hInt3 : (-36481538173 : Int) * 799366609708088489129 ≤ (-26522796802573021742 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-26522796802573021742 : Int) * 1099511627776 < ((-36481538173 : Int)+1) * 799366609708088489129 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G019082E0AtanRatio) = N3.frac (-36481538173) 1099511627776 := root129_rdn_cert (-36481538173 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082E0AtanDown = N3.frac (-36481538173) (1099511627776) := by simp only [q11EdgeS005G019082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-36481538173 : Int) * 1099511627776 = (-36481538173 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G019082E0AtanRatio) = q11EdgeS005G019082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G019082E0AtanUp_exact : rup q11EdgeS005G019082E0AtanRatio = q11EdgeS005G019082E0AtanUp := by
  have hBridge1 : q11EdgeS005G019082E0AtanRatio = N3.frac (-26522796802573021742) (799366609708088489129) := by simp only [q11EdgeS005G019082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (799366609708088489129 : Nat) := by decide +kernel
  have hInt3 : ((-36481538172 : Int)-1) * 799366609708088489129 < (-26522796802573021742 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-26522796802573021742 : Int) * 1099511627776 ≤ (-36481538172 : Int) * 799366609708088489129 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G019082E0AtanRatio) = N3.frac (-36481538172) 1099511627776 := root129_rup_cert (-36481538172 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082E0AtanUp = N3.frac (-9120384543) (274877906944) := by simp only [q11EdgeS005G019082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-36481538172 : Int) * 274877906944 = (-9120384543 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G019082E0AtanRatio) = q11EdgeS005G019082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G019082E0AtanH0 : Rat := ((8944214571367481105915801931444535946466902021631796748271629600523320152249432467189221909573603751142851401727310332752653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G019082E0AtanH1 : Rat := ((2465436716358058819560525566667867900535372068029340439173475482991561332726901859322049707429176603 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G019082E0AtanH2 : Rat := ((1223463006974496104020763828228683708245293979681645990189174851439283196413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G019082E0AtanH3 : Rat := ((144564883571443118975124998196762010260479204092399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G019082E0AtanH4 : Rat := ((13286205892113708416166575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G019082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082E0AtanP1 : Rat := ((1330902627468056177929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G019082E0AtanP2 : Rat := ((1771301803801375522797647624663503706729041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G019082E0AtanP3 : Rat := ((2357430224718158021750902883358488226782063343800026048887536089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G019082E0AtanP4 : Rat := ((3137510080150006626465284411989465815862459559311015974684265899740345247183392779681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G019082E0AtanP5 : Rat := ((4175720409379155349558777300786294551737777250951275992830698803227524226928956111165834698967264031860649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G019082E0AtanP6 : Rat := ((5557477264414705028683006657241263844444111392744671832982629124071219759742761269747931088313353716491573338267812853277415921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G019082E0AtanH6_exact : hsum (-q11EdgeS005G019082E0AtanDown ^ 2) 6 0 = q11EdgeS005G019082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G019082E0AtanDown = N3.frac (-36481538173) (1099511627776) := by simp only [q11EdgeS005G019082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36481538173 : Int) * (-36481538173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1330902627468056177929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E0AtanDown ^ 2) = (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) := pow_two q11EdgeS005G019082E0AtanDown
  have hBridge8 : (q11EdgeS005G019082E0AtanDown ^ 2) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082E0AtanDown ^ 2)) = N3.frac (-1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G019082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G019082E0AtanH5_exact : hsum (-q11EdgeS005G019082E0AtanDown ^ 2) 5 1 = q11EdgeS005G019082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G019082E0AtanDown = N3.frac (-36481538173) (1099511627776) := by simp only [q11EdgeS005G019082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36481538173 : Int) * (-36481538173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1330902627468056177929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E0AtanDown ^ 2) = (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) := pow_two q11EdgeS005G019082E0AtanDown
  have hBridge8 : (q11EdgeS005G019082E0AtanDown ^ 2) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082E0AtanDown ^ 2)) = N3.frac (-1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1330902627468056177929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082E0AtanDown ^ 2)) * q11EdgeS005G019082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082E0AtanDown ^ 2)) * q11EdgeS005G019082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082E0AtanDown ^ 2)) * q11EdgeS005G019082E0AtanH6)) = q11EdgeS005G019082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082E0AtanDown ^ 2) 5 0 q11EdgeS005G019082E0AtanH6 q11EdgeS005G019082E0AtanH5 q11EdgeS005G019082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aecbf8f946526780 : q11EdgeS005G019082E0AtanH4 = N3.frac (13286205892113708416166575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G019082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E0AtanH4_exact : hsum (-q11EdgeS005G019082E0AtanDown ^ 2) 4 2 = q11EdgeS005G019082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G019082E0AtanDown = N3.frac (-36481538173) (1099511627776) := by simp only [q11EdgeS005G019082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36481538173 : Int) * (-36481538173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1330902627468056177929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E0AtanDown ^ 2) = (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) := pow_two q11EdgeS005G019082E0AtanDown
  have hBridge8 : (q11EdgeS005G019082E0AtanDown ^ 2) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082E0AtanDown ^ 2)) = N3.frac (-1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082E0AtanH4 = N3.frac (13286205892113708416166575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aecbf8f946526780
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1330902627468056177929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1330902627468056177929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082E0AtanDown ^ 2)) * q11EdgeS005G019082E0AtanH5) = N3.frac (-1330902627468056177929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1330902627468056177929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286205892113708416166575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082E0AtanDown ^ 2)) * q11EdgeS005G019082E0AtanH5)) = N3.frac (13286205892113708416166575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286205892113708416166575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286205892113708416166575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082E0AtanDown ^ 2)) * q11EdgeS005G019082E0AtanH5)) = q11EdgeS005G019082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082E0AtanDown ^ 2) 4 1 q11EdgeS005G019082E0AtanH5 q11EdgeS005G019082E0AtanH4 q11EdgeS005G019082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6dd1a92dea72b5dc : q11EdgeS005G019082E0AtanH3 = N3.frac (144564883571443118975124998196762010260479204092399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G019082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E0AtanH3_exact : hsum (-q11EdgeS005G019082E0AtanDown ^ 2) 3 3 = q11EdgeS005G019082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G019082E0AtanDown = N3.frac (-36481538173) (1099511627776) := by simp only [q11EdgeS005G019082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36481538173 : Int) * (-36481538173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1330902627468056177929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E0AtanDown ^ 2) = (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) := pow_two q11EdgeS005G019082E0AtanDown
  have hBridge8 : (q11EdgeS005G019082E0AtanDown ^ 2) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082E0AtanDown ^ 2)) = N3.frac (-1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082E0AtanH3 = N3.frac (144564883571443118975124998196762010260479204092399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6dd1a92dea72b5dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082E0AtanH4 = N3.frac (13286205892113708416166575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aecbf8f946526780
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1330902627468056177929 : Int) * (13286205892113708416166575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-17682646330895703862828606021429812208302523175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082E0AtanDown ^ 2)) * q11EdgeS005G019082E0AtanH4) = N3.frac (-17682646330895703862828606021429812208302523175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-17682646330895703862828606021429812208302523175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144564883571443118975124998196762010260479204092399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082E0AtanDown ^ 2)) * q11EdgeS005G019082E0AtanH4)) = N3.frac (144564883571443118975124998196762010260479204092399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144564883571443118975124998196762010260479204092399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144564883571443118975124998196762010260479204092399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082E0AtanDown ^ 2)) * q11EdgeS005G019082E0AtanH4)) = q11EdgeS005G019082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082E0AtanDown ^ 2) 3 2 q11EdgeS005G019082E0AtanH4 q11EdgeS005G019082E0AtanH3 q11EdgeS005G019082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_05b7f7162c1d8404 : q11EdgeS005G019082E0AtanH2 = N3.frac (1223463006974496104020763828228683708245293979681645990189174851439283196413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G019082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E0AtanH2_exact : hsum (-q11EdgeS005G019082E0AtanDown ^ 2) 2 4 = q11EdgeS005G019082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G019082E0AtanDown = N3.frac (-36481538173) (1099511627776) := by simp only [q11EdgeS005G019082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36481538173 : Int) * (-36481538173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1330902627468056177929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E0AtanDown ^ 2) = (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) := pow_two q11EdgeS005G019082E0AtanDown
  have hBridge8 : (q11EdgeS005G019082E0AtanDown ^ 2) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082E0AtanDown ^ 2)) = N3.frac (-1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082E0AtanH2 = N3.frac (1223463006974496104020763828228683708245293979681645990189174851439283196413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_05b7f7162c1d8404
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082E0AtanH3 = N3.frac (144564883571443118975124998196762010260479204092399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6dd1a92dea72b5dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1330902627468056177929 : Int) * (144564883571443118975124998196762010260479204092399 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-192401783384847276092267957231764644630472170631589557819649211300461671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082E0AtanDown ^ 2)) * q11EdgeS005G019082E0AtanH3) = N3.frac (-192401783384847276092267957231764644630472170631589557819649211300461671) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-192401783384847276092267957231764644630472170631589557819649211300461671 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223463006974496104020763828228683708245293979681645990189174851439283196413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082E0AtanDown ^ 2)) * q11EdgeS005G019082E0AtanH3)) = N3.frac (1223463006974496104020763828228683708245293979681645990189174851439283196413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223463006974496104020763828228683708245293979681645990189174851439283196413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223463006974496104020763828228683708245293979681645990189174851439283196413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082E0AtanDown ^ 2)) * q11EdgeS005G019082E0AtanH3)) = q11EdgeS005G019082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082E0AtanDown ^ 2) 2 3 q11EdgeS005G019082E0AtanH3 q11EdgeS005G019082E0AtanH2 q11EdgeS005G019082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_df372cc89119167d : q11EdgeS005G019082E0AtanH1 = N3.frac (2465436716358058819560525566667867900535372068029340439173475482991561332726901859322049707429176603) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G019082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E0AtanH1_exact : hsum (-q11EdgeS005G019082E0AtanDown ^ 2) 1 5 = q11EdgeS005G019082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G019082E0AtanDown = N3.frac (-36481538173) (1099511627776) := by simp only [q11EdgeS005G019082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36481538173 : Int) * (-36481538173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1330902627468056177929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E0AtanDown ^ 2) = (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) := pow_two q11EdgeS005G019082E0AtanDown
  have hBridge8 : (q11EdgeS005G019082E0AtanDown ^ 2) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082E0AtanDown ^ 2)) = N3.frac (-1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082E0AtanH1 = N3.frac (2465436716358058819560525566667867900535372068029340439173475482991561332726901859322049707429176603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df372cc89119167d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082E0AtanH2 = N3.frac (1223463006974496104020763828228683708245293979681645990189174851439283196413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_05b7f7162c1d8404
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1330902627468056177929 : Int) * (1223463006974496104020763828228683708245293979681645990189174851439283196413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1628310130592325605724503957964791830751655292593510115357574043102450549737975954471502982568677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082E0AtanDown ^ 2)) * q11EdgeS005G019082E0AtanH2) = N3.frac (-1628310130592325605724503957964791830751655292593510115357574043102450549737975954471502982568677) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1628310130592325605724503957964791830751655292593510115357574043102450549737975954471502982568677 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465436716358058819560525566667867900535372068029340439173475482991561332726901859322049707429176603 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082E0AtanDown ^ 2)) * q11EdgeS005G019082E0AtanH2)) = N3.frac (2465436716358058819560525566667867900535372068029340439173475482991561332726901859322049707429176603) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465436716358058819560525566667867900535372068029340439173475482991561332726901859322049707429176603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465436716358058819560525566667867900535372068029340439173475482991561332726901859322049707429176603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082E0AtanDown ^ 2)) * q11EdgeS005G019082E0AtanH2)) = q11EdgeS005G019082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082E0AtanDown ^ 2) 1 4 q11EdgeS005G019082E0AtanH2 q11EdgeS005G019082E0AtanH1 q11EdgeS005G019082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3d1561b4d3a4d533 : q11EdgeS005G019082E0AtanH0 = N3.frac (8944214571367481105915801931444535946466902021631796748271629600523320152249432467189221909573603751142851401727310332752653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G019082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E0AtanH0_exact : hsum (-q11EdgeS005G019082E0AtanDown ^ 2) 0 6 = q11EdgeS005G019082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G019082E0AtanDown = N3.frac (-36481538173) (1099511627776) := by simp only [q11EdgeS005G019082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36481538173 : Int) * (-36481538173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1330902627468056177929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082E0AtanDown ^ 2) = (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) := pow_two q11EdgeS005G019082E0AtanDown
  have hBridge8 : (q11EdgeS005G019082E0AtanDown ^ 2) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082E0AtanDown ^ 2)) = N3.frac (-1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082E0AtanH0 = N3.frac (8944214571367481105915801931444535946466902021631796748271629600523320152249432467189221909573603751142851401727310332752653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d1561b4d3a4d533
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082E0AtanH1 = N3.frac (2465436716358058819560525566667867900535372068029340439173475482991561332726901859322049707429176603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df372cc89119167d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1330902627468056177929 : Int) * (2465436716358058819560525566667867900535372068029340439173475482991561332726901859322049707429176603 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3281256203657157241957999545900198085528550521462723686605069890023858038922272202499239542073834782553089158259731795187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082E0AtanDown ^ 2)) * q11EdgeS005G019082E0AtanH1) = N3.frac (-3281256203657157241957999545900198085528550521462723686605069890023858038922272202499239542073834782553089158259731795187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3281256203657157241957999545900198085528550521462723686605069890023858038922272202499239542073834782553089158259731795187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944214571367481105915801931444535946466902021631796748271629600523320152249432467189221909573603751142851401727310332752653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082E0AtanDown ^ 2)) * q11EdgeS005G019082E0AtanH1)) = N3.frac (8944214571367481105915801931444535946466902021631796748271629600523320152249432467189221909573603751142851401727310332752653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944214571367481105915801931444535946466902021631796748271629600523320152249432467189221909573603751142851401727310332752653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944214571367481105915801931444535946466902021631796748271629600523320152249432467189221909573603751142851401727310332752653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082E0AtanDown ^ 2)) * q11EdgeS005G019082E0AtanH1)) = q11EdgeS005G019082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082E0AtanDown ^ 2) 0 5 q11EdgeS005G019082E0AtanH1 q11EdgeS005G019082E0AtanH0 q11EdgeS005G019082E0AtanH1_exact hBridge33
theorem q11EdgeS005G019082E0AtanP0_exact : (q11EdgeS005G019082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G019082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G019082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ea2e322c06c7c063 : q11EdgeS005G019082E0AtanP1 = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G019082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E0AtanP1_exact : (q11EdgeS005G019082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G019082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G019082E0AtanP1 = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea2e322c06c7c063
  have hBridge2 : q11EdgeS005G019082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082E0AtanDown = N3.frac (-36481538173) (1099511627776) := by simp only [q11EdgeS005G019082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36481538173 : Int) * (-36481538173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1330902627468056177929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E0AtanDown ^ 2) = (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) := pow_two q11EdgeS005G019082E0AtanDown
  have hBridge10 : (q11EdgeS005G019082E0AtanDown ^ 2) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1330902627468056177929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1330902627468056177929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082E0AtanP0 * (q11EdgeS005G019082E0AtanDown ^ 2)) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1330902627468056177929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1330902627468056177929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082E0AtanP0 * (q11EdgeS005G019082E0AtanDown ^ 2)) = q11EdgeS005G019082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E0AtanDown ^ 2) 0 q11EdgeS005G019082E0AtanP0 q11EdgeS005G019082E0AtanP1 q11EdgeS005G019082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_210e26f6c31f510e : q11EdgeS005G019082E0AtanP2 = N3.frac (1771301803801375522797647624663503706729041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G019082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E0AtanP2_exact : (q11EdgeS005G019082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G019082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G019082E0AtanP2 = N3.frac (1771301803801375522797647624663503706729041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_210e26f6c31f510e
  have hBridge2 : q11EdgeS005G019082E0AtanP1 = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea2e322c06c7c063
  have hBridge3 : q11EdgeS005G019082E0AtanDown = N3.frac (-36481538173) (1099511627776) := by simp only [q11EdgeS005G019082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36481538173 : Int) * (-36481538173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1330902627468056177929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E0AtanDown ^ 2) = (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) := pow_two q11EdgeS005G019082E0AtanDown
  have hBridge10 : (q11EdgeS005G019082E0AtanDown ^ 2) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1330902627468056177929 : Int) * (1330902627468056177929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1771301803801375522797647624663503706729041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082E0AtanP1 * (q11EdgeS005G019082E0AtanDown ^ 2)) = N3.frac (1771301803801375522797647624663503706729041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1771301803801375522797647624663503706729041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1771301803801375522797647624663503706729041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082E0AtanP1 * (q11EdgeS005G019082E0AtanDown ^ 2)) = q11EdgeS005G019082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E0AtanDown ^ 2) 1 q11EdgeS005G019082E0AtanP1 q11EdgeS005G019082E0AtanP2 q11EdgeS005G019082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_05e4957f0518fa5c : q11EdgeS005G019082E0AtanP3 = N3.frac (2357430224718158021750902883358488226782063343800026048887536089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G019082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E0AtanP3_exact : (q11EdgeS005G019082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G019082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G019082E0AtanP3 = N3.frac (2357430224718158021750902883358488226782063343800026048887536089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_05e4957f0518fa5c
  have hBridge2 : q11EdgeS005G019082E0AtanP2 = N3.frac (1771301803801375522797647624663503706729041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_210e26f6c31f510e
  have hBridge3 : q11EdgeS005G019082E0AtanDown = N3.frac (-36481538173) (1099511627776) := by simp only [q11EdgeS005G019082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36481538173 : Int) * (-36481538173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1330902627468056177929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E0AtanDown ^ 2) = (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) := pow_two q11EdgeS005G019082E0AtanDown
  have hBridge10 : (q11EdgeS005G019082E0AtanDown ^ 2) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1771301803801375522797647624663503706729041 : Int) * (1330902627468056177929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2357430224718158021750902883358488226782063343800026048887536089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082E0AtanP2 * (q11EdgeS005G019082E0AtanDown ^ 2)) = N3.frac (2357430224718158021750902883358488226782063343800026048887536089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2357430224718158021750902883358488226782063343800026048887536089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2357430224718158021750902883358488226782063343800026048887536089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082E0AtanP2 * (q11EdgeS005G019082E0AtanDown ^ 2)) = q11EdgeS005G019082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E0AtanDown ^ 2) 2 q11EdgeS005G019082E0AtanP2 q11EdgeS005G019082E0AtanP3 q11EdgeS005G019082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_59da85d4c7c9b97b : q11EdgeS005G019082E0AtanP4 = N3.frac (3137510080150006626465284411989465815862459559311015974684265899740345247183392779681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G019082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E0AtanP4_exact : (q11EdgeS005G019082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G019082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G019082E0AtanP4 = N3.frac (3137510080150006626465284411989465815862459559311015974684265899740345247183392779681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59da85d4c7c9b97b
  have hBridge2 : q11EdgeS005G019082E0AtanP3 = N3.frac (2357430224718158021750902883358488226782063343800026048887536089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_05e4957f0518fa5c
  have hBridge3 : q11EdgeS005G019082E0AtanDown = N3.frac (-36481538173) (1099511627776) := by simp only [q11EdgeS005G019082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36481538173 : Int) * (-36481538173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1330902627468056177929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E0AtanDown ^ 2) = (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) := pow_two q11EdgeS005G019082E0AtanDown
  have hBridge10 : (q11EdgeS005G019082E0AtanDown ^ 2) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2357430224718158021750902883358488226782063343800026048887536089 : Int) * (1330902627468056177929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3137510080150006626465284411989465815862459559311015974684265899740345247183392779681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082E0AtanP3 * (q11EdgeS005G019082E0AtanDown ^ 2)) = N3.frac (3137510080150006626465284411989465815862459559311015974684265899740345247183392779681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3137510080150006626465284411989465815862459559311015974684265899740345247183392779681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3137510080150006626465284411989465815862459559311015974684265899740345247183392779681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082E0AtanP3 * (q11EdgeS005G019082E0AtanDown ^ 2)) = q11EdgeS005G019082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E0AtanDown ^ 2) 3 q11EdgeS005G019082E0AtanP3 q11EdgeS005G019082E0AtanP4 q11EdgeS005G019082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_26e7dcbc00f845e4 : q11EdgeS005G019082E0AtanP5 = N3.frac (4175720409379155349558777300786294551737777250951275992830698803227524226928956111165834698967264031860649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G019082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E0AtanP5_exact : (q11EdgeS005G019082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G019082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G019082E0AtanP5 = N3.frac (4175720409379155349558777300786294551737777250951275992830698803227524226928956111165834698967264031860649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_26e7dcbc00f845e4
  have hBridge2 : q11EdgeS005G019082E0AtanP4 = N3.frac (3137510080150006626465284411989465815862459559311015974684265899740345247183392779681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59da85d4c7c9b97b
  have hBridge3 : q11EdgeS005G019082E0AtanDown = N3.frac (-36481538173) (1099511627776) := by simp only [q11EdgeS005G019082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36481538173 : Int) * (-36481538173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1330902627468056177929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E0AtanDown ^ 2) = (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) := pow_two q11EdgeS005G019082E0AtanDown
  have hBridge10 : (q11EdgeS005G019082E0AtanDown ^ 2) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3137510080150006626465284411989465815862459559311015974684265899740345247183392779681 : Int) * (1330902627468056177929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4175720409379155349558777300786294551737777250951275992830698803227524226928956111165834698967264031860649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082E0AtanP4 * (q11EdgeS005G019082E0AtanDown ^ 2)) = N3.frac (4175720409379155349558777300786294551737777250951275992830698803227524226928956111165834698967264031860649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4175720409379155349558777300786294551737777250951275992830698803227524226928956111165834698967264031860649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4175720409379155349558777300786294551737777250951275992830698803227524226928956111165834698967264031860649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082E0AtanP4 * (q11EdgeS005G019082E0AtanDown ^ 2)) = q11EdgeS005G019082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E0AtanDown ^ 2) 4 q11EdgeS005G019082E0AtanP4 q11EdgeS005G019082E0AtanP5 q11EdgeS005G019082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fe72cac93b4d47e9 : q11EdgeS005G019082E0AtanP6 = N3.frac (5557477264414705028683006657241263844444111392744671832982629124071219759742761269747931088313353716491573338267812853277415921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G019082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E0AtanP6_exact : (q11EdgeS005G019082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G019082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G019082E0AtanP6 = N3.frac (5557477264414705028683006657241263844444111392744671832982629124071219759742761269747931088313353716491573338267812853277415921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fe72cac93b4d47e9
  have hBridge2 : q11EdgeS005G019082E0AtanP5 = N3.frac (4175720409379155349558777300786294551737777250951275992830698803227524226928956111165834698967264031860649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_26e7dcbc00f845e4
  have hBridge3 : q11EdgeS005G019082E0AtanDown = N3.frac (-36481538173) (1099511627776) := by simp only [q11EdgeS005G019082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36481538173 : Int) * (-36481538173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1330902627468056177929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082E0AtanDown ^ 2) = (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanDown) := pow_two q11EdgeS005G019082E0AtanDown
  have hBridge10 : (q11EdgeS005G019082E0AtanDown ^ 2) = N3.frac (1330902627468056177929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4175720409379155349558777300786294551737777250951275992830698803227524226928956111165834698967264031860649 : Int) * (1330902627468056177929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5557477264414705028683006657241263844444111392744671832982629124071219759742761269747931088313353716491573338267812853277415921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082E0AtanP5 * (q11EdgeS005G019082E0AtanDown ^ 2)) = N3.frac (5557477264414705028683006657241263844444111392744671832982629124071219759742761269747931088313353716491573338267812853277415921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5557477264414705028683006657241263844444111392744671832982629124071219759742761269747931088313353716491573338267812853277415921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5557477264414705028683006657241263844444111392744671832982629124071219759742761269747931088313353716491573338267812853277415921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082E0AtanP5 * (q11EdgeS005G019082E0AtanDown ^ 2)) = q11EdgeS005G019082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082E0AtanDown ^ 2) 5 q11EdgeS005G019082E0AtanP5 q11EdgeS005G019082E0AtanP6 q11EdgeS005G019082E0AtanP5_exact hBridge19
def q11EdgeS005G019082E0AtanSeries : QI := ⟨((-5128122086873814806617795154854697533153201417331623616757408724606512801284396669966677501222415488859299836366510981603890634601706870750714202693446154368917 : Rat) / (45045 * 2 ^ 520)), ((-5128122086733195641763786224348553481212579461821035177304926693801473016867088102680100263992505183362250610789102636280224319329556860499104189112161308723307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G019082E0AtanShifted : QI := ⟨((6347422595259664027462592987439336007402346120589518909302107114517340998552630057994952785890038064621034967204260537006933641320102466631847538690288764899685798730501475963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1269484519054614903213782889934126427502165349458516176540223991097905558194801741170258326678320113189919341903609331589965190320093961303449873749791923202331696690531345281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G019082E0AtanPositive : QI := ⟨((6347422595259664027462592987439336007402346120589518909302107114517340998552630057994952785890038064621034967204260537006933641320102466631847538690288764899685798730501475963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1269484519054614903213782889934126427502165349458516176540223991097905558194801741170258326678320113189919341903609331589965190320093961303449873749791923202331696690531345281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G019082E0AtanValue : QI := ⟨((118329444437 : Rat) / 274877906944), ((236658888875 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_55b1e8ba84f8b910 : q11EdgeS005G019082E0AtanSeries.lo = N3.frac (-5128122086873814806617795154854697533153201417331623616757408724606512801284396669966677501222415488859299836366510981603890634601706870750714202693446154368917) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4643186743697498 : q11EdgeS005G019082E0AtanSeries.hi = N3.frac (-5128122086733195641763786224348553481212579461821035177304926693801473016867088102680100263992505183362250610789102636280224319329556860499104189112161308723307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E0AtanSeries_exact : atser q11EdgeS005G019082E0AtanRatio = q11EdgeS005G019082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G019082E0AtanRatio q11EdgeS005G019082E0AtanDown q11EdgeS005G019082E0AtanUp q11EdgeS005G019082E0AtanH0 q11EdgeS005G019082E0AtanP6 q11EdgeS005G019082E0AtanSeries
    q11EdgeS005G019082E0AtanDown_exact q11EdgeS005G019082E0AtanUp_exact q11EdgeS005G019082E0AtanH0_exact q11EdgeS005G019082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082E0AtanDown = N3.frac (-36481538173) (1099511627776) := by simp only [q11EdgeS005G019082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082E0AtanUp = N3.frac (-9120384543) (274877906944) := by simp only [q11EdgeS005G019082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082E0AtanH0 = N3.frac (8944214571367481105915801931444535946466902021631796748271629600523320152249432467189221909573603751142851401727310332752653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d1561b4d3a4d533
  have hBridge7 : q11EdgeS005G019082E0AtanP6 = N3.frac (5557477264414705028683006657241263844444111392744671832982629124071219759742761269747931088313353716491573338267812853277415921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fe72cac93b4d47e9
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-36481538173 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-36481538173 : Int) * (8944214571367481105915801931444535946466902021631796748271629600523320152249432467189221909573603751142851401727310332752653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-326298705312845594776323584285900967163302970583211264822648727044408244910987842369349169108277379400493925788181430040933242586522969 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanH0) = N3.frac (-326298705312845594776323584285900967163302970583211264822648727044408244910987842369349169108277379400493925788181430040933242586522969) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G019082E0AtanDown) = N3.frac (36481538173) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-36481538173) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (36481538173 : Int) * (5557477264414705028683006657241263844444111392744671832982629124071219759742761269747931088313353716491573338267812853277415921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (202745318967324676006434167282560293811852583739478940717313664835705756835727433922735098086077047793838752372846256304060097080759452333 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G019082E0AtanDown) * q11EdgeS005G019082E0AtanP6) = N3.frac (202745318967324676006434167282560293811852583739478940717313664835705756835727433922735098086077047793838752372846256304060097080759452333) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (202745318967324676006434167282560293811852583739478940717313664835705756835727433922735098086077047793838752372846256304060097080759452333 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (202745318967324676006434167282560293811852583739478940717313664835705756835727433922735098086077047793838752372846256304060097080759452333 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G019082E0AtanDown) * q11EdgeS005G019082E0AtanP6) / (13 : Rat)) = N3.frac (202745318967324676006434167282560293811852583739478940717313664835705756835727433922735098086077047793838752372846256304060097080759452333) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-326298705312845594776323584285900967163302970583211264822648727044408244910987842369349169108277379400493925788181430040933242586522969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (202745318967324676006434167282560293811852583739478940717313664835705756835727433922735098086077047793838752372846256304060097080759452333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5128122086873814806617795154854697533153201417331623616757408724606512801284396669966677501222415488859299836366510981603890634601706870750714202693446154368917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanH0) - (((-q11EdgeS005G019082E0AtanDown) * q11EdgeS005G019082E0AtanP6) / (13 : Rat))) = N3.frac (-5128122086873814806617795154854697533153201417331623616757408724606512801284396669966677501222415488859299836366510981603890634601706870750714202693446154368917) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-326298705312845594776323584285900967163302970583211264822648727044408244910987842369349169108277379400493925788181430040933242586522969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (202745318967324676006434167282560293811852583739478940717313664835705756835727433922735098086077047793838752372846256304060097080759452333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5128122086873814805212770094411137528428612638063480780641270319291923742113412972655236606350824371774745606629997040392588080657882314563577729923783149701227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanH0) + (((-q11EdgeS005G019082E0AtanDown) * q11EdgeS005G019082E0AtanP6) / (13 : Rat))) = N3.frac (-5128122086873814805212770094411137528428612638063480780641270319291923742113412972655236606350824371774745606629997040392588080657882314563577729923783149701227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-9120384543 : Int) * 1099511627776 - (-36481538173 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G019082E0AtanUp - q11EdgeS005G019082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-5128122086873814805212770094411137528428612638063480780641270319291923742113412972655236606350824371774745606629997040392588080657882314563577729923783149701227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5128122086733195641763786224348553481212579461821035177304926693801473016867088102680100263992505183362250610789102636280224319329556860499104189112161308723307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanH0) + (((-q11EdgeS005G019082E0AtanDown) * q11EdgeS005G019082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G019082E0AtanUp - q11EdgeS005G019082E0AtanDown)) = N3.frac (-5128122086733195641763786224348553481212579461821035177304926693801473016867088102680100263992505183362250610789102636280224319329556860499104189112161308723307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G019082E0AtanSeries.lo = N3.frac (-5128122086873814806617795154854697533153201417331623616757408724606512801284396669966677501222415488859299836366510981603890634601706870750714202693446154368917) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55b1e8ba84f8b910
  have hBridge53 : q11EdgeS005G019082E0AtanSeries.hi = N3.frac (-5128122086733195641763786224348553481212579461821035177304926693801473016867088102680100263992505183362250610789102636280224319329556860499104189112161308723307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4643186743697498
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-5128122086873814806617795154854697533153201417331623616757408724606512801284396669966677501222415488859299836366510981603890634601706870750714202693446154368917 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-5128122086873814806617795154854697533153201417331623616757408724606512801284396669966677501222415488859299836366510981603890634601706870750714202693446154368917 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanH0) - (((-q11EdgeS005G019082E0AtanDown) * q11EdgeS005G019082E0AtanP6) / (13 : Rat))) = q11EdgeS005G019082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-5128122086733195641763786224348553481212579461821035177304926693801473016867088102680100263992505183362250610789102636280224319329556860499104189112161308723307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-5128122086733195641763786224348553481212579461821035177304926693801473016867088102680100263992505183362250610789102636280224319329556860499104189112161308723307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G019082E0AtanDown * q11EdgeS005G019082E0AtanH0) + (((-q11EdgeS005G019082E0AtanDown) * q11EdgeS005G019082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G019082E0AtanUp - q11EdgeS005G019082E0AtanDown)) = q11EdgeS005G019082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f45f817ee7164b94 : q11EdgeS005G019082E0AtanShifted.lo = N3.frac (6347422595259664027462592987439336007402346120589518909302107114517340998552630057994952785890038064621034967204260537006933641320102466631847538690288764899685798730501475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0929f9bbd4bce17c : q11EdgeS005G019082E0AtanShifted.hi = N3.frac (1269484519054614903213782889934126427502165349458516176540223991097905558194801741170258326678320113189919341903609331589965190320093961303449873749791923202331696690531345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E0AtanShifted_exact : atanS q11EdgeS005G019082E0AtanReduced = q11EdgeS005G019082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G019082E0AtanReduced q11EdgeS005G019082E0AtanRatio q11EdgeS005G019082E0AtanIndex q11EdgeS005G019082E0AtanSeries q11EdgeS005G019082E0AtanShifted
    q11EdgeS005G019082E0AtanIndex_exact q11EdgeS005G019082E0AtanRatio_exact q11EdgeS005G019082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082E0AtanSeries.lo = N3.frac (-5128122086873814806617795154854697533153201417331623616757408724606512801284396669966677501222415488859299836366510981603890634601706870750714202693446154368917) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55b1e8ba84f8b910
  have hBridge9 : q11EdgeS005G019082E0AtanSeries.hi = N3.frac (-5128122086733195641763786224348553481212579461821035177304926693801473016867088102680100263992505183362250610789102636280224319329556860499104189112161308723307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4643186743697498
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-5128122086873814806617795154854697533153201417331623616757408724606512801284396669966677501222415488859299836366510981603890634601706870750714202693446154368917 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6347422595259664027462592987439336007402346120589518909302107114517340998552630057994952785890038064621034967204260537006933641320102466631847538690288764899685798730501475963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G019082E0AtanSeries.lo) = N3.frac (6347422595259664027462592987439336007402346120589518909302107114517340998552630057994952785890038064621034967204260537006933641320102466631847538690288764899685798730501475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-5128122086733195641763786224348553481212579461821035177304926693801473016867088102680100263992505183362250610789102636280224319329556860499104189112161308723307 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1269484519054614903213782889934126427502165349458516176540223991097905558194801741170258326678320113189919341903609331589965190320093961303449873749791923202331696690531345281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G019082E0AtanSeries.hi) = N3.frac (1269484519054614903213782889934126427502165349458516176540223991097905558194801741170258326678320113189919341903609331589965190320093961303449873749791923202331696690531345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G019082E0AtanShifted.lo = N3.frac (6347422595259664027462592987439336007402346120589518909302107114517340998552630057994952785890038064621034967204260537006933641320102466631847538690288764899685798730501475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f45f817ee7164b94
  have hBridge21 : q11EdgeS005G019082E0AtanShifted.hi = N3.frac (1269484519054614903213782889934126427502165349458516176540223991097905558194801741170258326678320113189919341903609331589965190320093961303449873749791923202331696690531345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0929f9bbd4bce17c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6347422595259664027462592987439336007402346120589518909302107114517340998552630057994952785890038064621034967204260537006933641320102466631847538690288764899685798730501475963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6347422595259664027462592987439336007402346120589518909302107114517340998552630057994952785890038064621034967204260537006933641320102466631847538690288764899685798730501475963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G019082E0AtanSeries.lo) = q11EdgeS005G019082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1269484519054614903213782889934126427502165349458516176540223991097905558194801741170258326678320113189919341903609331589965190320093961303449873749791923202331696690531345281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1269484519054614903213782889934126427502165349458516176540223991097905558194801741170258326678320113189919341903609331589965190320093961303449873749791923202331696690531345281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G019082E0AtanSeries.hi) = q11EdgeS005G019082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G019082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8fa16234ad0a1bef : q11EdgeS005G019082E0AtanPositive.lo = N3.frac (6347422595259664027462592987439336007402346120589518909302107114517340998552630057994952785890038064621034967204260537006933641320102466631847538690288764899685798730501475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_296b7a54bf4736e8 : q11EdgeS005G019082E0AtanPositive.hi = N3.frac (1269484519054614903213782889934126427502165349458516176540223991097905558194801741170258326678320113189919341903609331589965190320093961303449873749791923202331696690531345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082E0AtanPositive_exact : atanP q11EdgeS005G019082E0AtanMagnitude = q11EdgeS005G019082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G019082E0AtanMagnitude q11EdgeS005G019082E0AtanReduced q11EdgeS005G019082E0AtanShifted q11EdgeS005G019082E0AtanPositive
    q11EdgeS005G019082E0AtanReduced_exact q11EdgeS005G019082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082E0AtanMagnitude = N3.frac (149264203220588489129) (325051203243750000000) := by simp only [q11EdgeS005G019082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (149264203220588489129 : Int) * 1 ≤ (1 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082E0AtanShifted.lo = N3.frac (6347422595259664027462592987439336007402346120589518909302107114517340998552630057994952785890038064621034967204260537006933641320102466631847538690288764899685798730501475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f45f817ee7164b94
  have hBridge10 : q11EdgeS005G019082E0AtanShifted.hi = N3.frac (1269484519054614903213782889934126427502165349458516176540223991097905558194801741170258326678320113189919341903609331589965190320093961303449873749791923202331696690531345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0929f9bbd4bce17c
  have hBridge11 : q11EdgeS005G019082E0AtanPositive.lo = N3.frac (6347422595259664027462592987439336007402346120589518909302107114517340998552630057994952785890038064621034967204260537006933641320102466631847538690288764899685798730501475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fa16234ad0a1bef
  have hBridge12 : q11EdgeS005G019082E0AtanPositive.hi = N3.frac (1269484519054614903213782889934126427502165349458516176540223991097905558194801741170258326678320113189919341903609331589965190320093961303449873749791923202331696690531345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_296b7a54bf4736e8
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (6347422595259664027462592987439336007402346120589518909302107114517340998552630057994952785890038064621034967204260537006933641320102466631847538690288764899685798730501475963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6347422595259664027462592987439336007402346120589518909302107114517340998552630057994952785890038064621034967204260537006933641320102466631847538690288764899685798730501475963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G019082E0AtanShifted.lo = q11EdgeS005G019082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1269484519054614903213782889934126427502165349458516176540223991097905558194801741170258326678320113189919341903609331589965190320093961303449873749791923202331696690531345281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1269484519054614903213782889934126427502165349458516176540223991097905558194801741170258326678320113189919341903609331589965190320093961303449873749791923202331696690531345281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G019082E0AtanShifted.hi = q11EdgeS005G019082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G019082E0AtanValue_exact : atanI q11EdgeS005G019082E0AtanArgument = q11EdgeS005G019082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G019082E0AtanArgument q11EdgeS005G019082E0AtanMagnitude q11EdgeS005G019082E0AtanPositive q11EdgeS005G019082E0AtanValue
    q11EdgeS005G019082E0AtanMagnitude_exact q11EdgeS005G019082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082E0AtanArgument = N3.frac (149264203220588489129) (325051203243750000000) := by simp only [q11EdgeS005G019082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 325051203243750000000 ≤ (149264203220588489129 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G019082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082E0AtanPositive.lo = N3.frac (6347422595259664027462592987439336007402346120589518909302107114517340998552630057994952785890038064621034967204260537006933641320102466631847538690288764899685798730501475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fa16234ad0a1bef
  have hBridge10 : q11EdgeS005G019082E0AtanPositive.hi = N3.frac (1269484519054614903213782889934126427502165349458516176540223991097905558194801741170258326678320113189919341903609331589965190320093961303449873749791923202331696690531345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_296b7a54bf4736e8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (473317777748 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (6347422595259664027462592987439336007402346120589518909302107114517340998552630057994952785890038064621034967204260537006933641320102466631847538690288764899685798730501475963 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1482909379418352066563971802762367572534296844221423669576591032885662561714445935473553456289198376910477348952864185018691145719095900225644434331466297124392176848667148288 rfl
  have hInt13 : (6347422595259664027462592987439336007402346120589518909302107114517340998552630057994952785890038064621034967204260537006933641320102466631847538690288764899685798730501475963 : Int) * 1099511627776 < ((473317777748 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13262078613849818986910441186597552808625567252179561674650894934703372124190410596998136674592836898975691719699730154842327986391844852783073918194877894875607823151332851711 rfl
  have hBridge14 : (rdn q11EdgeS005G019082E0AtanPositive.lo) = N3.frac (473317777748) 1099511627776 := root129_rdn_cert (473317777748 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((473317777750 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (1269484519054614903213782889934126427502165349458516176540223991097905558194801741170258326678320113189919341903609331589965190320093961303449873749791923202331696690531345281 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 296581908591638718909294367853492903963743064635171730840886308570977096476521723853735972915249398674788536747319571799524965246674122975087834186709665286031576263406125055 rfl
  have hInt17 : (1269484519054614903213782889934126427502165349458516176540223991097905558194801741170258326678320113189919341903609331589965190320093961303449873749791923202331696690531345281 : Int) * 1099511627776 ≤ (473317777750 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2652415690061995491785588230018491172268229754645025338004610884946829840704449582640602053261157656502445276983199296172678861175514027626655836318559173113968423736593874944 rfl
  have hBridge18 : (rup q11EdgeS005G019082E0AtanPositive.hi) = N3.frac (473317777750) 1099511627776 := root129_rup_cert (473317777750 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G019082E0AtanValue.lo = N3.frac (118329444437) (274877906944) := by simp only [q11EdgeS005G019082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G019082E0AtanValue.hi = N3.frac (236658888875) (549755813888) := by simp only [q11EdgeS005G019082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (473317777748 : Int) * 274877906944 = (118329444437 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G019082E0AtanPositive.lo) = q11EdgeS005G019082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (473317777750 : Int) * 549755813888 = (236658888875 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G019082E0AtanPositive.hi) = q11EdgeS005G019082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G019082E0 : EV := ⟨⟨((-8186555 : Rat) / 274877906944), ((-32746217 : Rat) / 1099511627776)⟩, ⟨((137396780729 : Rat) / 2199023255552), ((137396780731 : Rat) / 2199023255552)⟩, ⟨((118329444437 : Rat) / 274877906944), ((236658888875 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G019082E0AtU_exact : edge q11EdgeS005G019082E0U q11EdgeS005G019082Y = q11EdgeS005G019082E0 := by
  refine q11Edge082_exact q11EdgeS005G019082E0U q11EdgeS005G019082Y q11EdgeS005G019082E0LogArgument q11EdgeS005G019082E0AtanArgument q11EdgeS005G019082E0LogValue q11EdgeS005G019082E0AtanValue q11EdgeS005G019082E0
    q11EdgeS005G019082E0LogArgument_exact q11EdgeS005G019082E0AtanArgument_exact q11EdgeS005G019082E0LogValue_exact q11EdgeS005G019082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082E0U = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 336019785482100605000 ≤ (149264203220588489129 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G019082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (67203957096420121 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 67203957096420121 ≤ (65010240648750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G019082E0LogValue.lo = N3.frac (137396780729) (1099511627776) := by simp only [q11EdgeS005G019082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G019082E0LogValue.hi = N3.frac (137396780731) (1099511627776) := by simp only [q11EdgeS005G019082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (137396780729 : Int) * (2199023255552 : Int) = (137396780729 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E0LogValue.lo) = N3.frac (137396780729) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (137396780731 : Int) * (2199023255552 : Int) = (137396780731 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E0LogValue.hi) = N3.frac (137396780731) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G019082E0AtanValue.lo = N3.frac (118329444437) (274877906944) := by simp only [q11EdgeS005G019082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G019082E0AtanValue.hi = N3.frac (236658888875) (549755813888) := by simp only [q11EdgeS005G019082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((137396780729 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2061626474823 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E0LogValue.lo) - (1 : Rat)) = N3.frac (-2061626474823) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (149264203220588489129 : Int) * (-2061626474823 : Int) * (738915322600733538230688808960000 : Int) = (-307727033102925730298551927699167 : Int) * 336019785482100605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E0LogValue.lo) - (1 : Rat))) = N3.frac (-307727033102925730298551927699167) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1154555191563646153485451264 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (65010240648750000 : Int) * (118329444437 : Int) * (1154555191563646153485451264 : Int) = (480789103667641372406484375 : Int) * 67203957096420121 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G019082Y * q11EdgeS005G019082E0AtanValue.lo) = N3.frac (480789103667641372406484375) (1154555191563646153485451264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1154555191563646153485451264 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-307727033102925730298551927699167 : Int) * 1154555191563646153485451264 + (480789103667641372406484375 : Int) * 738915322600733538230688808960000) * (738915322600733538230688808960000 : Int) = (-22006755635251958401927699167 : Int) * 738915322600733538230688808960000 * 1154555191563646153485451264 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082E0AtanValue.lo)) = N3.frac (-22006755635251958401927699167) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((137396780731 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2061626474821 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E0LogValue.hi) - (1 : Rat)) = N3.frac (-2061626474821) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (149264203220588489129 : Int) * (-2061626474821 : Int) * (738915322600733538230688808960000 : Int) = (-307727033102627201892110750720909 : Int) * 336019785482100605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E0LogValue.hi) - (1 : Rat))) = N3.frac (-307727033102627201892110750720909) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (65010240648750000 : Int) * (236658888875 : Int) * (2309110383127292306970902528 : Int) = (961578207339345884853515625 : Int) * 67203957096420121 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G019082Y * q11EdgeS005G019082E0AtanValue.hi) = N3.frac (961578207339345884853515625) (2309110383127292306970902528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-307727033102627201892110750720909 : Int) * 2309110383127292306970902528 + (961578207339345884853515625 : Int) * 738915322600733538230688808960000) * (738915322600733538230688808960000 : Int) = (-22006754036518738985750720909 : Int) * 738915322600733538230688808960000 * 2309110383127292306970902528 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082E0AtanValue.hi)) = N3.frac (-22006754036518738985750720909) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (738915322600733538230688808960000 : Nat) := by decide +kernel
  have hInt79 : (-32746220 : Int) * 738915322600733538230688808960000 ≤ (-22006755635251958401927699167 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-22006755635251958401927699167 : Int) * 1099511627776 < ((-32746220 : Int)+1) * 738915322600733538230688808960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082E0AtanValue.lo))) = N3.frac (-32746220) 1099511627776 := root129_rdn_cert (-32746220 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (738915322600733538230688808960000 : Nat) := by decide +kernel
  have hInt83 : ((-32746217 : Int)-1) * 738915322600733538230688808960000 < (-22006754036518738985750720909 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-22006754036518738985750720909 : Int) * 1099511627776 ≤ (-32746217 : Int) * 738915322600733538230688808960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082E0AtanValue.hi))) = N3.frac (-32746217) 1099511627776 := root129_rup_cert (-32746217 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G019082E0.g.lo = N3.frac (-8186555) (274877906944) := by simp only [q11EdgeS005G019082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-32746220 : Int) * 274877906944 = (-8186555 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082E0AtanValue.lo))) = q11EdgeS005G019082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G019082E0.g.hi = N3.frac (-32746217) (1099511627776) := by simp only [q11EdgeS005G019082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-32746217 : Int) * 1099511627776 = (-32746217 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082E0AtanValue.hi))) = q11EdgeS005G019082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G019082E0.l.lo = N3.frac (137396780729) (2199023255552) := by simp only [q11EdgeS005G019082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (137396780729 : Int) * 2199023255552 = (137396780729 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E0LogValue.lo) = q11EdgeS005G019082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G019082E0.l.hi = N3.frac (137396780731) (2199023255552) := by simp only [q11EdgeS005G019082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (137396780731 : Int) * 2199023255552 = (137396780731 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082E0LogValue.hi) = q11EdgeS005G019082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G019082E0.a.lo = N3.frac (118329444437) (274877906944) := by simp only [q11EdgeS005G019082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (118329444437 : Int) * 274877906944 = (118329444437 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G019082E0AtanValue.lo = q11EdgeS005G019082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G019082E0.a.hi = N3.frac (236658888875) (549755813888) := by simp only [q11EdgeS005G019082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (236658888875 : Int) * 549755813888 = (236658888875 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G019082E0AtanValue.hi = q11EdgeS005G019082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G019082E0_exact : edge (q11EdgeS005G019082X) q11EdgeS005G019082Y = q11EdgeS005G019082E0 := by
  rw [q11EdgeS005G019082E0U_exact]
  exact q11EdgeS005G019082E0AtU_exact

end Li2Lean.P0.Q11Data
end
