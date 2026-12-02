/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G009.Coordinates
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

def q11EdgeS005G009082F03U : Rat := ((764702239157844072861 : Rat) / 168657192715339445000)
def q11EdgeS005G009082F03LogArgument : Rat := ((621860129558841770347137985395348676725321 : Rat) / 28445248654619148752787401572908025000000)
def q11EdgeS005G009082F03AtanArgument : Rat := ((254900746385948024287 : Rat) / 64196413006250000000)
theorem q11EdgeS005G009082F03U_exact : q11EdgeS005G009082X + frequencyEdge 3 = q11EdgeS005G009082F03U := by
  have hBridge1 : q11EdgeS005G009082X = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((174402064654156015361 : Int) * 2 + (7 : Int) * 168657192715339445000) * (168657192715339445000 : Int) = (764702239157844072861 : Int) * 168657192715339445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082X + frequencyEdge 3) = N3.frac (764702239157844072861) (168657192715339445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G009082F03U = N3.frac (764702239157844072861) (168657192715339445000) := by simp only [q11EdgeS005G009082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (764702239157844072861 : Int) * 168657192715339445000 = (764702239157844072861 : Int) * 168657192715339445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G009082X + frequencyEdge 3) = q11EdgeS005G009082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G009082F03LogArgument_exact : q11EdgeS005G009082F03U ^ 2 + q11EdgeS005G009082Y ^ 2 = q11EdgeS005G009082F03LogArgument := by
  have hBridge1 : q11EdgeS005G009082F03U = N3.frac (764702239157844072861) (168657192715339445000) := by simp only [q11EdgeS005G009082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (764702239157844072861 : Int) * (764702239157844072861 : Int) * (28445248654619148752787401572908025000000 : Int) = (584769514573020552884286422895348676725321 : Int) * 168657192715339445000 * 168657192715339445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F03U * q11EdgeS005G009082F03U) = N3.frac (584769514573020552884286422895348676725321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F03U ^ 2) = (q11EdgeS005G009082F03U * q11EdgeS005G009082F03U) := pow_two q11EdgeS005G009082F03U
  have hBridge8 : (q11EdgeS005G009082F03U ^ 2) = N3.frac (584769514573020552884286422895348676725321) (28445248654619148752787401572908025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1137809946184765950111496062916321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38517847803750000 : Int) * (38517847803750000 : Int) * (1137809946184765950111496062916321 : Int) = (1483624599432848698514062500000000 : Int) * 33731438543067889 * 33731438543067889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G009082Y * q11EdgeS005G009082Y) = N3.frac (1483624599432848698514062500000000) (1137809946184765950111496062916321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G009082Y ^ 2) = (q11EdgeS005G009082Y * q11EdgeS005G009082Y) := pow_two q11EdgeS005G009082Y
  have hBridge16 : (q11EdgeS005G009082Y ^ 2) = N3.frac (1483624599432848698514062500000000) (1137809946184765950111496062916321) := hBridge15.trans hBridge14
  have hInt17 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1137809946184765950111496062916321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((584769514573020552884286422895348676725321 : Int) * 1137809946184765950111496062916321 + (1483624599432848698514062500000000 : Int) * 28445248654619148752787401572908025000000) * (28445248654619148752787401572908025000000 : Int) = (621860129558841770347137985395348676725321 : Int) * 28445248654619148752787401572908025000000 * 1137809946184765950111496062916321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G009082F03U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = N3.frac (621860129558841770347137985395348676725321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082F03LogArgument = N3.frac (621860129558841770347137985395348676725321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (621860129558841770347137985395348676725321 : Int) * 28445248654619148752787401572908025000000 = (621860129558841770347137985395348676725321 : Int) * 28445248654619148752787401572908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G009082F03U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = q11EdgeS005G009082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G009082F03AtanArgument_exact : q11EdgeS005G009082F03U / q11EdgeS005G009082Y = q11EdgeS005G009082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G009082F03U = N3.frac (764702239157844072861) (168657192715339445000) := by simp only [q11EdgeS005G009082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (38517847803750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (764702239157844072861 : Int) * 33731438543067889 * (64196413006250000000 : Int) = (254900746385948024287 : Int) * 168657192715339445000 * (38517847803750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F03U / q11EdgeS005G009082Y) = N3.frac (254900746385948024287) (64196413006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G009082F03AtanArgument = N3.frac (254900746385948024287) (64196413006250000000) := by simp only [q11EdgeS005G009082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (254900746385948024287 : Int) * 64196413006250000000 = (254900746385948024287 : Int) * 64196413006250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082F03U / q11EdgeS005G009082Y) = q11EdgeS005G009082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G009082F03LogK : Int := 5
def q11EdgeS005G009082F03LogDown : Rat := ((751160645933 : Rat) / 1099511627776)
def q11EdgeS005G009082F03LogUp : Rat := ((375580322967 : Rat) / 549755813888)
def q11EdgeS005G009082F03LogY : Rat := ((-348350981843 : Rat) / 1850672273709)
theorem q11EdgeS005G009082F03LogK_exact : logRed q11EdgeS005G009082F03LogArgument = q11EdgeS005G009082F03LogK := by
  have hBridge1 : q11EdgeS005G009082F03LogArgument = N3.frac (621860129558841770347137985395348676725321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28445248654619148752787401572908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1730385003475111573026551211296563830919 : Int) * 621860129558841770347137985395348676725321 + (37829074919089224610600890536938655447986 : Int) * 28445248654619148752787401572908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G009082F03LogArgument.num = (621860129558841770347137985395348676725321 : Int) ∧ q11EdgeS005G009082F03LogArgument.den = (28445248654619148752787401572908025000000 : Nat) := N3.canonical hInt2 (-1730385003475111573026551211296563830919) (37829074919089224610600890536938655447986) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 621860129558841770347137985395348676725321 := by decide +kernel
  have hInt6 : (621860129558841770347137985395348676725321 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 621860129558841770347137985395348676725321 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28445248654619148752787401572908025000000 := by decide +kernel
  have hInt9 : (28445248654619148752787401572908025000000 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 28445248654619148752787401572908025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (455123978473906380044598425166528400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (621860129558841770347137985395348676725321 : Int) * 1 * (455123978473906380044598425166528400000000 : Int) = (621860129558841770347137985395348676725321 : Int) * 28445248654619148752787401572908025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082F03LogArgument / pow2z (4 : Int)) = N3.frac (621860129558841770347137985395348676725321) (455123978473906380044598425166528400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (455123978473906380044598425166528400000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 455123978473906380044598425166528400000000 < (621860129558841770347137985395348676725321 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G009082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 134 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G009082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G009082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 621860129558841770347137985395348676725321 : Int) - (Nat.log2 28445248654619148752787401572908025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G009082F03LogArgument (4) he hBridge42
theorem q11EdgeS005G009082F03LogDown_exact : rdn (q11EdgeS005G009082F03LogArgument / pow2z q11EdgeS005G009082F03LogK) = q11EdgeS005G009082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G009082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G009082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F03LogArgument = N3.frac (621860129558841770347137985395348676725321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (910247956947812760089196850333056800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (621860129558841770347137985395348676725321 : Int) * 1 * (910247956947812760089196850333056800000000 : Int) = (621860129558841770347137985395348676725321 : Int) * 28445248654619148752787401572908025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F03LogArgument / pow2z q11EdgeS005G009082F03LogK) = N3.frac (621860129558841770347137985395348676725321) (910247956947812760089196850333056800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (910247956947812760089196850333056800000000 : Nat) := by decide +kernel
  have hInt17 : (751160645933 : Int) * 910247956947812760089196850333056800000000 ≤ (621860129558841770347137985395348676725321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (621860129558841770347137985395348676725321 : Int) * 1099511627776 < ((751160645933 : Int)+1) * 910247956947812760089196850333056800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G009082F03LogArgument / pow2z q11EdgeS005G009082F03LogK)) = N3.frac (751160645933) 1099511627776 := root129_rdn_cert (751160645933 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082F03LogDown = N3.frac (751160645933) (1099511627776) := by simp only [q11EdgeS005G009082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (751160645933 : Int) * 1099511627776 = (751160645933 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G009082F03LogArgument / pow2z q11EdgeS005G009082F03LogK)) = q11EdgeS005G009082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082F03LogUp_exact : rup (q11EdgeS005G009082F03LogArgument / pow2z q11EdgeS005G009082F03LogK) = q11EdgeS005G009082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G009082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G009082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F03LogArgument = N3.frac (621860129558841770347137985395348676725321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (910247956947812760089196850333056800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (621860129558841770347137985395348676725321 : Int) * 1 * (910247956947812760089196850333056800000000 : Int) = (621860129558841770347137985395348676725321 : Int) * 28445248654619148752787401572908025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F03LogArgument / pow2z q11EdgeS005G009082F03LogK) = N3.frac (621860129558841770347137985395348676725321) (910247956947812760089196850333056800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (910247956947812760089196850333056800000000 : Nat) := by decide +kernel
  have hInt17 : ((751160645934 : Int)-1) * 910247956947812760089196850333056800000000 < (621860129558841770347137985395348676725321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (621860129558841770347137985395348676725321 : Int) * 1099511627776 ≤ (751160645934 : Int) * 910247956947812760089196850333056800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G009082F03LogArgument / pow2z q11EdgeS005G009082F03LogK)) = N3.frac (751160645934) 1099511627776 := root129_rup_cert (751160645934 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082F03LogUp = N3.frac (375580322967) (549755813888) := by simp only [q11EdgeS005G009082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (751160645934 : Int) * 549755813888 = (375580322967 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G009082F03LogArgument / pow2z q11EdgeS005G009082F03LogK)) = q11EdgeS005G009082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082F03LogY_exact : logCoordinate q11EdgeS005G009082F03LogDown = q11EdgeS005G009082F03LogY := by
  have hBridge1 : q11EdgeS005G009082F03LogDown = N3.frac (751160645933) (1099511627776) := by simp only [q11EdgeS005G009082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((751160645933 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-348350981843 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082F03LogDown - (1 : Rat)) = N3.frac (-348350981843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((751160645933 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1850672273709 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082F03LogDown + (1 : Rat)) = N3.frac (1850672273709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-348350981843 : Int) * 1099511627776 * (1850672273709 : Int) = (-348350981843 : Int) * 1099511627776 * (1850672273709 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G009082F03LogDown - (1 : Rat)) / (q11EdgeS005G009082F03LogDown + (1 : Rat))) = N3.frac (-348350981843) (1850672273709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G009082F03LogDown = ((q11EdgeS005G009082F03LogDown - (1 : Rat)) / (q11EdgeS005G009082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G009082F03LogDown = N3.frac (-348350981843) (1850672273709) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G009082F03LogY = N3.frac (-348350981843) (1850672273709) := by simp only [q11EdgeS005G009082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-348350981843 : Int) * 1850672273709 = (-348350981843 : Int) * 1850672273709 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G009082F03LogDown = q11EdgeS005G009082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G009082F03LogH0 : Rat := ((8744725575580724968893459749527354593412492713700803288454397710270539202323670567732806748739142879371030775474399684678332 : Rat) / 8640455145615927630719722201633598755065254352078282659607219382795836063329785225682341259205205962121771260304685065835685)
def q11EdgeS005G009082F03LogH1 : Rat := ((859264929210176271707834308925508792188533342178804149268373675119335807905173820905530832976482303 : Rat) / 2522769565034713706171139964970574471576437765626193951211576876746581899370131506071839287061633885)
def q11EdgeS005G009082F03LogH2 : Rat := ((151149416680356539650687792722112407142604532362857535192279134410311885792 : Rat) / 736577665297487063293732133664098456257680633624913059400903895633752736085)
def q11EdgeS005G009082F03LogH3 : Rat := ((6318803402248874462120092348158480600980508665035 : Rat) / 43011986868299749019351433349025054387756878004457)
def q11EdgeS005G009082F03LogH4 : Rat := ((1435814895199499147402716 : Rat) / 12558288837142545979594497)
def q11EdgeS005G009082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082F03LogP1 : Rat := ((121348406550982115676649 : Rat) / 3424987864675239812616681)
def q11EdgeS005G009082F03LogP2 : Rat := ((14725435772462439247319226938504219723123869201 : Rat) / 11730541873172658823459481822461378469388239455761)
def q11EdgeS005G009082F03LogP3 : Rat := ((1786908166757147453705992886687639880676180376277289236782383085987449 : Rat) / 40176963561681112543294480018041733977691670924995257785503848852750149241)
def q11EdgeS005G009082F03LogP4 : Rat := ((216838458688916474853916448984733335706902237427343594346912181942682584393448246224956378401 : Rat) / 137605612638257111245698543543849516631442059943246942793358738731631739965643536694827597476089121)
def q11EdgeS005G009082F03LogP5 : Rat := ((26313001440870976819144696548229553511421157017506527736998028798664848477393261644996308833803772319993806603658249 : Rat) / 471297553397232416221075756452741750276286601022451781433121057243409239817988285037218614138465779752096614198437367227401)
def q11EdgeS005G009082F03LogP6 : Rat := ((3193040796423389492359963571373581429576818872641616138681951173436186435994445914577679998153925195085663705159335370837172015775385527601 : Rat) / 1614188401036651868387228631451243812114936600393851290768270194780618280654314865182330718966074854849023019458900410418451823942375766547772876081)
theorem q11EdgeS005G009082F03LogH6_exact : hsum (q11EdgeS005G009082F03LogY ^ 2) 6 0 = q11EdgeS005G009082F03LogH6 := by
  have hBridge1 : q11EdgeS005G009082F03LogY = N3.frac (-348350981843) (1850672273709) := by simp only [q11EdgeS005G009082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-348350981843 : Int) * (-348350981843 : Int) * (3424987864675239812616681 : Int) = (121348406550982115676649 : Int) * 1850672273709 * 1850672273709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) = N3.frac (121348406550982115676649) (3424987864675239812616681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F03LogY ^ 2) = (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) := pow_two q11EdgeS005G009082F03LogY
  have hBridge8 : (q11EdgeS005G009082F03LogY ^ 2) = N3.frac (121348406550982115676649) (3424987864675239812616681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G009082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G009082F03LogH5_exact : hsum (q11EdgeS005G009082F03LogY ^ 2) 5 1 = q11EdgeS005G009082F03LogH5 := by
  have hBridge1 : q11EdgeS005G009082F03LogY = N3.frac (-348350981843) (1850672273709) := by simp only [q11EdgeS005G009082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-348350981843 : Int) * (-348350981843 : Int) * (3424987864675239812616681 : Int) = (121348406550982115676649 : Int) * 1850672273709 * 1850672273709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) = N3.frac (121348406550982115676649) (3424987864675239812616681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F03LogY ^ 2) = (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) := pow_two q11EdgeS005G009082F03LogY
  have hBridge8 : (q11EdgeS005G009082F03LogY ^ 2) = N3.frac (121348406550982115676649) (3424987864675239812616681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (121348406550982115676649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3424987864675239812616681 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F03LogY ^ 2) * q11EdgeS005G009082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082F03LogY ^ 2) * q11EdgeS005G009082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082F03LogY ^ 2) * q11EdgeS005G009082F03LogH6)) = q11EdgeS005G009082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F03LogY ^ 2) 5 0 q11EdgeS005G009082F03LogH6 q11EdgeS005G009082F03LogH5 q11EdgeS005G009082F03LogH6_exact hBridge32
theorem q11EdgeS005G009082F03LogH4_exact : hsum (q11EdgeS005G009082F03LogY ^ 2) 4 2 = q11EdgeS005G009082F03LogH4 := by
  have hBridge1 : q11EdgeS005G009082F03LogY = N3.frac (-348350981843) (1850672273709) := by simp only [q11EdgeS005G009082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-348350981843 : Int) * (-348350981843 : Int) * (3424987864675239812616681 : Int) = (121348406550982115676649 : Int) * 1850672273709 * 1850672273709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) = N3.frac (121348406550982115676649) (3424987864675239812616681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F03LogY ^ 2) = (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) := pow_two q11EdgeS005G009082F03LogY
  have hBridge8 : (q11EdgeS005G009082F03LogY ^ 2) = N3.frac (121348406550982115676649) (3424987864675239812616681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F03LogH4 = N3.frac (1435814895199499147402716) (12558288837142545979594497) := by simp only [q11EdgeS005G009082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37674866511427637938783491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (121348406550982115676649 : Int) * (1 : Int) * (37674866511427637938783491 : Int) = (121348406550982115676649 : Int) * 3424987864675239812616681 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F03LogY ^ 2) * q11EdgeS005G009082F03LogH5) = N3.frac (121348406550982115676649) (37674866511427637938783491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37674866511427637938783491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12558288837142545979594497 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37674866511427637938783491 + (121348406550982115676649 : Int) * 9) * (12558288837142545979594497 : Int) = (1435814895199499147402716 : Int) * 9 * 37674866511427637938783491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082F03LogY ^ 2) * q11EdgeS005G009082F03LogH5)) = N3.frac (1435814895199499147402716) (12558288837142545979594497) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12558288837142545979594497 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12558288837142545979594497 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1435814895199499147402716 : Int) * 12558288837142545979594497 = (1435814895199499147402716 : Int) * 12558288837142545979594497 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082F03LogY ^ 2) * q11EdgeS005G009082F03LogH5)) = q11EdgeS005G009082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F03LogY ^ 2) 4 1 q11EdgeS005G009082F03LogH5 q11EdgeS005G009082F03LogH4 q11EdgeS005G009082F03LogH5_exact hBridge32
theorem q11EdgeS005G009082F03LogH3_exact : hsum (q11EdgeS005G009082F03LogY ^ 2) 3 3 = q11EdgeS005G009082F03LogH3 := by
  have hBridge1 : q11EdgeS005G009082F03LogY = N3.frac (-348350981843) (1850672273709) := by simp only [q11EdgeS005G009082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-348350981843 : Int) * (-348350981843 : Int) * (3424987864675239812616681 : Int) = (121348406550982115676649 : Int) * 1850672273709 * 1850672273709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) = N3.frac (121348406550982115676649) (3424987864675239812616681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F03LogY ^ 2) = (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) := pow_two q11EdgeS005G009082F03LogY
  have hBridge8 : (q11EdgeS005G009082F03LogY ^ 2) = N3.frac (121348406550982115676649) (3424987864675239812616681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F03LogH3 = N3.frac (6318803402248874462120092348158480600980508665035) (43011986868299749019351433349025054387756878004457) := by simp only [q11EdgeS005G009082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F03LogH4 = N3.frac (1435814895199499147402716) (12558288837142545979594497) := by simp only [q11EdgeS005G009082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12558288837142545979594497 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43011986868299749019351433349025054387756878004457 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (121348406550982115676649 : Int) * (1435814895199499147402716 : Int) * (43011986868299749019351433349025054387756878004457 : Int) = (174233849634624602212744726869187117015240378684 : Int) * 3424987864675239812616681 * 12558288837142545979594497 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F03LogY ^ 2) * q11EdgeS005G009082F03LogH4) = N3.frac (174233849634624602212744726869187117015240378684) (43011986868299749019351433349025054387756878004457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43011986868299749019351433349025054387756878004457 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (43011986868299749019351433349025054387756878004457 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43011986868299749019351433349025054387756878004457 + (174233849634624602212744726869187117015240378684 : Int) * 7) * (43011986868299749019351433349025054387756878004457 : Int) = (6318803402248874462120092348158480600980508665035 : Int) * 7 * 43011986868299749019351433349025054387756878004457 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082F03LogY ^ 2) * q11EdgeS005G009082F03LogH4)) = N3.frac (6318803402248874462120092348158480600980508665035) (43011986868299749019351433349025054387756878004457) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43011986868299749019351433349025054387756878004457 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (43011986868299749019351433349025054387756878004457 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6318803402248874462120092348158480600980508665035 : Int) * 43011986868299749019351433349025054387756878004457 = (6318803402248874462120092348158480600980508665035 : Int) * 43011986868299749019351433349025054387756878004457 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082F03LogY ^ 2) * q11EdgeS005G009082F03LogH4)) = q11EdgeS005G009082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F03LogY ^ 2) 3 2 q11EdgeS005G009082F03LogH4 q11EdgeS005G009082F03LogH3 q11EdgeS005G009082F03LogH4_exact hBridge32
theorem q11EdgeS005G009082F03LogH2_exact : hsum (q11EdgeS005G009082F03LogY ^ 2) 2 4 = q11EdgeS005G009082F03LogH2 := by
  have hBridge1 : q11EdgeS005G009082F03LogY = N3.frac (-348350981843) (1850672273709) := by simp only [q11EdgeS005G009082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-348350981843 : Int) * (-348350981843 : Int) * (3424987864675239812616681 : Int) = (121348406550982115676649 : Int) * 1850672273709 * 1850672273709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) = N3.frac (121348406550982115676649) (3424987864675239812616681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F03LogY ^ 2) = (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) := pow_two q11EdgeS005G009082F03LogY
  have hBridge8 : (q11EdgeS005G009082F03LogY ^ 2) = N3.frac (121348406550982115676649) (3424987864675239812616681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F03LogH2 = N3.frac (151149416680356539650687792722112407142604532362857535192279134410311885792) (736577665297487063293732133664098456257680633624913059400903895633752736085) := by simp only [q11EdgeS005G009082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F03LogH3 = N3.frac (6318803402248874462120092348158480600980508665035) (43011986868299749019351433349025054387756878004457) := by simp only [q11EdgeS005G009082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43011986868299749019351433349025054387756878004457 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (147315533059497412658746426732819691251536126724982611880180779126750547217 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (121348406550982115676649 : Int) * (6318803402248874462120092348158480600980508665035 : Int) * (147315533059497412658746426732819691251536126724982611880180779126750547217 : Int) = (766776724171825398388273197858543178213681127574984662419671056712267715 : Int) * 3424987864675239812616681 * 43011986868299749019351433349025054387756878004457 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F03LogY ^ 2) * q11EdgeS005G009082F03LogH3) = N3.frac (766776724171825398388273197858543178213681127574984662419671056712267715) (147315533059497412658746426732819691251536126724982611880180779126750547217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (147315533059497412658746426732819691251536126724982611880180779126750547217 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (736577665297487063293732133664098456257680633624913059400903895633752736085 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 147315533059497412658746426732819691251536126724982611880180779126750547217 + (766776724171825398388273197858543178213681127574984662419671056712267715 : Int) * 5) * (736577665297487063293732133664098456257680633624913059400903895633752736085 : Int) = (151149416680356539650687792722112407142604532362857535192279134410311885792 : Int) * 5 * 147315533059497412658746426732819691251536126724982611880180779126750547217 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082F03LogY ^ 2) * q11EdgeS005G009082F03LogH3)) = N3.frac (151149416680356539650687792722112407142604532362857535192279134410311885792) (736577665297487063293732133664098456257680633624913059400903895633752736085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (736577665297487063293732133664098456257680633624913059400903895633752736085 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (736577665297487063293732133664098456257680633624913059400903895633752736085 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (151149416680356539650687792722112407142604532362857535192279134410311885792 : Int) * 736577665297487063293732133664098456257680633624913059400903895633752736085 = (151149416680356539650687792722112407142604532362857535192279134410311885792 : Int) * 736577665297487063293732133664098456257680633624913059400903895633752736085 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082F03LogY ^ 2) * q11EdgeS005G009082F03LogH3)) = q11EdgeS005G009082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F03LogY ^ 2) 2 3 q11EdgeS005G009082F03LogH3 q11EdgeS005G009082F03LogH2 q11EdgeS005G009082F03LogH3_exact hBridge32
theorem q11EdgeS005G009082F03LogH1_exact : hsum (q11EdgeS005G009082F03LogY ^ 2) 1 5 = q11EdgeS005G009082F03LogH1 := by
  have hBridge1 : q11EdgeS005G009082F03LogY = N3.frac (-348350981843) (1850672273709) := by simp only [q11EdgeS005G009082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-348350981843 : Int) * (-348350981843 : Int) * (3424987864675239812616681 : Int) = (121348406550982115676649 : Int) * 1850672273709 * 1850672273709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) = N3.frac (121348406550982115676649) (3424987864675239812616681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F03LogY ^ 2) = (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) := pow_two q11EdgeS005G009082F03LogY
  have hBridge8 : (q11EdgeS005G009082F03LogY ^ 2) = N3.frac (121348406550982115676649) (3424987864675239812616681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F03LogH1 = N3.frac (859264929210176271707834308925508792188533342178804149268373675119335807905173820905530832976482303) (2522769565034713706171139964970574471576437765626193951211576876746581899370131506071839287061633885) := by simp only [q11EdgeS005G009082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F03LogH2 = N3.frac (151149416680356539650687792722112407142604532362857535192279134410311885792) (736577665297487063293732133664098456257680633624913059400903895633752736085) := by simp only [q11EdgeS005G009082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (736577665297487063293732133664098456257680633624913059400903895633752736085 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2522769565034713706171139964970574471576437765626193951211576876746581899370131506071839287061633885 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (121348406550982115676649 : Int) * (151149416680356539650687792722112407142604532362857535192279134410311885792 : Int) * (2522769565034713706171139964970574471576437765626193951211576876746581899370131506071839287061633885 : Int) = (18341740865271702984120987268650634996387420303406165531181382870475174781796652214917737289271008 : Int) * 3424987864675239812616681 * 736577665297487063293732133664098456257680633624913059400903895633752736085 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F03LogY ^ 2) * q11EdgeS005G009082F03LogH2) = N3.frac (18341740865271702984120987268650634996387420303406165531181382870475174781796652214917737289271008) (2522769565034713706171139964970574471576437765626193951211576876746581899370131506071839287061633885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2522769565034713706171139964970574471576437765626193951211576876746581899370131506071839287061633885 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2522769565034713706171139964970574471576437765626193951211576876746581899370131506071839287061633885 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2522769565034713706171139964970574471576437765626193951211576876746581899370131506071839287061633885 + (18341740865271702984120987268650634996387420303406165531181382870475174781796652214917737289271008 : Int) * 3) * (2522769565034713706171139964970574471576437765626193951211576876746581899370131506071839287061633885 : Int) = (859264929210176271707834308925508792188533342178804149268373675119335807905173820905530832976482303 : Int) * 3 * 2522769565034713706171139964970574471576437765626193951211576876746581899370131506071839287061633885 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082F03LogY ^ 2) * q11EdgeS005G009082F03LogH2)) = N3.frac (859264929210176271707834308925508792188533342178804149268373675119335807905173820905530832976482303) (2522769565034713706171139964970574471576437765626193951211576876746581899370131506071839287061633885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2522769565034713706171139964970574471576437765626193951211576876746581899370131506071839287061633885 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2522769565034713706171139964970574471576437765626193951211576876746581899370131506071839287061633885 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (859264929210176271707834308925508792188533342178804149268373675119335807905173820905530832976482303 : Int) * 2522769565034713706171139964970574471576437765626193951211576876746581899370131506071839287061633885 = (859264929210176271707834308925508792188533342178804149268373675119335807905173820905530832976482303 : Int) * 2522769565034713706171139964970574471576437765626193951211576876746581899370131506071839287061633885 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082F03LogY ^ 2) * q11EdgeS005G009082F03LogH2)) = q11EdgeS005G009082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F03LogY ^ 2) 1 4 q11EdgeS005G009082F03LogH2 q11EdgeS005G009082F03LogH1 q11EdgeS005G009082F03LogH2_exact hBridge32
theorem q11EdgeS005G009082F03LogH0_exact : hsum (q11EdgeS005G009082F03LogY ^ 2) 0 6 = q11EdgeS005G009082F03LogH0 := by
  have hBridge1 : q11EdgeS005G009082F03LogY = N3.frac (-348350981843) (1850672273709) := by simp only [q11EdgeS005G009082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-348350981843 : Int) * (-348350981843 : Int) * (3424987864675239812616681 : Int) = (121348406550982115676649 : Int) * 1850672273709 * 1850672273709 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) = N3.frac (121348406550982115676649) (3424987864675239812616681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F03LogY ^ 2) = (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) := pow_two q11EdgeS005G009082F03LogY
  have hBridge8 : (q11EdgeS005G009082F03LogY ^ 2) = N3.frac (121348406550982115676649) (3424987864675239812616681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F03LogH0 = N3.frac (8744725575580724968893459749527354593412492713700803288454397710270539202323670567732806748739142879371030775474399684678332) (8640455145615927630719722201633598755065254352078282659607219382795836063329785225682341259205205962121771260304685065835685) := by simp only [q11EdgeS005G009082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F03LogH1 = N3.frac (859264929210176271707834308925508792188533342178804149268373675119335807905173820905530832976482303) (2522769565034713706171139964970574471576437765626193951211576876746581899370131506071839287061633885) := by simp only [q11EdgeS005G009082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2522769565034713706171139964970574471576437765626193951211576876746581899370131506071839287061633885 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8640455145615927630719722201633598755065254352078282659607219382795836063329785225682341259205205962121771260304685065835685 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (121348406550982115676649 : Int) * (859264929210176271707834308925508792188533342178804149268373675119335807905173820905530832976482303 : Int) * (8640455145615927630719722201633598755065254352078282659607219382795836063329785225682341259205205962121771260304685065835685 : Int) = (104270429964797338173737547893755838347238361622520628847178327474703138993885342050465489533936917249259515169714618842647 : Int) * 3424987864675239812616681 * 2522769565034713706171139964970574471576437765626193951211576876746581899370131506071839287061633885 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F03LogY ^ 2) * q11EdgeS005G009082F03LogH1) = N3.frac (104270429964797338173737547893755838347238361622520628847178327474703138993885342050465489533936917249259515169714618842647) (8640455145615927630719722201633598755065254352078282659607219382795836063329785225682341259205205962121771260304685065835685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8640455145615927630719722201633598755065254352078282659607219382795836063329785225682341259205205962121771260304685065835685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8640455145615927630719722201633598755065254352078282659607219382795836063329785225682341259205205962121771260304685065835685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8640455145615927630719722201633598755065254352078282659607219382795836063329785225682341259205205962121771260304685065835685 + (104270429964797338173737547893755838347238361622520628847178327474703138993885342050465489533936917249259515169714618842647 : Int) * 1) * (8640455145615927630719722201633598755065254352078282659607219382795836063329785225682341259205205962121771260304685065835685 : Int) = (8744725575580724968893459749527354593412492713700803288454397710270539202323670567732806748739142879371030775474399684678332 : Int) * 1 * 8640455145615927630719722201633598755065254352078282659607219382795836063329785225682341259205205962121771260304685065835685 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082F03LogY ^ 2) * q11EdgeS005G009082F03LogH1)) = N3.frac (8744725575580724968893459749527354593412492713700803288454397710270539202323670567732806748739142879371030775474399684678332) (8640455145615927630719722201633598755065254352078282659607219382795836063329785225682341259205205962121771260304685065835685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8640455145615927630719722201633598755065254352078282659607219382795836063329785225682341259205205962121771260304685065835685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8640455145615927630719722201633598755065254352078282659607219382795836063329785225682341259205205962121771260304685065835685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8744725575580724968893459749527354593412492713700803288454397710270539202323670567732806748739142879371030775474399684678332 : Int) * 8640455145615927630719722201633598755065254352078282659607219382795836063329785225682341259205205962121771260304685065835685 = (8744725575580724968893459749527354593412492713700803288454397710270539202323670567732806748739142879371030775474399684678332 : Int) * 8640455145615927630719722201633598755065254352078282659607219382795836063329785225682341259205205962121771260304685065835685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082F03LogY ^ 2) * q11EdgeS005G009082F03LogH1)) = q11EdgeS005G009082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F03LogY ^ 2) 0 5 q11EdgeS005G009082F03LogH1 q11EdgeS005G009082F03LogH0 q11EdgeS005G009082F03LogH1_exact hBridge32
theorem q11EdgeS005G009082F03LogP0_exact : (q11EdgeS005G009082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G009082F03LogP0 := by
  have hBridge1 : q11EdgeS005G009082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G009082F03LogP1_exact : (q11EdgeS005G009082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G009082F03LogP1 := by
  have hBridge1 : q11EdgeS005G009082F03LogP1 = N3.frac (121348406550982115676649) (3424987864675239812616681) := by simp only [q11EdgeS005G009082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F03LogY = N3.frac (-348350981843) (1850672273709) := by simp only [q11EdgeS005G009082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-348350981843 : Int) * (-348350981843 : Int) * (3424987864675239812616681 : Int) = (121348406550982115676649 : Int) * 1850672273709 * 1850672273709 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) = N3.frac (121348406550982115676649) (3424987864675239812616681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F03LogY ^ 2) = (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) := pow_two q11EdgeS005G009082F03LogY
  have hBridge10 : (q11EdgeS005G009082F03LogY ^ 2) = N3.frac (121348406550982115676649) (3424987864675239812616681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (121348406550982115676649 : Int) * (3424987864675239812616681 : Int) = (121348406550982115676649 : Int) * 1 * 3424987864675239812616681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F03LogP0 * (q11EdgeS005G009082F03LogY ^ 2)) = N3.frac (121348406550982115676649) (3424987864675239812616681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (121348406550982115676649 : Int) * 3424987864675239812616681 = (121348406550982115676649 : Int) * 3424987864675239812616681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F03LogP0 * (q11EdgeS005G009082F03LogY ^ 2)) = q11EdgeS005G009082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F03LogY ^ 2) 0 q11EdgeS005G009082F03LogP0 q11EdgeS005G009082F03LogP1 q11EdgeS005G009082F03LogP0_exact hBridge19
theorem q11EdgeS005G009082F03LogP2_exact : (q11EdgeS005G009082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G009082F03LogP2 := by
  have hBridge1 : q11EdgeS005G009082F03LogP2 = N3.frac (14725435772462439247319226938504219723123869201) (11730541873172658823459481822461378469388239455761) := by simp only [q11EdgeS005G009082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F03LogP1 = N3.frac (121348406550982115676649) (3424987864675239812616681) := by simp only [q11EdgeS005G009082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F03LogY = N3.frac (-348350981843) (1850672273709) := by simp only [q11EdgeS005G009082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-348350981843 : Int) * (-348350981843 : Int) * (3424987864675239812616681 : Int) = (121348406550982115676649 : Int) * 1850672273709 * 1850672273709 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) = N3.frac (121348406550982115676649) (3424987864675239812616681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F03LogY ^ 2) = (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) := pow_two q11EdgeS005G009082F03LogY
  have hBridge10 : (q11EdgeS005G009082F03LogY ^ 2) = N3.frac (121348406550982115676649) (3424987864675239812616681) := hBridge9.trans hBridge8
  have hInt11 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11730541873172658823459481822461378469388239455761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (121348406550982115676649 : Int) * (121348406550982115676649 : Int) * (11730541873172658823459481822461378469388239455761 : Int) = (14725435772462439247319226938504219723123869201 : Int) * 3424987864675239812616681 * 3424987864675239812616681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F03LogP1 * (q11EdgeS005G009082F03LogY ^ 2)) = N3.frac (14725435772462439247319226938504219723123869201) (11730541873172658823459481822461378469388239455761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11730541873172658823459481822461378469388239455761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11730541873172658823459481822461378469388239455761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14725435772462439247319226938504219723123869201 : Int) * 11730541873172658823459481822461378469388239455761 = (14725435772462439247319226938504219723123869201 : Int) * 11730541873172658823459481822461378469388239455761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F03LogP1 * (q11EdgeS005G009082F03LogY ^ 2)) = q11EdgeS005G009082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F03LogY ^ 2) 1 q11EdgeS005G009082F03LogP1 q11EdgeS005G009082F03LogP2 q11EdgeS005G009082F03LogP1_exact hBridge19
theorem q11EdgeS005G009082F03LogP3_exact : (q11EdgeS005G009082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G009082F03LogP3 := by
  have hBridge1 : q11EdgeS005G009082F03LogP3 = N3.frac (1786908166757147453705992886687639880676180376277289236782383085987449) (40176963561681112543294480018041733977691670924995257785503848852750149241) := by simp only [q11EdgeS005G009082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F03LogP2 = N3.frac (14725435772462439247319226938504219723123869201) (11730541873172658823459481822461378469388239455761) := by simp only [q11EdgeS005G009082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F03LogY = N3.frac (-348350981843) (1850672273709) := by simp only [q11EdgeS005G009082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-348350981843 : Int) * (-348350981843 : Int) * (3424987864675239812616681 : Int) = (121348406550982115676649 : Int) * 1850672273709 * 1850672273709 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) = N3.frac (121348406550982115676649) (3424987864675239812616681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F03LogY ^ 2) = (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) := pow_two q11EdgeS005G009082F03LogY
  have hBridge10 : (q11EdgeS005G009082F03LogY ^ 2) = N3.frac (121348406550982115676649) (3424987864675239812616681) := hBridge9.trans hBridge8
  have hInt11 : (11730541873172658823459481822461378469388239455761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40176963561681112543294480018041733977691670924995257785503848852750149241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14725435772462439247319226938504219723123869201 : Int) * (121348406550982115676649 : Int) * (40176963561681112543294480018041733977691670924995257785503848852750149241 : Int) = (1786908166757147453705992886687639880676180376277289236782383085987449 : Int) * 11730541873172658823459481822461378469388239455761 * 3424987864675239812616681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F03LogP2 * (q11EdgeS005G009082F03LogY ^ 2)) = N3.frac (1786908166757147453705992886687639880676180376277289236782383085987449) (40176963561681112543294480018041733977691670924995257785503848852750149241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40176963561681112543294480018041733977691670924995257785503848852750149241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40176963561681112543294480018041733977691670924995257785503848852750149241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1786908166757147453705992886687639880676180376277289236782383085987449 : Int) * 40176963561681112543294480018041733977691670924995257785503848852750149241 = (1786908166757147453705992886687639880676180376277289236782383085987449 : Int) * 40176963561681112543294480018041733977691670924995257785503848852750149241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F03LogP2 * (q11EdgeS005G009082F03LogY ^ 2)) = q11EdgeS005G009082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F03LogY ^ 2) 2 q11EdgeS005G009082F03LogP2 q11EdgeS005G009082F03LogP3 q11EdgeS005G009082F03LogP2_exact hBridge19
theorem q11EdgeS005G009082F03LogP4_exact : (q11EdgeS005G009082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G009082F03LogP4 := by
  have hBridge1 : q11EdgeS005G009082F03LogP4 = N3.frac (216838458688916474853916448984733335706902237427343594346912181942682584393448246224956378401) (137605612638257111245698543543849516631442059943246942793358738731631739965643536694827597476089121) := by simp only [q11EdgeS005G009082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F03LogP3 = N3.frac (1786908166757147453705992886687639880676180376277289236782383085987449) (40176963561681112543294480018041733977691670924995257785503848852750149241) := by simp only [q11EdgeS005G009082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F03LogY = N3.frac (-348350981843) (1850672273709) := by simp only [q11EdgeS005G009082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-348350981843 : Int) * (-348350981843 : Int) * (3424987864675239812616681 : Int) = (121348406550982115676649 : Int) * 1850672273709 * 1850672273709 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) = N3.frac (121348406550982115676649) (3424987864675239812616681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F03LogY ^ 2) = (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) := pow_two q11EdgeS005G009082F03LogY
  have hBridge10 : (q11EdgeS005G009082F03LogY ^ 2) = N3.frac (121348406550982115676649) (3424987864675239812616681) := hBridge9.trans hBridge8
  have hInt11 : (40176963561681112543294480018041733977691670924995257785503848852750149241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (137605612638257111245698543543849516631442059943246942793358738731631739965643536694827597476089121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1786908166757147453705992886687639880676180376277289236782383085987449 : Int) * (121348406550982115676649 : Int) * (137605612638257111245698543543849516631442059943246942793358738731631739965643536694827597476089121 : Int) = (216838458688916474853916448984733335706902237427343594346912181942682584393448246224956378401 : Int) * 40176963561681112543294480018041733977691670924995257785503848852750149241 * 3424987864675239812616681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F03LogP3 * (q11EdgeS005G009082F03LogY ^ 2)) = N3.frac (216838458688916474853916448984733335706902237427343594346912181942682584393448246224956378401) (137605612638257111245698543543849516631442059943246942793358738731631739965643536694827597476089121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (137605612638257111245698543543849516631442059943246942793358738731631739965643536694827597476089121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (137605612638257111245698543543849516631442059943246942793358738731631739965643536694827597476089121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (216838458688916474853916448984733335706902237427343594346912181942682584393448246224956378401 : Int) * 137605612638257111245698543543849516631442059943246942793358738731631739965643536694827597476089121 = (216838458688916474853916448984733335706902237427343594346912181942682584393448246224956378401 : Int) * 137605612638257111245698543543849516631442059943246942793358738731631739965643536694827597476089121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F03LogP3 * (q11EdgeS005G009082F03LogY ^ 2)) = q11EdgeS005G009082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F03LogY ^ 2) 3 q11EdgeS005G009082F03LogP3 q11EdgeS005G009082F03LogP4 q11EdgeS005G009082F03LogP3_exact hBridge19
theorem q11EdgeS005G009082F03LogP5_exact : (q11EdgeS005G009082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G009082F03LogP5 := by
  have hBridge1 : q11EdgeS005G009082F03LogP5 = N3.frac (26313001440870976819144696548229553511421157017506527736998028798664848477393261644996308833803772319993806603658249) (471297553397232416221075756452741750276286601022451781433121057243409239817988285037218614138465779752096614198437367227401) := by simp only [q11EdgeS005G009082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F03LogP4 = N3.frac (216838458688916474853916448984733335706902237427343594346912181942682584393448246224956378401) (137605612638257111245698543543849516631442059943246942793358738731631739965643536694827597476089121) := by simp only [q11EdgeS005G009082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F03LogY = N3.frac (-348350981843) (1850672273709) := by simp only [q11EdgeS005G009082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-348350981843 : Int) * (-348350981843 : Int) * (3424987864675239812616681 : Int) = (121348406550982115676649 : Int) * 1850672273709 * 1850672273709 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) = N3.frac (121348406550982115676649) (3424987864675239812616681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F03LogY ^ 2) = (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) := pow_two q11EdgeS005G009082F03LogY
  have hBridge10 : (q11EdgeS005G009082F03LogY ^ 2) = N3.frac (121348406550982115676649) (3424987864675239812616681) := hBridge9.trans hBridge8
  have hInt11 : (137605612638257111245698543543849516631442059943246942793358738731631739965643536694827597476089121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (471297553397232416221075756452741750276286601022451781433121057243409239817988285037218614138465779752096614198437367227401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (216838458688916474853916448984733335706902237427343594346912181942682584393448246224956378401 : Int) * (121348406550982115676649 : Int) * (471297553397232416221075756452741750276286601022451781433121057243409239817988285037218614138465779752096614198437367227401 : Int) = (26313001440870976819144696548229553511421157017506527736998028798664848477393261644996308833803772319993806603658249 : Int) * 137605612638257111245698543543849516631442059943246942793358738731631739965643536694827597476089121 * 3424987864675239812616681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F03LogP4 * (q11EdgeS005G009082F03LogY ^ 2)) = N3.frac (26313001440870976819144696548229553511421157017506527736998028798664848477393261644996308833803772319993806603658249) (471297553397232416221075756452741750276286601022451781433121057243409239817988285037218614138465779752096614198437367227401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (471297553397232416221075756452741750276286601022451781433121057243409239817988285037218614138465779752096614198437367227401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (471297553397232416221075756452741750276286601022451781433121057243409239817988285037218614138465779752096614198437367227401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26313001440870976819144696548229553511421157017506527736998028798664848477393261644996308833803772319993806603658249 : Int) * 471297553397232416221075756452741750276286601022451781433121057243409239817988285037218614138465779752096614198437367227401 = (26313001440870976819144696548229553511421157017506527736998028798664848477393261644996308833803772319993806603658249 : Int) * 471297553397232416221075756452741750276286601022451781433121057243409239817988285037218614138465779752096614198437367227401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F03LogP4 * (q11EdgeS005G009082F03LogY ^ 2)) = q11EdgeS005G009082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F03LogY ^ 2) 4 q11EdgeS005G009082F03LogP4 q11EdgeS005G009082F03LogP5 q11EdgeS005G009082F03LogP4_exact hBridge19
theorem q11EdgeS005G009082F03LogP6_exact : (q11EdgeS005G009082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G009082F03LogP6 := by
  have hBridge1 : q11EdgeS005G009082F03LogP6 = N3.frac (3193040796423389492359963571373581429576818872641616138681951173436186435994445914577679998153925195085663705159335370837172015775385527601) (1614188401036651868387228631451243812114936600393851290768270194780618280654314865182330718966074854849023019458900410418451823942375766547772876081) := by simp only [q11EdgeS005G009082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F03LogP5 = N3.frac (26313001440870976819144696548229553511421157017506527736998028798664848477393261644996308833803772319993806603658249) (471297553397232416221075756452741750276286601022451781433121057243409239817988285037218614138465779752096614198437367227401) := by simp only [q11EdgeS005G009082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F03LogY = N3.frac (-348350981843) (1850672273709) := by simp only [q11EdgeS005G009082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-348350981843 : Int) * (-348350981843 : Int) * (3424987864675239812616681 : Int) = (121348406550982115676649 : Int) * 1850672273709 * 1850672273709 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) = N3.frac (121348406550982115676649) (3424987864675239812616681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F03LogY ^ 2) = (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) := pow_two q11EdgeS005G009082F03LogY
  have hBridge10 : (q11EdgeS005G009082F03LogY ^ 2) = N3.frac (121348406550982115676649) (3424987864675239812616681) := hBridge9.trans hBridge8
  have hInt11 : (471297553397232416221075756452741750276286601022451781433121057243409239817988285037218614138465779752096614198437367227401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1614188401036651868387228631451243812114936600393851290768270194780618280654314865182330718966074854849023019458900410418451823942375766547772876081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26313001440870976819144696548229553511421157017506527736998028798664848477393261644996308833803772319993806603658249 : Int) * (121348406550982115676649 : Int) * (1614188401036651868387228631451243812114936600393851290768270194780618280654314865182330718966074854849023019458900410418451823942375766547772876081 : Int) = (3193040796423389492359963571373581429576818872641616138681951173436186435994445914577679998153925195085663705159335370837172015775385527601 : Int) * 471297553397232416221075756452741750276286601022451781433121057243409239817988285037218614138465779752096614198437367227401 * 3424987864675239812616681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F03LogP5 * (q11EdgeS005G009082F03LogY ^ 2)) = N3.frac (3193040796423389492359963571373581429576818872641616138681951173436186435994445914577679998153925195085663705159335370837172015775385527601) (1614188401036651868387228631451243812114936600393851290768270194780618280654314865182330718966074854849023019458900410418451823942375766547772876081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1614188401036651868387228631451243812114936600393851290768270194780618280654314865182330718966074854849023019458900410418451823942375766547772876081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1614188401036651868387228631451243812114936600393851290768270194780618280654314865182330718966074854849023019458900410418451823942375766547772876081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3193040796423389492359963571373581429576818872641616138681951173436186435994445914577679998153925195085663705159335370837172015775385527601 : Int) * 1614188401036651868387228631451243812114936600393851290768270194780618280654314865182330718966074854849023019458900410418451823942375766547772876081 = (3193040796423389492359963571373581429576818872641616138681951173436186435994445914577679998153925195085663705159335370837172015775385527601 : Int) * 1614188401036651868387228631451243812114936600393851290768270194780618280654314865182330718966074854849023019458900410418451823942375766547772876081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F03LogP5 * (q11EdgeS005G009082F03LogY ^ 2)) = q11EdgeS005G009082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F03LogY ^ 2) 5 q11EdgeS005G009082F03LogP5 q11EdgeS005G009082F03LogP6 q11EdgeS005G009082F03LogP5_exact hBridge19
def q11EdgeS005G009082F03LogPositive : QI := ⟨((3391700961947 : Rat) / 1099511627776), ((3391700963647 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G009082F03LogPositive_exact : logPos q11EdgeS005G009082F03LogArgument q11EdgeS005G009082F03LogK = q11EdgeS005G009082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G009082F03LogArgument q11EdgeS005G009082F03LogK q11EdgeS005G009082F03LogDown q11EdgeS005G009082F03LogUp q11EdgeS005G009082F03LogY q11EdgeS005G009082F03LogH0 q11EdgeS005G009082F03LogP6 q11EdgeS005G009082F03LogPositive
    q11EdgeS005G009082F03LogDown_exact q11EdgeS005G009082F03LogUp_exact q11EdgeS005G009082F03LogY_exact q11EdgeS005G009082F03LogH0_exact q11EdgeS005G009082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F03LogDown = N3.frac (751160645933) (1099511627776) := by simp only [q11EdgeS005G009082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082F03LogUp = N3.frac (375580322967) (549755813888) := by simp only [q11EdgeS005G009082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082F03LogY = N3.frac (-348350981843) (1850672273709) := by simp only [q11EdgeS005G009082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G009082F03LogH0 = N3.frac (8744725575580724968893459749527354593412492713700803288454397710270539202323670567732806748739142879371030775474399684678332) (8640455145615927630719722201633598755065254352078282659607219382795836063329785225682341259205205962121771260304685065835685) := by simp only [q11EdgeS005G009082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082F03LogP6 = N3.frac (3193040796423389492359963571373581429576818872641616138681951173436186435994445914577679998153925195085663705159335370837172015775385527601) (1614188401036651868387228631451243812114936600393851290768270194780618280654314865182330718966074854849023019458900410418451823942375766547772876081) := by simp only [q11EdgeS005G009082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (751160645933 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G009082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1850672273709 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-348350981843 : Int) * 1 < (0 : Int) * 1850672273709 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G009082F03LogY) = N3.frac (348350981843) (1850672273709) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-348350981843) (1850672273709))
  have hInt18 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8640455145615927630719722201633598755065254352078282659607219382795836063329785225682341259205205962121771260304685065835685 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15990650770217657471589265603006099562164806052425122979215280388029945564660153341116174199143760644129541348238482006895303515139505665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-348350981843 : Int) * (8744725575580724968893459749527354593412492713700803288454397710270539202323670567732806748739142879371030775474399684678332 : Int) * (15990650770217657471589265603006099562164806052425122979215280388029945564660153341116174199143760644129541348238482006895303515139505665 : Int) = (-3046233740201138847819782337009054827801657896719758323670892588303953376286472669349404465405457024315160680927476814268706555827525876 : Int) * 1850672273709 * 8640455145615927630719722201633598755065254352078282659607219382795836063329785225682341259205205962121771260304685065835685 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogH0) = N3.frac (-3046233740201138847819782337009054827801657896719758323670892588303953376286472669349404465405457024315160680927476814268706555827525876) (15990650770217657471589265603006099562164806052425122979215280388029945564660153341116174199143760644129541348238482006895303515139505665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15990650770217657471589265603006099562164806052425122979215280388029945564660153341116174199143760644129541348238482006895303515139505665 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15990650770217657471589265603006099562164806052425122979215280388029945564660153341116174199143760644129541348238482006895303515139505665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-3046233740201138847819782337009054827801657896719758323670892588303953376286472669349404465405457024315160680927476814268706555827525876 : Int) * (15990650770217657471589265603006099562164806052425122979215280388029945564660153341116174199143760644129541348238482006895303515139505665 : Int) = (-6092467480402277695639564674018109655603315793439516647341785176607906752572945338698808930810914048630321361854953628537413111655051752 : Int) * 1 * 15990650770217657471589265603006099562164806052425122979215280388029945564660153341116174199143760644129541348238482006895303515139505665 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogH0)) = N3.frac (-6092467480402277695639564674018109655603315793439516647341785176607906752572945338698808930810914048630321361854953628537413111655051752) (15990650770217657471589265603006099562164806052425122979215280388029945564660153341116174199143760644129541348238482006895303515139505665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1614188401036651868387228631451243812114936600393851290768270194780618280654314865182330718966074854849023019458900410418451823942375766547772876081 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2987333718341195645912875430225097774142866518291271513189339082807503137903331179788581790520942441258533575339283773426109509143114724072228610146942571254429 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (348350981843 : Int) * (3193040796423389492359963571373581429576818872641616138681951173436186435994445914577679998153925195085663705159335370837172015775385527601 : Int) * (2987333718341195645912875430225097774142866518291271513189339082807503137903331179788581790520942441258533575339283773426109509143114724072228610146942571254429 : Int) = (1112298896498842412393602657271699899144396414277279352972172143169481525084264110437894934049982269152466270185563741188447380576839033491660926348643 : Int) * 1850672273709 * 1614188401036651868387228631451243812114936600393851290768270194780618280654314865182330718966074854849023019458900410418451823942375766547772876081 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G009082F03LogY) * q11EdgeS005G009082F03LogP6) = N3.frac (1112298896498842412393602657271699899144396414277279352972172143169481525084264110437894934049982269152466270185563741188447380576839033491660926348643) (2987333718341195645912875430225097774142866518291271513189339082807503137903331179788581790520942441258533575339283773426109509143114724072228610146942571254429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1850672273709 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-348350981843 : Int) * (-348350981843 : Int) * (3424987864675239812616681 : Int) = (121348406550982115676649 : Int) * 1850672273709 * 1850672273709 := by decide +kernel
  have hBridge37 : (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) = N3.frac (121348406550982115676649) (3424987864675239812616681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G009082F03LogY ^ 2) = (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogY) := pow_two q11EdgeS005G009082F03LogY
  have hBridge39 : (q11EdgeS005G009082F03LogY ^ 2) = N3.frac (121348406550982115676649) (3424987864675239812616681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3424987864675239812616681 - (121348406550982115676649 : Int) * 1) * (3424987864675239812616681 : Int) = (3303639458124257696940032 : Int) * 1 * 3424987864675239812616681 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G009082F03LogY ^ 2)) = N3.frac (3303639458124257696940032) (3424987864675239812616681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2987333718341195645912875430225097774142866518291271513189339082807503137903331179788581790520942441258533575339283773426109509143114724072228610146942571254429 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3424987864675239812616681 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2881491537031423958659113096878139628294841798322277648397466661277264666531545003998140853409379379181648210727328452252377157066321156477796633624843688869888 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3303639458124257696940032 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1112298896498842412393602657271699899144396414277279352972172143169481525084264110437894934049982269152466270185563741188447380576839033491660926348643 : Int) * 3424987864675239812616681 * (2881491537031423958659113096878139628294841798322277648397466661277264666531545003998140853409379379181648210727328452252377157066321156477796633624843688869888 : Int) = (1112298896498842412393602657271699899144396414277279352972172143169481525084264110437894934049982269152466270185563741188447380576839033491660926348643 : Int) * 2987333718341195645912875430225097774142866518291271513189339082807503137903331179788581790520942441258533575339283773426109509143114724072228610146942571254429 * (3303639458124257696940032 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G009082F03LogY) * q11EdgeS005G009082F03LogP6) / ((1 : Rat) - (q11EdgeS005G009082F03LogY ^ 2))) = N3.frac (1112298896498842412393602657271699899144396414277279352972172143169481525084264110437894934049982269152466270185563741188447380576839033491660926348643) (2881491537031423958659113096878139628294841798322277648397466661277264666531545003998140853409379379181648210727328452252377157066321156477796633624843688869888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2881491537031423958659113096878139628294841798322277648397466661277264666531545003998140853409379379181648210727328452252377157066321156477796633624843688869888 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1440745768515711979329556548439069814147420899161138824198733330638632333265772501999070426704689689590824105363664226126188578533160578238898316812421844434944 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1112298896498842412393602657271699899144396414277279352972172143169481525084264110437894934049982269152466270185563741188447380576839033491660926348643 : Int) * (1440745768515711979329556548439069814147420899161138824198733330638632333265772501999070426704689689590824105363664226126188578533160578238898316812421844434944 : Int) = (1112298896498842412393602657271699899144396414277279352972172143169481525084264110437894934049982269152466270185563741188447380576839033491660926348643 : Int) * 1 * 2881491537031423958659113096878139628294841798322277648397466661277264666531545003998140853409379379181648210727328452252377157066321156477796633624843688869888 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G009082F03LogY) * q11EdgeS005G009082F03LogP6) / ((1 : Rat) - (q11EdgeS005G009082F03LogY ^ 2)))) = N3.frac (1112298896498842412393602657271699899144396414277279352972172143169481525084264110437894934049982269152466270185563741188447380576839033491660926348643) (1440745768515711979329556548439069814147420899161138824198733330638632333265772501999070426704689689590824105363664226126188578533160578238898316812421844434944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G009082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G009082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G009082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G009082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((375580322967 : Int) * 1099511627776 - (751160645933 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G009082F03LogUp - q11EdgeS005G009082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (751160645933 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (751160645933 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (751160645933 : Int) = (1 : Int) * 1099511627776 * (751160645933 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082F03LogUp - q11EdgeS005G009082F03LogDown) / q11EdgeS005G009082F03LogDown) = N3.frac (1) (751160645933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15990650770217657471589265603006099562164806052425122979215280388029945564660153341116174199143760644129541348238482006895303515139505665 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1440745768515711979329556548439069814147420899161138824198733330638632333265772501999070426704689689590824105363664226126188578533160578238898316812421844434944 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (79241017268364158863125610164148839778108149453862635330930333185124778329617487609948873468757932927495325795001532436940371819323831803139407424683201443921920 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-6092467480402277695639564674018109655603315793439516647341785176607906752572945338698808930810914048630321361854953628537413111655051752 : Int) * 1440745768515711979329556548439069814147420899161138824198733330638632333265772501999070426704689689590824105363664226126188578533160578238898316812421844434944 - (1112298896498842412393602657271699899144396414277279352972172143169481525084264110437894934049982269152466270185563741188447380576839033491660926348643 : Int) * 15990650770217657471589265603006099562164806052425122979215280388029945564660153341116174199143760644129541348238482006895303515139505665) * (79241017268364158863125610164148839778108149453862635330930333185124778329617487609948873468757932927495325795001532436940371819323831803139407424683201443921920 : Int) = (-30190974009570202736713843141416661036612250670794669633503606504707842583607788633330325506461769637373275085029447444889320554474090769728585965500758449979461 : Int) * 15990650770217657471589265603006099562164806052425122979215280388029945564660153341116174199143760644129541348238482006895303515139505665 * 1440745768515711979329556548439069814147420899161138824198733330638632333265772501999070426704689689590824105363664226126188578533160578238898316812421844434944 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F03LogY) * q11EdgeS005G009082F03LogP6) / ((1 : Rat) - (q11EdgeS005G009082F03LogY ^ 2))))) = N3.frac (-30190974009570202736713843141416661036612250670794669633503606504707842583607788633330325506461769637373275085029447444889320554474090769728585965500758449979461) (79241017268364158863125610164148839778108149453862635330930333185124778329617487609948873468757932927495325795001532436940371819323831803139407424683201443921920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G009082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (79241017268364158863125610164148839778108149453862635330930333185124778329617487609948873468757932927495325795001532436940371819323831803139407424683201443921920 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1511402459494860818159591868670441432535326947285893160456282294943328444092130424689271420836599978017717853450804375399405895601727138579166553968109158400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-30190974009570202736713843141416661036612250670794669633503606504707842583607788633330325506461769637373275085029447444889320554474090769728585965500758449979461 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 79241017268364158863125610164148839778108149453862635330930333185124778329617487609948873468757932927495325795001532436940371819323831803139407424683201443921920) * (1511402459494860818159591868670441432535326947285893160456282294943328444092130424689271420836599978017717853450804375399405895601727138579166553968109158400000000000000000000 : Int) = (4662274637446834117370296774179609863304737247924691889680328257463542092933035987127889347339726557337009177850759853789256766911764517435549586193183165228917803183040682639 : Int) * 79241017268364158863125610164148839778108149453862635330930333185124778329617487609948873468757932927495325795001532436940371819323831803139407424683201443921920 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F03LogY) * q11EdgeS005G009082F03LogP6) / ((1 : Rat) - (q11EdgeS005G009082F03LogY ^ 2))))) + ((q11EdgeS005G009082F03LogK : Rat) * L2.lo)) = N3.frac (4662274637446834117370296774179609863304737247924691889680328257463542092933035987127889347339726557337009177850759853789256766911764517435549586193183165228917803183040682639) (1511402459494860818159591868670441432535326947285893160456282294943328444092130424689271420836599978017717853450804375399405895601727138579166553968109158400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15990650770217657471589265603006099562164806052425122979215280388029945564660153341116174199143760644129541348238482006895303515139505665 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1440745768515711979329556548439069814147420899161138824198733330638632333265772501999070426704689689590824105363664226126188578533160578238898316812421844434944 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (79241017268364158863125610164148839778108149453862635330930333185124778329617487609948873468757932927495325795001532436940371819323831803139407424683201443921920 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-6092467480402277695639564674018109655603315793439516647341785176607906752572945338698808930810914048630321361854953628537413111655051752 : Int) * 1440745768515711979329556548439069814147420899161138824198733330638632333265772501999070426704689689590824105363664226126188578533160578238898316812421844434944 + (1112298896498842412393602657271699899144396414277279352972172143169481525084264110437894934049982269152466270185563741188447380576839033491660926348643 : Int) * 15990650770217657471589265603006099562164806052425122979215280388029945564660153341116174199143760644129541348238482006895303515139505665) * (79241017268364158863125610164148839778108149453862635330930333185124778329617487609948873468757932927495325795001532436940371819323831803139407424683201443921920 : Int) = (-30190973887217324121841177778120368736725261764911064063002877677768906834964820874061273358293326891875225478258157724477309023744878906276292281418056551628731 : Int) * 15990650770217657471589265603006099562164806052425122979215280388029945564660153341116174199143760644129541348238482006895303515139505665 * 1440745768515711979329556548439069814147420899161138824198733330638632333265772501999070426704689689590824105363664226126188578533160578238898316812421844434944 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F03LogY) * q11EdgeS005G009082F03LogP6) / ((1 : Rat) - (q11EdgeS005G009082F03LogY ^ 2))))) = N3.frac (-30190973887217324121841177778120368736725261764911064063002877677768906834964820874061273358293326891875225478258157724477309023744878906276292281418056551628731) (79241017268364158863125610164148839778108149453862635330930333185124778329617487609948873468757932927495325795001532436940371819323831803139407424683201443921920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (79241017268364158863125610164148839778108149453862635330930333185124778329617487609948873468757932927495325795001532436940371819323831803139407424683201443921920 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (751160645933 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (79241017268364158863125610164148839778108149453862635330930333185124778329617487609948873468757932927495325795001532436940371819323831803139407424683201443921920 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-30190973887217324121841177778120368736725261764911064063002877677768906834964820874061273358293326891875225478258157724477309023744878906276292281418056551628731 : Int) * 751160645933 + (1 : Int) * 79241017268364158863125610164148839778108149453862635330930333185124778329617487609948873468757932927495325795001532436940371819323831803139407424683201443921920) * (79241017268364158863125610164148839778108149453862635330930333185124778329617487609948873468757932927495325795001532436940371819323831803139407424683201443921920 : Int) = (-30190973887111832683095820389869940405344163908540348782172389975213502981637370547939480418331308433780692701550591734878849077615010451732648606217367811522491 : Int) * 79241017268364158863125610164148839778108149453862635330930333185124778329617487609948873468757932927495325795001532436940371819323831803139407424683201443921920 * 751160645933 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F03LogY) * q11EdgeS005G009082F03LogP6) / ((1 : Rat) - (q11EdgeS005G009082F03LogY ^ 2))))) + ((q11EdgeS005G009082F03LogUp - q11EdgeS005G009082F03LogDown) / q11EdgeS005G009082F03LogDown)) = N3.frac (-30190973887111832683095820389869940405344163908540348782172389975213502981637370547939480418331308433780692701550591734878849077615010451732648606217367811522491) (79241017268364158863125610164148839778108149453862635330930333185124778329617487609948873468757932927495325795001532436940371819323831803139407424683201443921920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G009082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (79241017268364158863125610164148839778108149453862635330930333185124778329617487609948873468757932927495325795001532436940371819323831803139407424683201443921920 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1511402459494860818159591868670441432535326947285893160456282294943328444092130424689271420836599978017717853450804375399405895601727138579166553968109158400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-30190973887111832683095820389869940405344163908540348782172389975213502981637370547939480418331308433780692701550591734878849077615010451732648606217367811522491 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 79241017268364158863125610164148839778108149453862635330930333185124778329617487609948873468757932927495325795001532436940371819323831803139407424683201443921920) * (1511402459494860818159591868670441432535326947285893160456282294943328444092130424689271420836599978017717853450804375399405895601727138579166553968109158400000000000000000000 : Int) = (4662274639782542164360009066619805737053205929509528182905077961381305855953075922264998512145683371943529387178889533939249673593475485075103404292777468311816268093994509681 : Int) * 79241017268364158863125610164148839778108149453862635330930333185124778329617487609948873468757932927495325795001532436940371819323831803139407424683201443921920 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F03LogY) * q11EdgeS005G009082F03LogP6) / ((1 : Rat) - (q11EdgeS005G009082F03LogY ^ 2))))) + ((q11EdgeS005G009082F03LogUp - q11EdgeS005G009082F03LogDown) / q11EdgeS005G009082F03LogDown)) + ((q11EdgeS005G009082F03LogK : Rat) * L2.hi)) = N3.frac (4662274639782542164360009066619805737053205929509528182905077961381305855953075922264998512145683371943529387178889533939249673593475485075103404292777468311816268093994509681) (1511402459494860818159591868670441432535326947285893160456282294943328444092130424689271420836599978017717853450804375399405895601727138579166553968109158400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1511402459494860818159591868670441432535326947285893160456282294943328444092130424689271420836599978017717853450804375399405895601727138579166553968109158400000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3391700961947 : Int) * 1511402459494860818159591868670441432535326947285893160456282294943328444092130424689271420836599978017717853450804375399405895601727138579166553968109158400000000000000000000 ≤ (4662274637446834117370296774179609863304737247924691889680328257463542092933035987127889347339726557337009177850759853789256766911764517435549586193183165228917803183040682639 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (4662274637446834117370296774179609863304737247924691889680328257463542092933035987127889347339726557337009177850759853789256766911764517435549586193183165228917803183040682639 : Int) * 1099511627776 < ((3391700961947 : Int)+1) * 1511402459494860818159591868670441432535326947285893160456282294943328444092130424689271420836599978017717853450804375399405895601727138579166553968109158400000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F03LogY) * q11EdgeS005G009082F03LogP6) / ((1 : Rat) - (q11EdgeS005G009082F03LogY ^ 2))))) + ((q11EdgeS005G009082F03LogK : Rat) * L2.lo))) = N3.frac (3391700961947) 1099511627776 := root129_rdn_cert (3391700961947 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1511402459494860818159591868670441432535326947285893160456282294943328444092130424689271420836599978017717853450804375399405895601727138579166553968109158400000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3391700963647 : Int)-1) * 1511402459494860818159591868670441432535326947285893160456282294943328444092130424689271420836599978017717853450804375399405895601727138579166553968109158400000000000000000000 < (4662274639782542164360009066619805737053205929509528182905077961381305855953075922264998512145683371943529387178889533939249673593475485075103404292777468311816268093994509681 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (4662274639782542164360009066619805737053205929509528182905077961381305855953075922264998512145683371943529387178889533939249673593475485075103404292777468311816268093994509681 : Int) * 1099511627776 ≤ (3391700963647 : Int) * 1511402459494860818159591868670441432535326947285893160456282294943328444092130424689271420836599978017717853450804375399405895601727138579166553968109158400000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F03LogY) * q11EdgeS005G009082F03LogP6) / ((1 : Rat) - (q11EdgeS005G009082F03LogY ^ 2))))) + ((q11EdgeS005G009082F03LogUp - q11EdgeS005G009082F03LogDown) / q11EdgeS005G009082F03LogDown)) + ((q11EdgeS005G009082F03LogK : Rat) * L2.hi))) = N3.frac (3391700963647) 1099511627776 := root129_rup_cert (3391700963647 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G009082F03LogPositive.lo = N3.frac (3391700961947) (1099511627776) := by simp only [q11EdgeS005G009082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G009082F03LogPositive.hi = N3.frac (3391700963647) (1099511627776) := by simp only [q11EdgeS005G009082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3391700961947 : Int) * 1099511627776 = (3391700961947 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F03LogY) * q11EdgeS005G009082F03LogP6) / ((1 : Rat) - (q11EdgeS005G009082F03LogY ^ 2))))) + ((q11EdgeS005G009082F03LogK : Rat) * L2.lo))) = q11EdgeS005G009082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3391700963647 : Int) * 1099511627776 = (3391700963647 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G009082F03LogY * q11EdgeS005G009082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F03LogY) * q11EdgeS005G009082F03LogP6) / ((1 : Rat) - (q11EdgeS005G009082F03LogY ^ 2))))) + ((q11EdgeS005G009082F03LogUp - q11EdgeS005G009082F03LogDown) / q11EdgeS005G009082F03LogDown)) + ((q11EdgeS005G009082F03LogK : Rat) * L2.hi))) = q11EdgeS005G009082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G009082F03LogValue : QI := ⟨((3391700961947 : Rat) / 1099511627776), ((3391700963647 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G009082F03LogValue_exact : logI q11EdgeS005G009082F03LogArgument = q11EdgeS005G009082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G009082F03LogArgument q11EdgeS005G009082F03LogK q11EdgeS005G009082F03LogPositive q11EdgeS005G009082F03LogValue q11EdgeS005G009082F03LogK_exact q11EdgeS005G009082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F03LogArgument = N3.frac (621860129558841770347137985395348676725321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28445248654619148752787401572908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28445248654619148752787401572908025000000 < (621860129558841770347137985395348676725321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G009082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082F03LogPositive.lo = N3.frac (3391700961947) (1099511627776) := by simp only [q11EdgeS005G009082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G009082F03LogPositive.hi = N3.frac (3391700963647) (1099511627776) := by simp only [q11EdgeS005G009082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G009082F03LogValue.lo = N3.frac (3391700961947) (1099511627776) := by simp only [q11EdgeS005G009082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G009082F03LogValue.hi = N3.frac (3391700963647) (1099511627776) := by simp only [q11EdgeS005G009082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3391700961947 : Int) * 1099511627776 = (3391700961947 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082F03LogPositive.lo = q11EdgeS005G009082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3391700963647 : Int) * 1099511627776 = (3391700963647 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G009082F03LogPositive.hi = q11EdgeS005G009082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G009082F03AtanMagnitude : Rat := ((254900746385948024287 : Rat) / 64196413006250000000)
def q11EdgeS005G009082F03AtanReduced : Rat := ((64196413006250000000 : Rat) / 254900746385948024287)
def q11EdgeS005G009082F03AtanRatio : Rat := ((1884905639051975713 : Rat) / 1083799398550042097148)
def q11EdgeS005G009082F03AtanDown : Rat := ((1912231793 : Rat) / 1099511627776)
def q11EdgeS005G009082F03AtanUp : Rat := ((956115897 : Rat) / 549755813888)
def q11EdgeS005G009082F03AtanIndex : Nat := 1
theorem q11EdgeS005G009082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G009082F03AtanArgument = q11EdgeS005G009082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G009082F03AtanArgument = N3.frac (254900746385948024287) (64196413006250000000) := by simp only [q11EdgeS005G009082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (64196413006250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 64196413006250000000 ≤ (254900746385948024287 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G009082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082F03AtanMagnitude = N3.frac (254900746385948024287) (64196413006250000000) := by simp only [q11EdgeS005G009082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (254900746385948024287 : Int) * 64196413006250000000 = (254900746385948024287 : Int) * 64196413006250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082F03AtanArgument = q11EdgeS005G009082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G009082F03AtanMagnitude = q11EdgeS005G009082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G009082F03AtanMagnitude = N3.frac (254900746385948024287) (64196413006250000000) := by simp only [q11EdgeS005G009082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (64196413006250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 64196413006250000000 < (254900746385948024287 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G009082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (254900746385948024287 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (254900746385948024287 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 64196413006250000000 * (254900746385948024287 : Int) = (64196413006250000000 : Int) * 1 * (254900746385948024287 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G009082F03AtanMagnitude) = N3.frac (64196413006250000000) (254900746385948024287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G009082F03AtanReduced = N3.frac (64196413006250000000) (254900746385948024287) := by simp only [q11EdgeS005G009082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (254900746385948024287 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (254900746385948024287 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (64196413006250000000 : Int) * 254900746385948024287 = (64196413006250000000 : Int) * 254900746385948024287 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G009082F03AtanMagnitude) = q11EdgeS005G009082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G009082F03AtanIndex_exact : atIdx q11EdgeS005G009082F03AtanReduced = q11EdgeS005G009082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G009082F03AtanReduced = N3.frac (64196413006250000000) (254900746385948024287) := by simp only [q11EdgeS005G009082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (254900746385948024287 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 254900746385948024287 ≤ (64196413006250000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (254900746385948024287 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (64196413006250000000 : Int) * 8 < (3 : Int) * 254900746385948024287 := by decide +kernel
  have hBridge25 : q11EdgeS005G009082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G009082F03AtanIndex]
theorem q11EdgeS005G009082F03AtanRatio_exact : (q11EdgeS005G009082F03AtanReduced - (q11EdgeS005G009082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G009082F03AtanReduced * ((q11EdgeS005G009082F03AtanIndex : Rat) / 4)) = q11EdgeS005G009082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G009082F03AtanReduced = N3.frac (64196413006250000000) (254900746385948024287) := by simp only [q11EdgeS005G009082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G009082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G009082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G009082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G009082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (254900746385948024287 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1019602985543792097148 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((64196413006250000000 : Int) * 4 - (1 : Int) * 254900746385948024287) * (1019602985543792097148 : Int) = (1884905639051975713 : Int) * 254900746385948024287 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G009082F03AtanReduced - ((q11EdgeS005G009082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1884905639051975713) (1019602985543792097148) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (254900746385948024287 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (254900746385948024287 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64196413006250000000 : Int) * (1 : Int) * (254900746385948024287 : Int) = (16049103251562500000 : Int) * 254900746385948024287 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082F03AtanReduced * ((q11EdgeS005G009082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (16049103251562500000) (254900746385948024287) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (254900746385948024287 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (254900746385948024287 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 254900746385948024287 + (16049103251562500000 : Int) * 1) * (254900746385948024287 : Int) = (270949849637510524287 : Int) * 1 * 254900746385948024287 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G009082F03AtanReduced * ((q11EdgeS005G009082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (270949849637510524287) (254900746385948024287) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1019602985543792097148 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (254900746385948024287 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1083799398550042097148 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (270949849637510524287 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1884905639051975713 : Int) * 254900746385948024287 * (1083799398550042097148 : Int) = (1884905639051975713 : Int) * 1019602985543792097148 * (270949849637510524287 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G009082F03AtanReduced - ((q11EdgeS005G009082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082F03AtanReduced * ((q11EdgeS005G009082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1884905639051975713) (1083799398550042097148) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G009082F03AtanRatio = N3.frac (1884905639051975713) (1083799398550042097148) := by simp only [q11EdgeS005G009082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1083799398550042097148 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1083799398550042097148 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1884905639051975713 : Int) * 1083799398550042097148 = (1884905639051975713 : Int) * 1083799398550042097148 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G009082F03AtanReduced - ((q11EdgeS005G009082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082F03AtanReduced * ((q11EdgeS005G009082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G009082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G009082F03AtanDown_exact : rdn q11EdgeS005G009082F03AtanRatio = q11EdgeS005G009082F03AtanDown := by
  have hBridge1 : q11EdgeS005G009082F03AtanRatio = N3.frac (1884905639051975713) (1083799398550042097148) := by simp only [q11EdgeS005G009082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1083799398550042097148 : Nat) := by decide +kernel
  have hInt3 : (1912231793 : Int) * 1083799398550042097148 ≤ (1884905639051975713 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1884905639051975713 : Int) * 1099511627776 < ((1912231793 : Int)+1) * 1083799398550042097148 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G009082F03AtanRatio) = N3.frac (1912231793) 1099511627776 := root129_rdn_cert (1912231793 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082F03AtanDown = N3.frac (1912231793) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1912231793 : Int) * 1099511627776 = (1912231793 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G009082F03AtanRatio) = q11EdgeS005G009082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G009082F03AtanUp_exact : rup q11EdgeS005G009082F03AtanRatio = q11EdgeS005G009082F03AtanUp := by
  have hBridge1 : q11EdgeS005G009082F03AtanRatio = N3.frac (1884905639051975713) (1083799398550042097148) := by simp only [q11EdgeS005G009082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1083799398550042097148 : Nat) := by decide +kernel
  have hInt3 : ((1912231794 : Int)-1) * 1083799398550042097148 < (1884905639051975713 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1884905639051975713 : Int) * 1099511627776 ≤ (1912231794 : Int) * 1083799398550042097148 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G009082F03AtanRatio) = N3.frac (1912231794) 1099511627776 := root129_rup_cert (1912231794 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082F03AtanUp = N3.frac (956115897) (549755813888) := by simp only [q11EdgeS005G009082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1912231794 : Int) * 549755813888 = (956115897 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G009082F03AtanRatio) = q11EdgeS005G009082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G009082F03AtanH0 : Rat := ((8947486806442460906805659224034103443177294287338135130087581415049422185046243829990907400843244656964322138195636515277733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G009082F03AtanH1 : Rat := ((2467060549228551686219839596744792313944456012891619134473381075330509354001749185400088415901248443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G009082F03AtanH2 : Rat := ((1224422370532820058106955163537658398382483611709162564257641442327662506213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G009082F03AtanH3 : Rat := ((144688321710791393216271502230669838079142699789439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G009082F03AtanH4 : Rat := ((13298151106087049481814295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G009082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082F03AtanP1 : Rat := ((3656630430159994849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G009082F03AtanP2 : Rat := ((13370946102772068967018908491706532801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G009082F03AtanP3 : Rat := ((48892608399425537241560162831955286714205138897809542049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G009082F03AtanP4 : Rat := ((178782199683235579494669372604789972575251322628697989153717015180888905601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G009082F03AtanP5 : Rat := ((653740431732659811881099175028360500052357559560736134920320403160462918302611066567407249249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G009082F03AtanP6 : Rat := ((2390487156099576594622764500226883985964154354453766623986157695781837169887208961849062587707669318235099118401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G009082F03AtanH6_exact : hsum (-q11EdgeS005G009082F03AtanDown ^ 2) 6 0 = q11EdgeS005G009082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G009082F03AtanDown = N3.frac (1912231793) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1912231793 : Int) * (1912231793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3656630430159994849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F03AtanDown ^ 2) = (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) := pow_two q11EdgeS005G009082F03AtanDown
  have hBridge8 : (q11EdgeS005G009082F03AtanDown ^ 2) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F03AtanDown ^ 2)) = N3.frac (-3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G009082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G009082F03AtanH5_exact : hsum (-q11EdgeS005G009082F03AtanDown ^ 2) 5 1 = q11EdgeS005G009082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G009082F03AtanDown = N3.frac (1912231793) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1912231793 : Int) * (1912231793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3656630430159994849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F03AtanDown ^ 2) = (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) := pow_two q11EdgeS005G009082F03AtanDown
  have hBridge8 : (q11EdgeS005G009082F03AtanDown ^ 2) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F03AtanDown ^ 2)) = N3.frac (-3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3656630430159994849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F03AtanDown ^ 2)) * q11EdgeS005G009082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082F03AtanDown ^ 2)) * q11EdgeS005G009082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082F03AtanDown ^ 2)) * q11EdgeS005G009082F03AtanH6)) = q11EdgeS005G009082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F03AtanDown ^ 2) 5 0 q11EdgeS005G009082F03AtanH6 q11EdgeS005G009082F03AtanH5 q11EdgeS005G009082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9fee8449eb81ee60 : q11EdgeS005G009082F03AtanH4 = N3.frac (13298151106087049481814295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G009082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F03AtanH4_exact : hsum (-q11EdgeS005G009082F03AtanDown ^ 2) 4 2 = q11EdgeS005G009082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G009082F03AtanDown = N3.frac (1912231793) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1912231793 : Int) * (1912231793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3656630430159994849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F03AtanDown ^ 2) = (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) := pow_two q11EdgeS005G009082F03AtanDown
  have hBridge8 : (q11EdgeS005G009082F03AtanDown ^ 2) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F03AtanDown ^ 2)) = N3.frac (-3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F03AtanH4 = N3.frac (13298151106087049481814295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9fee8449eb81ee60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3656630430159994849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3656630430159994849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F03AtanDown ^ 2)) * q11EdgeS005G009082F03AtanH5) = N3.frac (-3656630430159994849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3656630430159994849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298151106087049481814295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082F03AtanDown ^ 2)) * q11EdgeS005G009082F03AtanH5)) = N3.frac (13298151106087049481814295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298151106087049481814295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298151106087049481814295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082F03AtanDown ^ 2)) * q11EdgeS005G009082F03AtanH5)) = q11EdgeS005G009082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F03AtanDown ^ 2) 4 1 q11EdgeS005G009082F03AtanH5 q11EdgeS005G009082F03AtanH4 q11EdgeS005G009082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cea261805a14a5be : q11EdgeS005G009082F03AtanH3 = N3.frac (144688321710791393216271502230669838079142699789439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G009082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F03AtanH3_exact : hsum (-q11EdgeS005G009082F03AtanDown ^ 2) 3 3 = q11EdgeS005G009082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G009082F03AtanDown = N3.frac (1912231793) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1912231793 : Int) * (1912231793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3656630430159994849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F03AtanDown ^ 2) = (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) := pow_two q11EdgeS005G009082F03AtanDown
  have hBridge8 : (q11EdgeS005G009082F03AtanDown ^ 2) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F03AtanDown ^ 2)) = N3.frac (-3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F03AtanH3 = N3.frac (144688321710791393216271502230669838079142699789439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cea261805a14a5be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F03AtanH4 = N3.frac (13298151106087049481814295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9fee8449eb81ee60
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3656630430159994849 : Int) * (13298151106087049481814295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-48626423999383699042315463168695256374566455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F03AtanDown ^ 2)) * q11EdgeS005G009082F03AtanH4) = N3.frac (-48626423999383699042315463168695256374566455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-48626423999383699042315463168695256374566455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688321710791393216271502230669838079142699789439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082F03AtanDown ^ 2)) * q11EdgeS005G009082F03AtanH4)) = N3.frac (144688321710791393216271502230669838079142699789439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688321710791393216271502230669838079142699789439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688321710791393216271502230669838079142699789439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082F03AtanDown ^ 2)) * q11EdgeS005G009082F03AtanH4)) = q11EdgeS005G009082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F03AtanDown ^ 2) 3 2 q11EdgeS005G009082F03AtanH4 q11EdgeS005G009082F03AtanH3 q11EdgeS005G009082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b6e7b2bf462d4715 : q11EdgeS005G009082F03AtanH2 = N3.frac (1224422370532820058106955163537658398382483611709162564257641442327662506213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G009082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F03AtanH2_exact : hsum (-q11EdgeS005G009082F03AtanDown ^ 2) 2 4 = q11EdgeS005G009082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G009082F03AtanDown = N3.frac (1912231793) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1912231793 : Int) * (1912231793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3656630430159994849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F03AtanDown ^ 2) = (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) := pow_two q11EdgeS005G009082F03AtanDown
  have hBridge8 : (q11EdgeS005G009082F03AtanDown ^ 2) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F03AtanDown ^ 2)) = N3.frac (-3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F03AtanH2 = N3.frac (1224422370532820058106955163537658398382483611709162564257641442327662506213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b6e7b2bf462d4715
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F03AtanH3 = N3.frac (144688321710791393216271502230669838079142699789439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cea261805a14a5be
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3656630430159994849 : Int) * (144688321710791393216271502230669838079142699789439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-529071720056458854000895436826617192545765128274744126331033624599711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F03AtanDown ^ 2)) * q11EdgeS005G009082F03AtanH3) = N3.frac (-529071720056458854000895436826617192545765128274744126331033624599711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-529071720056458854000895436826617192545765128274744126331033624599711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224422370532820058106955163537658398382483611709162564257641442327662506213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082F03AtanDown ^ 2)) * q11EdgeS005G009082F03AtanH3)) = N3.frac (1224422370532820058106955163537658398382483611709162564257641442327662506213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224422370532820058106955163537658398382483611709162564257641442327662506213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224422370532820058106955163537658398382483611709162564257641442327662506213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082F03AtanDown ^ 2)) * q11EdgeS005G009082F03AtanH3)) = q11EdgeS005G009082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F03AtanDown ^ 2) 2 3 q11EdgeS005G009082F03AtanH3 q11EdgeS005G009082F03AtanH2 q11EdgeS005G009082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5ab20eef8625b989 : q11EdgeS005G009082F03AtanH1 = N3.frac (2467060549228551686219839596744792313944456012891619134473381075330509354001749185400088415901248443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G009082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F03AtanH1_exact : hsum (-q11EdgeS005G009082F03AtanDown ^ 2) 1 5 = q11EdgeS005G009082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G009082F03AtanDown = N3.frac (1912231793) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1912231793 : Int) * (1912231793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3656630430159994849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F03AtanDown ^ 2) = (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) := pow_two q11EdgeS005G009082F03AtanDown
  have hBridge8 : (q11EdgeS005G009082F03AtanDown ^ 2) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F03AtanDown ^ 2)) = N3.frac (-3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F03AtanH1 = N3.frac (2467060549228551686219839596744792313944456012891619134473381075330509354001749185400088415901248443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ab20eef8625b989
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F03AtanH2 = N3.frac (1224422370532820058106955163537658398382483611709162564257641442327662506213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b6e7b2bf462d4715
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3656630430159994849 : Int) * (1224422370532820058106955163537658398382483611709162564257641442327662506213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4477260099458946410473881040378421667710430314814815451981704154429274890649876432794510496837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F03AtanDown ^ 2)) * q11EdgeS005G009082F03AtanH2) = N3.frac (-4477260099458946410473881040378421667710430314814815451981704154429274890649876432794510496837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4477260099458946410473881040378421667710430314814815451981704154429274890649876432794510496837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467060549228551686219839596744792313944456012891619134473381075330509354001749185400088415901248443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082F03AtanDown ^ 2)) * q11EdgeS005G009082F03AtanH2)) = N3.frac (2467060549228551686219839596744792313944456012891619134473381075330509354001749185400088415901248443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467060549228551686219839596744792313944456012891619134473381075330509354001749185400088415901248443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467060549228551686219839596744792313944456012891619134473381075330509354001749185400088415901248443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082F03AtanDown ^ 2)) * q11EdgeS005G009082F03AtanH2)) = q11EdgeS005G009082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F03AtanDown ^ 2) 1 4 q11EdgeS005G009082F03AtanH2 q11EdgeS005G009082F03AtanH1 q11EdgeS005G009082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9413a652d9ce2381 : q11EdgeS005G009082F03AtanH0 = N3.frac (8947486806442460906805659224034103443177294287338135130087581415049422185046243829990907400843244656964322138195636515277733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G009082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F03AtanH0_exact : hsum (-q11EdgeS005G009082F03AtanDown ^ 2) 0 6 = q11EdgeS005G009082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G009082F03AtanDown = N3.frac (1912231793) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1912231793 : Int) * (1912231793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3656630430159994849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F03AtanDown ^ 2) = (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) := pow_two q11EdgeS005G009082F03AtanDown
  have hBridge8 : (q11EdgeS005G009082F03AtanDown ^ 2) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F03AtanDown ^ 2)) = N3.frac (-3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F03AtanH0 = N3.frac (8947486806442460906805659224034103443177294287338135130087581415049422185046243829990907400843244656964322138195636515277733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9413a652d9ce2381
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F03AtanH1 = N3.frac (2467060549228551686219839596744792313944456012891619134473381075330509354001749185400088415901248443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ab20eef8625b989
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3656630430159994849 : Int) * (2467060549228551686219839596744792313944456012891619134473381075330509354001749185400088415901248443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-9021128677356352100706956332701375136284815124341870653255363921825242110909400813748272432928961082352689933549270107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F03AtanDown ^ 2)) * q11EdgeS005G009082F03AtanH1) = N3.frac (-9021128677356352100706956332701375136284815124341870653255363921825242110909400813748272432928961082352689933549270107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-9021128677356352100706956332701375136284815124341870653255363921825242110909400813748272432928961082352689933549270107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947486806442460906805659224034103443177294287338135130087581415049422185046243829990907400843244656964322138195636515277733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082F03AtanDown ^ 2)) * q11EdgeS005G009082F03AtanH1)) = N3.frac (8947486806442460906805659224034103443177294287338135130087581415049422185046243829990907400843244656964322138195636515277733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947486806442460906805659224034103443177294287338135130087581415049422185046243829990907400843244656964322138195636515277733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947486806442460906805659224034103443177294287338135130087581415049422185046243829990907400843244656964322138195636515277733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082F03AtanDown ^ 2)) * q11EdgeS005G009082F03AtanH1)) = q11EdgeS005G009082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F03AtanDown ^ 2) 0 5 q11EdgeS005G009082F03AtanH1 q11EdgeS005G009082F03AtanH0 q11EdgeS005G009082F03AtanH1_exact hBridge33
theorem q11EdgeS005G009082F03AtanP0_exact : (q11EdgeS005G009082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G009082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G009082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_531527f41ae5eb46 : q11EdgeS005G009082F03AtanP1 = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G009082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F03AtanP1_exact : (q11EdgeS005G009082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G009082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G009082F03AtanP1 = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_531527f41ae5eb46
  have hBridge2 : q11EdgeS005G009082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F03AtanDown = N3.frac (1912231793) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1912231793 : Int) * (1912231793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3656630430159994849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F03AtanDown ^ 2) = (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) := pow_two q11EdgeS005G009082F03AtanDown
  have hBridge10 : (q11EdgeS005G009082F03AtanDown ^ 2) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3656630430159994849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3656630430159994849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F03AtanP0 * (q11EdgeS005G009082F03AtanDown ^ 2)) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3656630430159994849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3656630430159994849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F03AtanP0 * (q11EdgeS005G009082F03AtanDown ^ 2)) = q11EdgeS005G009082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F03AtanDown ^ 2) 0 q11EdgeS005G009082F03AtanP0 q11EdgeS005G009082F03AtanP1 q11EdgeS005G009082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cecca160cb2b4748 : q11EdgeS005G009082F03AtanP2 = N3.frac (13370946102772068967018908491706532801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G009082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F03AtanP2_exact : (q11EdgeS005G009082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G009082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G009082F03AtanP2 = N3.frac (13370946102772068967018908491706532801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cecca160cb2b4748
  have hBridge2 : q11EdgeS005G009082F03AtanP1 = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_531527f41ae5eb46
  have hBridge3 : q11EdgeS005G009082F03AtanDown = N3.frac (1912231793) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1912231793 : Int) * (1912231793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3656630430159994849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F03AtanDown ^ 2) = (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) := pow_two q11EdgeS005G009082F03AtanDown
  have hBridge10 : (q11EdgeS005G009082F03AtanDown ^ 2) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3656630430159994849 : Int) * (3656630430159994849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (13370946102772068967018908491706532801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F03AtanP1 * (q11EdgeS005G009082F03AtanDown ^ 2)) = N3.frac (13370946102772068967018908491706532801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13370946102772068967018908491706532801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (13370946102772068967018908491706532801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F03AtanP1 * (q11EdgeS005G009082F03AtanDown ^ 2)) = q11EdgeS005G009082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F03AtanDown ^ 2) 1 q11EdgeS005G009082F03AtanP1 q11EdgeS005G009082F03AtanP2 q11EdgeS005G009082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_76b146f8dba7389a : q11EdgeS005G009082F03AtanP3 = N3.frac (48892608399425537241560162831955286714205138897809542049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G009082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F03AtanP3_exact : (q11EdgeS005G009082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G009082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G009082F03AtanP3 = N3.frac (48892608399425537241560162831955286714205138897809542049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_76b146f8dba7389a
  have hBridge2 : q11EdgeS005G009082F03AtanP2 = N3.frac (13370946102772068967018908491706532801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cecca160cb2b4748
  have hBridge3 : q11EdgeS005G009082F03AtanDown = N3.frac (1912231793) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1912231793 : Int) * (1912231793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3656630430159994849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F03AtanDown ^ 2) = (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) := pow_two q11EdgeS005G009082F03AtanDown
  have hBridge10 : (q11EdgeS005G009082F03AtanDown ^ 2) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13370946102772068967018908491706532801 : Int) * (3656630430159994849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (48892608399425537241560162831955286714205138897809542049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F03AtanP2 * (q11EdgeS005G009082F03AtanDown ^ 2)) = N3.frac (48892608399425537241560162831955286714205138897809542049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48892608399425537241560162831955286714205138897809542049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (48892608399425537241560162831955286714205138897809542049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F03AtanP2 * (q11EdgeS005G009082F03AtanDown ^ 2)) = q11EdgeS005G009082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F03AtanDown ^ 2) 2 q11EdgeS005G009082F03AtanP2 q11EdgeS005G009082F03AtanP3 q11EdgeS005G009082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3d5628794f63cc36 : q11EdgeS005G009082F03AtanP4 = N3.frac (178782199683235579494669372604789972575251322628697989153717015180888905601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G009082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F03AtanP4_exact : (q11EdgeS005G009082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G009082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G009082F03AtanP4 = N3.frac (178782199683235579494669372604789972575251322628697989153717015180888905601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3d5628794f63cc36
  have hBridge2 : q11EdgeS005G009082F03AtanP3 = N3.frac (48892608399425537241560162831955286714205138897809542049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_76b146f8dba7389a
  have hBridge3 : q11EdgeS005G009082F03AtanDown = N3.frac (1912231793) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1912231793 : Int) * (1912231793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3656630430159994849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F03AtanDown ^ 2) = (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) := pow_two q11EdgeS005G009082F03AtanDown
  have hBridge10 : (q11EdgeS005G009082F03AtanDown ^ 2) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48892608399425537241560162831955286714205138897809542049 : Int) * (3656630430159994849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (178782199683235579494669372604789972575251322628697989153717015180888905601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F03AtanP3 * (q11EdgeS005G009082F03AtanDown ^ 2)) = N3.frac (178782199683235579494669372604789972575251322628697989153717015180888905601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178782199683235579494669372604789972575251322628697989153717015180888905601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (178782199683235579494669372604789972575251322628697989153717015180888905601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F03AtanP3 * (q11EdgeS005G009082F03AtanDown ^ 2)) = q11EdgeS005G009082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F03AtanDown ^ 2) 3 q11EdgeS005G009082F03AtanP3 q11EdgeS005G009082F03AtanP4 q11EdgeS005G009082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_43a5cba4b016b63a : q11EdgeS005G009082F03AtanP5 = N3.frac (653740431732659811881099175028360500052357559560736134920320403160462918302611066567407249249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G009082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F03AtanP5_exact : (q11EdgeS005G009082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G009082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G009082F03AtanP5 = N3.frac (653740431732659811881099175028360500052357559560736134920320403160462918302611066567407249249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43a5cba4b016b63a
  have hBridge2 : q11EdgeS005G009082F03AtanP4 = N3.frac (178782199683235579494669372604789972575251322628697989153717015180888905601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3d5628794f63cc36
  have hBridge3 : q11EdgeS005G009082F03AtanDown = N3.frac (1912231793) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1912231793 : Int) * (1912231793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3656630430159994849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F03AtanDown ^ 2) = (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) := pow_two q11EdgeS005G009082F03AtanDown
  have hBridge10 : (q11EdgeS005G009082F03AtanDown ^ 2) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (178782199683235579494669372604789972575251322628697989153717015180888905601 : Int) * (3656630430159994849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (653740431732659811881099175028360500052357559560736134920320403160462918302611066567407249249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F03AtanP4 * (q11EdgeS005G009082F03AtanDown ^ 2)) = N3.frac (653740431732659811881099175028360500052357559560736134920320403160462918302611066567407249249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (653740431732659811881099175028360500052357559560736134920320403160462918302611066567407249249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (653740431732659811881099175028360500052357559560736134920320403160462918302611066567407249249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F03AtanP4 * (q11EdgeS005G009082F03AtanDown ^ 2)) = q11EdgeS005G009082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F03AtanDown ^ 2) 4 q11EdgeS005G009082F03AtanP4 q11EdgeS005G009082F03AtanP5 q11EdgeS005G009082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_285141f0a9499c6e : q11EdgeS005G009082F03AtanP6 = N3.frac (2390487156099576594622764500226883985964154354453766623986157695781837169887208961849062587707669318235099118401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G009082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F03AtanP6_exact : (q11EdgeS005G009082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G009082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G009082F03AtanP6 = N3.frac (2390487156099576594622764500226883985964154354453766623986157695781837169887208961849062587707669318235099118401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_285141f0a9499c6e
  have hBridge2 : q11EdgeS005G009082F03AtanP5 = N3.frac (653740431732659811881099175028360500052357559560736134920320403160462918302611066567407249249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43a5cba4b016b63a
  have hBridge3 : q11EdgeS005G009082F03AtanDown = N3.frac (1912231793) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1912231793 : Int) * (1912231793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3656630430159994849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F03AtanDown ^ 2) = (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanDown) := pow_two q11EdgeS005G009082F03AtanDown
  have hBridge10 : (q11EdgeS005G009082F03AtanDown ^ 2) = N3.frac (3656630430159994849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (653740431732659811881099175028360500052357559560736134920320403160462918302611066567407249249 : Int) * (3656630430159994849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2390487156099576594622764500226883985964154354453766623986157695781837169887208961849062587707669318235099118401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F03AtanP5 * (q11EdgeS005G009082F03AtanDown ^ 2)) = N3.frac (2390487156099576594622764500226883985964154354453766623986157695781837169887208961849062587707669318235099118401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2390487156099576594622764500226883985964154354453766623986157695781837169887208961849062587707669318235099118401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2390487156099576594622764500226883985964154354453766623986157695781837169887208961849062587707669318235099118401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F03AtanP5 * (q11EdgeS005G009082F03AtanDown ^ 2)) = q11EdgeS005G009082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F03AtanDown ^ 2) 5 q11EdgeS005G009082F03AtanP5 q11EdgeS005G009082F03AtanP6 q11EdgeS005G009082F03AtanP5_exact hBridge19
def q11EdgeS005G009082F03AtanSeries : QI := ⟨((268896163942909269128041234728239560112302255243722119587212365956981093038695841057518277577980553776173452103625905771005842097186876810805223045766599046727 : Rat) / (45045 * 2 ^ 520)), ((268896164083528432577025104790823639006512628202893892792475205324662488277747195607628570767347207043230073422240291997719327333404214475631660056146654366137 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G009082F03AtanShifted : QI := ⟨((3637851382945751667866480502664923712500609036206170194104243061887318386145642008740974412618435387750044023616018745680834700773212511935323382963301142359390901728071253399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3637851382959162156353553321484271799192042951769161634941832759960003302394461833061683935427036201628572363033687050758927828747040502745251189527615726284633077507830973033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G009082F03AtanPositive : QI := ⟨((19523521595501334773619415306381126657737389862162764922945949566712613851790239819546922012272851149858104462964166043651301386712691592661852582450999217858851842224315039127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19523521595514745262180213065166815599696195842672555965689338585267303694760197073705576708510976246398991253036244525108825360029782555171085484675868505549137609766706479721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G009082F03AtanValue : QI := ⟨((1455839707647 : Rat) / 1099511627776), ((1455839707649 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5e9820c2be23ea26 : q11EdgeS005G009082F03AtanSeries.lo = N3.frac (268896163942909269128041234728239560112302255243722119587212365956981093038695841057518277577980553776173452103625905771005842097186876810805223045766599046727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98d589695a3028c2 : q11EdgeS005G009082F03AtanSeries.hi = N3.frac (268896164083528432577025104790823639006512628202893892792475205324662488277747195607628570767347207043230073422240291997719327333404214475631660056146654366137) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F03AtanSeries_exact : atser q11EdgeS005G009082F03AtanRatio = q11EdgeS005G009082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G009082F03AtanRatio q11EdgeS005G009082F03AtanDown q11EdgeS005G009082F03AtanUp q11EdgeS005G009082F03AtanH0 q11EdgeS005G009082F03AtanP6 q11EdgeS005G009082F03AtanSeries
    q11EdgeS005G009082F03AtanDown_exact q11EdgeS005G009082F03AtanUp_exact q11EdgeS005G009082F03AtanH0_exact q11EdgeS005G009082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F03AtanDown = N3.frac (1912231793) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082F03AtanUp = N3.frac (956115897) (549755813888) := by simp only [q11EdgeS005G009082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082F03AtanH0 = N3.frac (8947486806442460906805659224034103443177294287338135130087581415049422185046243829990907400843244656964322138195636515277733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9413a652d9ce2381
  have hBridge7 : q11EdgeS005G009082F03AtanP6 = N3.frac (2390487156099576594622764500226883985964154354453766623986157695781837169887208961849062587707669318235099118401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_285141f0a9499c6e
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (1912231793 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G009082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1912231793 : Int) * (8947486806442460906805659224034103443177294287338135130087581415049422185046243829990907400843244656964322138195636515277733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (17109668738727310971153391640521722320294391071965259337083664056333433768524956626938700032811447442324555659351435798385811267565269 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanH0) = N3.frac (17109668738727310971153391640521722320294391071965259337083664056333433768524956626938700032811447442324555659351435798385811267565269) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1912231793 : Int) * (2390487156099576594622764500226883985964154354453766623986157695781837169887208961849062587707669318235099118401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4571165540651764238076323118885603271283221714945883686988607137785651028207463200882301547461456260259791182712663522993 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanP6) = N3.frac (4571165540651764238076323118885603271283221714945883686988607137785651028207463200882301547461456260259791182712663522993) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (4571165540651764238076323118885603271283221714945883686988607137785651028207463200882301547461456260259791182712663522993 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4571165540651764238076323118885603271283221714945883686988607137785651028207463200882301547461456260259791182712663522993 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanP6) / (13 : Rat)) = N3.frac (4571165540651764238076323118885603271283221714945883686988607137785651028207463200882301547461456260259791182712663522993) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((17109668738727310971153391640521722320294391071965259337083664056333433768524956626938700032811447442324555659351435798385811267565269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4571165540651764238076323118885603271283221714945883686988607137785651028207463200882301547461456260259791182712663522993 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (268896163942909269128041234728239560112302255243722119587212365956981093038695841057518277577980553776173452103625905771005842097186876810805223045766599046727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanH0) - ((q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanP6) / (13 : Rat))) = N3.frac (268896163942909269128041234728239560112302255243722119587212365956981093038695841057518277577980553776173452103625905771005842097186876810805223045766599046727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((17109668738727310971153391640521722320294391071965259337083664056333433768524956626938700032811447442324555659351435798385811267565269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4571165540651764238076323118885603271283221714945883686988607137785651028207463200882301547461456260259791182712663522993 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (268896163942909269128041234728239591790479451960448289456131579834211763031422325632492228409028018630735077581345887885355566005078760411158119244524813388217 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanH0) + ((q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanP6) / (13 : Rat))) = N3.frac (268896163942909269128041234728239591790479451960448289456131579834211763031422325632492228409028018630735077581345887885355566005078760411158119244524813388217) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((956115897 : Int) * 1099511627776 - (1912231793 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G009082F03AtanUp - q11EdgeS005G009082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((268896163942909269128041234728239591790479451960448289456131579834211763031422325632492228409028018630735077581345887885355566005078760411158119244524813388217 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (268896164083528432577025104790823639006512628202893892792475205324662488277747195607628570767347207043230073422240291997719327333404214475631660056146654366137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanH0) + ((q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G009082F03AtanUp - q11EdgeS005G009082F03AtanDown)) = N3.frac (268896164083528432577025104790823639006512628202893892792475205324662488277747195607628570767347207043230073422240291997719327333404214475631660056146654366137) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G009082F03AtanSeries.lo = N3.frac (268896163942909269128041234728239560112302255243722119587212365956981093038695841057518277577980553776173452103625905771005842097186876810805223045766599046727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e9820c2be23ea26
  have hBridge52 : q11EdgeS005G009082F03AtanSeries.hi = N3.frac (268896164083528432577025104790823639006512628202893892792475205324662488277747195607628570767347207043230073422240291997719327333404214475631660056146654366137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98d589695a3028c2
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (268896163942909269128041234728239560112302255243722119587212365956981093038695841057518277577980553776173452103625905771005842097186876810805223045766599046727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (268896163942909269128041234728239560112302255243722119587212365956981093038695841057518277577980553776173452103625905771005842097186876810805223045766599046727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanH0) - ((q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanP6) / (13 : Rat))) = q11EdgeS005G009082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (268896164083528432577025104790823639006512628202893892792475205324662488277747195607628570767347207043230073422240291997719327333404214475631660056146654366137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (268896164083528432577025104790823639006512628202893892792475205324662488277747195607628570767347207043230073422240291997719327333404214475631660056146654366137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanH0) + ((q11EdgeS005G009082F03AtanDown * q11EdgeS005G009082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G009082F03AtanUp - q11EdgeS005G009082F03AtanDown)) = q11EdgeS005G009082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1f7e4433f10a2f92 : q11EdgeS005G009082F03AtanShifted.lo = N3.frac (3637851382945751667866480502664923712500609036206170194104243061887318386145642008740974412618435387750044023616018745680834700773212511935323382963301142359390901728071253399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4465142a30fbe2b0 : q11EdgeS005G009082F03AtanShifted.hi = N3.frac (3637851382959162156353553321484271799192042951769161634941832759960003302394461833061683935427036201628572363033687050758927828747040502745251189527615726284633077507830973033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F03AtanShifted_exact : atanS q11EdgeS005G009082F03AtanReduced = q11EdgeS005G009082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G009082F03AtanReduced q11EdgeS005G009082F03AtanRatio q11EdgeS005G009082F03AtanIndex q11EdgeS005G009082F03AtanSeries q11EdgeS005G009082F03AtanShifted
    q11EdgeS005G009082F03AtanIndex_exact q11EdgeS005G009082F03AtanRatio_exact q11EdgeS005G009082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082F03AtanSeries.lo = N3.frac (268896163942909269128041234728239560112302255243722119587212365956981093038695841057518277577980553776173452103625905771005842097186876810805223045766599046727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e9820c2be23ea26
  have hBridge9 : q11EdgeS005G009082F03AtanSeries.hi = N3.frac (268896164083528432577025104790823639006512628202893892792475205324662488277747195607628570767347207043230073422240291997719327333404214475631660056146654366137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98d589695a3028c2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (268896163942909269128041234728239560112302255243722119587212365956981093038695841057518277577980553776173452103625905771005842097186876810805223045766599046727 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3637851382945751667866480502664923712500609036206170194104243061887318386145642008740974412618435387750044023616018745680834700773212511935323382963301142359390901728071253399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G009082F03AtanSeries.lo) = N3.frac (3637851382945751667866480502664923712500609036206170194104243061887318386145642008740974412618435387750044023616018745680834700773212511935323382963301142359390901728071253399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (268896164083528432577025104790823639006512628202893892792475205324662488277747195607628570767347207043230073422240291997719327333404214475631660056146654366137 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3637851382959162156353553321484271799192042951769161634941832759960003302394461833061683935427036201628572363033687050758927828747040502745251189527615726284633077507830973033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G009082F03AtanSeries.hi) = N3.frac (3637851382959162156353553321484271799192042951769161634941832759960003302394461833061683935427036201628572363033687050758927828747040502745251189527615726284633077507830973033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G009082F03AtanShifted.lo = N3.frac (3637851382945751667866480502664923712500609036206170194104243061887318386145642008740974412618435387750044023616018745680834700773212511935323382963301142359390901728071253399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f7e4433f10a2f92
  have hBridge21 : q11EdgeS005G009082F03AtanShifted.hi = N3.frac (3637851382959162156353553321484271799192042951769161634941832759960003302394461833061683935427036201628572363033687050758927828747040502745251189527615726284633077507830973033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4465142a30fbe2b0
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3637851382945751667866480502664923712500609036206170194104243061887318386145642008740974412618435387750044023616018745680834700773212511935323382963301142359390901728071253399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3637851382945751667866480502664923712500609036206170194104243061887318386145642008740974412618435387750044023616018745680834700773212511935323382963301142359390901728071253399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G009082F03AtanSeries.lo) = q11EdgeS005G009082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3637851382959162156353553321484271799192042951769161634941832759960003302394461833061683935427036201628572363033687050758927828747040502745251189527615726284633077507830973033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3637851382959162156353553321484271799192042951769161634941832759960003302394461833061683935427036201628572363033687050758927828747040502745251189527615726284633077507830973033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G009082F03AtanSeries.hi) = q11EdgeS005G009082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G009082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6c0ef295205ffa93 : q11EdgeS005G009082F03AtanPositive.lo = N3.frac (19523521595501334773619415306381126657737389862162764922945949566712613851790239819546922012272851149858104462964166043651301386712691592661852582450999217858851842224315039127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b51358eea92e06d1 : q11EdgeS005G009082F03AtanPositive.hi = N3.frac (19523521595514745262180213065166815599696195842672555965689338585267303694760197073705576708510976246398991253036244525108825360029782555171085484675868505549137609766706479721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F03AtanPositive_exact : atanP q11EdgeS005G009082F03AtanMagnitude = q11EdgeS005G009082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G009082F03AtanMagnitude q11EdgeS005G009082F03AtanReduced q11EdgeS005G009082F03AtanShifted q11EdgeS005G009082F03AtanPositive
    q11EdgeS005G009082F03AtanReduced_exact q11EdgeS005G009082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F03AtanMagnitude = N3.frac (254900746385948024287) (64196413006250000000) := by simp only [q11EdgeS005G009082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64196413006250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 64196413006250000000 < (254900746385948024287 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G009082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G009082F03AtanShifted.lo = N3.frac (3637851382945751667866480502664923712500609036206170194104243061887318386145642008740974412618435387750044023616018745680834700773212511935323382963301142359390901728071253399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f7e4433f10a2f92
  have hBridge24 : q11EdgeS005G009082F03AtanShifted.hi = N3.frac (3637851382959162156353553321484271799192042951769161634941832759960003302394461833061683935427036201628572363033687050758927828747040502745251189527615726284633077507830973033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4465142a30fbe2b0
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3637851382959162156353553321484271799192042951769161634941832759960003302394461833061683935427036201628572363033687050758927828747040502745251189527615726284633077507830973033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19523521595501334773619415306381126657737389862162764922945949566712613851790239819546922012272851149858104462964166043651301386712691592661852582450999217858851842224315039127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G009082F03AtanShifted.hi) = N3.frac (19523521595501334773619415306381126657737389862162764922945949566712613851790239819546922012272851149858104462964166043651301386712691592661852582450999217858851842224315039127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3637851382945751667866480502664923712500609036206170194104243061887318386145642008740974412618435387750044023616018745680834700773212511935323382963301142359390901728071253399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19523521595514745262180213065166815599696195842672555965689338585267303694760197073705576708510976246398991253036244525108825360029782555171085484675868505549137609766706479721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G009082F03AtanShifted.lo) = N3.frac (19523521595514745262180213065166815599696195842672555965689338585267303694760197073705576708510976246398991253036244525108825360029782555171085484675868505549137609766706479721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G009082F03AtanPositive.lo = N3.frac (19523521595501334773619415306381126657737389862162764922945949566712613851790239819546922012272851149858104462964166043651301386712691592661852582450999217858851842224315039127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c0ef295205ffa93
  have hBridge46 : q11EdgeS005G009082F03AtanPositive.hi = N3.frac (19523521595514745262180213065166815599696195842672555965689338585267303694760197073705576708510976246398991253036244525108825360029782555171085484675868505549137609766706479721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b51358eea92e06d1
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19523521595501334773619415306381126657737389862162764922945949566712613851790239819546922012272851149858104462964166043651301386712691592661852582450999217858851842224315039127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19523521595501334773619415306381126657737389862162764922945949566712613851790239819546922012272851149858104462964166043651301386712691592661852582450999217858851842224315039127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G009082F03AtanShifted.hi) = q11EdgeS005G009082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19523521595514745262180213065166815599696195842672555965689338585267303694760197073705576708510976246398991253036244525108825360029782555171085484675868505549137609766706479721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19523521595514745262180213065166815599696195842672555965689338585267303694760197073705576708510976246398991253036244525108825360029782555171085484675868505549137609766706479721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G009082F03AtanShifted.lo) = q11EdgeS005G009082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G009082F03AtanValue_exact : atanI q11EdgeS005G009082F03AtanArgument = q11EdgeS005G009082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G009082F03AtanArgument q11EdgeS005G009082F03AtanMagnitude q11EdgeS005G009082F03AtanPositive q11EdgeS005G009082F03AtanValue
    q11EdgeS005G009082F03AtanMagnitude_exact q11EdgeS005G009082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F03AtanArgument = N3.frac (254900746385948024287) (64196413006250000000) := by simp only [q11EdgeS005G009082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64196413006250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 64196413006250000000 ≤ (254900746385948024287 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G009082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082F03AtanPositive.lo = N3.frac (19523521595501334773619415306381126657737389862162764922945949566712613851790239819546922012272851149858104462964166043651301386712691592661852582450999217858851842224315039127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c0ef295205ffa93
  have hBridge10 : q11EdgeS005G009082F03AtanPositive.hi = N3.frac (19523521595514745262180213065166815599696195842672555965689338585267303694760197073705576708510976246398991253036244525108825360029782555171085484675868505549137609766706479721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b51358eea92e06d1
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1455839707647 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19523521595501334773619415306381126657737389862162764922945949566712613851790239819546922012272851149858104462964166043651301386712691592661852582450999217858851842224315039127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11501885162418376611796521926690599609439603862261391245572786802942989808385202077370614942576383741573296662035206341371934855552907686330989438712602230472957197164899991552 rfl
  have hInt13 : (19523521595501334773619415306381126657737389862162764922945949566712613851790239819546922012272851149858104462964166043651301386712691592661852582450999217858851842224315039127 : Int) * 1099511627776 < ((1455839707647 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3243102830849794441677891062669320771720260234139594098654699164646044877519654455101075188305651534312872406617387998489084276558033066677728913813741961527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G009082F03AtanPositive.lo) = N3.frac (1455839707647) 1099511627776 := root129_rdn_cert (1455839707647 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1455839707649 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19523521595514745262180213065166815599696195842672555965689338585267303694760197073705576708510976246398991253036244525108825360029782555171085484675868505549137609766706479721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11501885275904376861907562644060628795963819478268458355215396958065485907602115963986673419681929956373735108367028905928790113027224687684953583362001651613317128443444330495 rfl
  have hInt17 : (19523521595514745262180213065166815599696195842672555965689338585267303694760197073705576708510976246398991253036244525108825360029782555171085484675868505549137609766706479721 : Int) * 1099511627776 ≤ (1455839707649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3243102717363794191566850345299291585196044618132526989012089009523548778302740568485016711200105319512433960285565433932229019083716065323764769164342540386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G009082F03AtanPositive.hi) = N3.frac (1455839707649) 1099511627776 := root129_rup_cert (1455839707649 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G009082F03AtanValue.lo = N3.frac (1455839707647) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G009082F03AtanValue.hi = N3.frac (1455839707649) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1455839707647 : Int) * 1099511627776 = (1455839707647 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G009082F03AtanPositive.lo) = q11EdgeS005G009082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1455839707649 : Int) * 1099511627776 = (1455839707649 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G009082F03AtanPositive.hi) = q11EdgeS005G009082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G009082F03 : EV := ⟨⟨((2183128705957 : Rat) / 549755813888), ((4366257415771 : Rat) / 1099511627776)⟩, ⟨((3391700961947 : Rat) / 2199023255552), ((3391700963647 : Rat) / 2199023255552)⟩, ⟨((1455839707647 : Rat) / 1099511627776), ((1455839707649 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G009082F03AtU_exact : edge q11EdgeS005G009082F03U q11EdgeS005G009082Y = q11EdgeS005G009082F03 := by
  refine q11Edge082_exact q11EdgeS005G009082F03U q11EdgeS005G009082Y q11EdgeS005G009082F03LogArgument q11EdgeS005G009082F03AtanArgument q11EdgeS005G009082F03LogValue q11EdgeS005G009082F03AtanValue q11EdgeS005G009082F03
    q11EdgeS005G009082F03LogArgument_exact q11EdgeS005G009082F03AtanArgument_exact q11EdgeS005G009082F03LogValue_exact q11EdgeS005G009082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F03U = N3.frac (764702239157844072861) (168657192715339445000) := by simp only [q11EdgeS005G009082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (168657192715339445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 168657192715339445000 ≤ (764702239157844072861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G009082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33731438543067889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33731438543067889 ≤ (38517847803750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G009082F03LogValue.lo = N3.frac (3391700961947) (1099511627776) := by simp only [q11EdgeS005G009082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G009082F03LogValue.hi = N3.frac (3391700963647) (1099511627776) := by simp only [q11EdgeS005G009082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3391700961947 : Int) * (2199023255552 : Int) = (3391700961947 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F03LogValue.lo) = N3.frac (3391700961947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3391700963647 : Int) * (2199023255552 : Int) = (3391700963647 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F03LogValue.hi) = N3.frac (3391700963647) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G009082F03AtanValue.lo = N3.frac (1455839707647) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G009082F03AtanValue.hi = N3.frac (1455839707649) (1099511627776) := by simp only [q11EdgeS005G009082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3391700961947 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1192677706395 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F03LogValue.lo) - (1 : Rat)) = N3.frac (1192677706395) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (74176217799429361030532169728000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (764702239157844072861 : Int) * (1192677706395 : Int) * (74176217799429361030532169728000 : Int) = (182408662534779645038580549129219 : Int) * 168657192715339445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F03LogValue.lo) - (1 : Rat))) = N3.frac (182408662534779645038580549129219) (74176217799429361030532169728000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (178308215864012887092625408 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38517847803750000 : Int) * (1455839707647 : Int) * (178308215864012887092625408 : Int) = (269595251374053081876328125 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G009082Y * q11EdgeS005G009082F03AtanValue.lo) = N3.frac (269595251374053081876328125) (178308215864012887092625408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (74176217799429361030532169728000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (178308215864012887092625408 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (74176217799429361030532169728000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((182408662534779645038580549129219 : Int) * 178308215864012887092625408 + (269595251374053081876328125 : Int) * 74176217799429361030532169728000) * (74176217799429361030532169728000 : Int) = (294560287106385727099133049129219 : Int) * 74176217799429361030532169728000 * 178308215864012887092625408 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F03AtanValue.lo)) = N3.frac (294560287106385727099133049129219) (74176217799429361030532169728000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3391700963647 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1192677708095 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F03LogValue.hi) - (1 : Rat)) = N3.frac (1192677708095) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (74176217799429361030532169728000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (764702239157844072861 : Int) * (1192677708095 : Int) * (74176217799429361030532169728000 : Int) = (182408662794778406352247533901959 : Int) * 168657192715339445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F03LogValue.hi) - (1 : Rat))) = N3.frac (182408662794778406352247533901959) (74176217799429361030532169728000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (38517847803750000 : Int) * (1455839707649 : Int) * (2318006806232167532204130304 : Int) = (3504738267867504795367734375 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G009082Y * q11EdgeS005G009082F03AtanValue.hi) = N3.frac (3504738267867504795367734375) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (74176217799429361030532169728000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (74176217799429361030532169728000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((182408662794778406352247533901959 : Int) * 2318006806232167532204130304 + (3504738267867504795367734375 : Int) * 74176217799429361030532169728000) * (74176217799429361030532169728000 : Int) = (294560287366538559804015033901959 : Int) * 74176217799429361030532169728000 * 2318006806232167532204130304 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F03AtanValue.hi)) = N3.frac (294560287366538559804015033901959) (74176217799429361030532169728000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (74176217799429361030532169728000 : Nat) := by decide +kernel
  have hInt79 : (4366257411914 : Int) * 74176217799429361030532169728000 ≤ (294560287106385727099133049129219 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (294560287106385727099133049129219 : Int) * 1099511627776 < ((4366257411914 : Int)+1) * 74176217799429361030532169728000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F03AtanValue.lo))) = N3.frac (4366257411914) 1099511627776 := root129_rdn_cert (4366257411914 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (74176217799429361030532169728000 : Nat) := by decide +kernel
  have hInt83 : ((4366257415771 : Int)-1) * 74176217799429361030532169728000 < (294560287366538559804015033901959 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (294560287366538559804015033901959 : Int) * 1099511627776 ≤ (4366257415771 : Int) * 74176217799429361030532169728000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F03AtanValue.hi))) = N3.frac (4366257415771) 1099511627776 := root129_rup_cert (4366257415771 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G009082F03.g.lo = N3.frac (2183128705957) (549755813888) := by simp only [q11EdgeS005G009082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4366257411914 : Int) * 549755813888 = (2183128705957 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F03AtanValue.lo))) = q11EdgeS005G009082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G009082F03.g.hi = N3.frac (4366257415771) (1099511627776) := by simp only [q11EdgeS005G009082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4366257415771 : Int) * 1099511627776 = (4366257415771 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F03AtanValue.hi))) = q11EdgeS005G009082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G009082F03.l.lo = N3.frac (3391700961947) (2199023255552) := by simp only [q11EdgeS005G009082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3391700961947 : Int) * 2199023255552 = (3391700961947 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F03LogValue.lo) = q11EdgeS005G009082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G009082F03.l.hi = N3.frac (3391700963647) (2199023255552) := by simp only [q11EdgeS005G009082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3391700963647 : Int) * 2199023255552 = (3391700963647 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F03LogValue.hi) = q11EdgeS005G009082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G009082F03.a.lo = N3.frac (1455839707647) (1099511627776) := by simp only [q11EdgeS005G009082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1455839707647 : Int) * 1099511627776 = (1455839707647 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G009082F03AtanValue.lo = q11EdgeS005G009082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G009082F03.a.hi = N3.frac (1455839707649) (1099511627776) := by simp only [q11EdgeS005G009082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1455839707649 : Int) * 1099511627776 = (1455839707649 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G009082F03AtanValue.hi = q11EdgeS005G009082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G009082F03_exact : edge (q11EdgeS005G009082X + frequencyEdge 3) q11EdgeS005G009082Y = q11EdgeS005G009082F03 := by
  rw [q11EdgeS005G009082F03U_exact]
  exact q11EdgeS005G009082F03AtU_exact

end Li2Lean.P0.Q11Data
end
