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

def q11EdgeS005G009082F02U : Rat := ((596045046442504627861 : Rat) / 168657192715339445000)
def q11EdgeS005G009082F02LogArgument : Rat := ((392360312374468716195907161390402097435321 : Rat) / 28445248654619148752787401572908025000000)
def q11EdgeS005G009082F02AtanArgument : Rat := ((596045046442504627861 : Rat) / 192589239018750000000)
theorem q11EdgeS005G009082F02U_exact : q11EdgeS005G009082X + frequencyEdge 2 = q11EdgeS005G009082F02U := by
  have hBridge1 : q11EdgeS005G009082X = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((174402064654156015361 : Int) * 2 + (5 : Int) * 168657192715339445000) * (168657192715339445000 : Int) = (596045046442504627861 : Int) * 168657192715339445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082X + frequencyEdge 2) = N3.frac (596045046442504627861) (168657192715339445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G009082F02U = N3.frac (596045046442504627861) (168657192715339445000) := by simp only [q11EdgeS005G009082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (596045046442504627861 : Int) * 168657192715339445000 = (596045046442504627861 : Int) * 168657192715339445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G009082X + frequencyEdge 2) = q11EdgeS005G009082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G009082F02LogArgument_exact : q11EdgeS005G009082F02U ^ 2 + q11EdgeS005G009082Y ^ 2 = q11EdgeS005G009082F02LogArgument := by
  have hBridge1 : q11EdgeS005G009082F02U = N3.frac (596045046442504627861) (168657192715339445000) := by simp only [q11EdgeS005G009082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (596045046442504627861 : Int) * (596045046442504627861 : Int) * (28445248654619148752787401572908025000000 : Int) = (355269697388647498733055598890402097435321 : Int) * 168657192715339445000 * 168657192715339445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F02U * q11EdgeS005G009082F02U) = N3.frac (355269697388647498733055598890402097435321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F02U ^ 2) = (q11EdgeS005G009082F02U * q11EdgeS005G009082F02U) := pow_two q11EdgeS005G009082F02U
  have hBridge8 : (q11EdgeS005G009082F02U ^ 2) = N3.frac (355269697388647498733055598890402097435321) (28445248654619148752787401572908025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((355269697388647498733055598890402097435321 : Int) * 1137809946184765950111496062916321 + (1483624599432848698514062500000000 : Int) * 28445248654619148752787401572908025000000) * (28445248654619148752787401572908025000000 : Int) = (392360312374468716195907161390402097435321 : Int) * 28445248654619148752787401572908025000000 * 1137809946184765950111496062916321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G009082F02U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = N3.frac (392360312374468716195907161390402097435321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082F02LogArgument = N3.frac (392360312374468716195907161390402097435321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (392360312374468716195907161390402097435321 : Int) * 28445248654619148752787401572908025000000 = (392360312374468716195907161390402097435321 : Int) * 28445248654619148752787401572908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G009082F02U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = q11EdgeS005G009082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G009082F02AtanArgument_exact : q11EdgeS005G009082F02U / q11EdgeS005G009082Y = q11EdgeS005G009082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G009082F02U = N3.frac (596045046442504627861) (168657192715339445000) := by simp only [q11EdgeS005G009082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (38517847803750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (596045046442504627861 : Int) * 33731438543067889 * (192589239018750000000 : Int) = (596045046442504627861 : Int) * 168657192715339445000 * (38517847803750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F02U / q11EdgeS005G009082Y) = N3.frac (596045046442504627861) (192589239018750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G009082F02AtanArgument = N3.frac (596045046442504627861) (192589239018750000000) := by simp only [q11EdgeS005G009082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (596045046442504627861 : Int) * 192589239018750000000 = (596045046442504627861 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082F02U / q11EdgeS005G009082Y) = q11EdgeS005G009082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G009082F02LogK : Int := 4
def q11EdgeS005G009082F02LogDown : Rat := ((236970993695 : Rat) / 274877906944)
def q11EdgeS005G009082F02LogUp : Rat := ((947883974781 : Rat) / 1099511627776)
def q11EdgeS005G009082F02LogY : Rat := ((-37906913249 : Rat) / 511848900639)
theorem q11EdgeS005G009082F02LogK_exact : logRed q11EdgeS005G009082F02LogArgument = q11EdgeS005G009082F02LogK := by
  have hBridge1 : q11EdgeS005G009082F02LogArgument = N3.frac (392360312374468716195907161390402097435321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28445248654619148752787401572908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-11406890505232178170576779152994647140919 : Int) * 392360312374468716195907161390402097435321 + (157341254991190806165588126580054346786367 : Int) * 28445248654619148752787401572908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G009082F02LogArgument.num = (392360312374468716195907161390402097435321 : Int) ∧ q11EdgeS005G009082F02LogArgument.den = (28445248654619148752787401572908025000000 : Nat) := N3.canonical hInt2 (-11406890505232178170576779152994647140919) (157341254991190806165588126580054346786367) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 392360312374468716195907161390402097435321 := by decide +kernel
  have hInt6 : (392360312374468716195907161390402097435321 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 392360312374468716195907161390402097435321 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (392360312374468716195907161390402097435321 : Int) * 1 * (455123978473906380044598425166528400000000 : Int) = (392360312374468716195907161390402097435321 : Int) * 28445248654619148752787401572908025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082F02LogArgument / pow2z (4 : Int)) = N3.frac (392360312374468716195907161390402097435321) (455123978473906380044598425166528400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (455123978473906380044598425166528400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (392360312374468716195907161390402097435321 : Int) * 3 ≤ (4 : Int) * 455123978473906380044598425166528400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G009082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (455123978473906380044598425166528400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 455123978473906380044598425166528400000000 ≤ (392360312374468716195907161390402097435321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G009082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 134 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G009082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G009082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 392360312374468716195907161390402097435321 : Int) - (Nat.log2 28445248654619148752787401572908025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G009082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G009082F02LogDown_exact : rdn (q11EdgeS005G009082F02LogArgument / pow2z q11EdgeS005G009082F02LogK) = q11EdgeS005G009082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G009082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G009082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F02LogArgument = N3.frac (392360312374468716195907161390402097435321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (455123978473906380044598425166528400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (392360312374468716195907161390402097435321 : Int) * 1 * (455123978473906380044598425166528400000000 : Int) = (392360312374468716195907161390402097435321 : Int) * 28445248654619148752787401572908025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F02LogArgument / pow2z q11EdgeS005G009082F02LogK) = N3.frac (392360312374468716195907161390402097435321) (455123978473906380044598425166528400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (455123978473906380044598425166528400000000 : Nat) := by decide +kernel
  have hInt17 : (947883974780 : Int) * 455123978473906380044598425166528400000000 ≤ (392360312374468716195907161390402097435321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (392360312374468716195907161390402097435321 : Int) * 1099511627776 < ((947883974780 : Int)+1) * 455123978473906380044598425166528400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G009082F02LogArgument / pow2z q11EdgeS005G009082F02LogK)) = N3.frac (947883974780) 1099511627776 := root129_rdn_cert (947883974780 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082F02LogDown = N3.frac (236970993695) (274877906944) := by simp only [q11EdgeS005G009082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (947883974780 : Int) * 274877906944 = (236970993695 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G009082F02LogArgument / pow2z q11EdgeS005G009082F02LogK)) = q11EdgeS005G009082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082F02LogUp_exact : rup (q11EdgeS005G009082F02LogArgument / pow2z q11EdgeS005G009082F02LogK) = q11EdgeS005G009082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G009082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G009082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F02LogArgument = N3.frac (392360312374468716195907161390402097435321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (455123978473906380044598425166528400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (392360312374468716195907161390402097435321 : Int) * 1 * (455123978473906380044598425166528400000000 : Int) = (392360312374468716195907161390402097435321 : Int) * 28445248654619148752787401572908025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F02LogArgument / pow2z q11EdgeS005G009082F02LogK) = N3.frac (392360312374468716195907161390402097435321) (455123978473906380044598425166528400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (455123978473906380044598425166528400000000 : Nat) := by decide +kernel
  have hInt17 : ((947883974781 : Int)-1) * 455123978473906380044598425166528400000000 < (392360312374468716195907161390402097435321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (392360312374468716195907161390402097435321 : Int) * 1099511627776 ≤ (947883974781 : Int) * 455123978473906380044598425166528400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G009082F02LogArgument / pow2z q11EdgeS005G009082F02LogK)) = N3.frac (947883974781) 1099511627776 := root129_rup_cert (947883974781 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082F02LogUp = N3.frac (947883974781) (1099511627776) := by simp only [q11EdgeS005G009082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (947883974781 : Int) * 1099511627776 = (947883974781 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G009082F02LogArgument / pow2z q11EdgeS005G009082F02LogK)) = q11EdgeS005G009082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082F02LogY_exact : logCoordinate q11EdgeS005G009082F02LogDown = q11EdgeS005G009082F02LogY := by
  have hBridge1 : q11EdgeS005G009082F02LogDown = N3.frac (236970993695) (274877906944) := by simp only [q11EdgeS005G009082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((236970993695 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-37906913249 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082F02LogDown - (1 : Rat)) = N3.frac (-37906913249) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((236970993695 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (511848900639 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082F02LogDown + (1 : Rat)) = N3.frac (511848900639) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-37906913249 : Int) * 274877906944 * (511848900639 : Int) = (-37906913249 : Int) * 274877906944 * (511848900639 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G009082F02LogDown - (1 : Rat)) / (q11EdgeS005G009082F02LogDown + (1 : Rat))) = N3.frac (-37906913249) (511848900639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G009082F02LogDown = ((q11EdgeS005G009082F02LogDown - (1 : Rat)) / (q11EdgeS005G009082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G009082F02LogDown = N3.frac (-37906913249) (511848900639) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G009082F02LogY = N3.frac (-37906913249) (511848900639) := by simp only [q11EdgeS005G009082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-37906913249 : Int) * 511848900639 = (-37906913249 : Int) * 511848900639 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G009082F02LogDown = q11EdgeS005G009082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G009082F02LogH0 : Rat := ((476073890258329785387548779596067436131813377879254860078424706862900161407362087677318226432662316816757685443763499532 : Rat) / 475202238600184995455927902444831391376545364261101168485221364421251522478692025350486681718731537866127806370464056385)
def q11EdgeS005G009082F02LogH1 : Rat := ((606605184669891343554978743603535577604263334289941451069553931524845358900768544930679438251147 : Rat) / 1813823098450353655843263786164177655493329456780945467730928245575587981126293468900574584877185)
def q11EdgeS005G009082F02LogH2 : Rat := ((1390102180238853546932147075631724951618182766479692299614783872988486752 : Rat) / 6923271746705867805362718347868923498694543675991426212065060793936161985)
def q11EdgeS005G009082F02LogH3 : Rat := ((758257599089788555274724006485952704100634194871 : Rat) / 5285156167620352001284716787199372706464187806157)
def q11EdgeS005G009082F02LogH4 : Rat := ((321646074954165194035060 : Rat) / 2881882267938881840691531)
def q11EdgeS005G009082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082F02LogP1 : Rat := ((1436934072067211736001 : Rat) / 261989297085352894608321)
def q11EdgeS005G009082F02LogP2 : Rat := ((2064779527467658851000729269600268119472001 : Rat) / 68638391787277298717983334898693152032002439041)
def q11EdgeS005G009082F02LogP3 : Rat := ((2966952054325116297575744999095291091531531662562840858723208001 : Rat) / 17982524017417838455487580124334866230375438119458249901467690373860161)
def q11EdgeS005G009082F02LogP4 : Rat := ((4263314497049568571552003316799916473359817196969617303884462268648990466095022944001 : Rat) / 4711228827143775729463022821205656248034621965664793422677735702793735015912450568572920999681)
def q11EdgeS005G009082F02LogP5 : Rat := ((6126101860748613321828375182008909913096234000163489235676703520666835678941380743999129525564233018680001 : Rat) / 1234291528831649338846565980376185432146871076002860177883691855639614344100498767144121251217484513937994302260945601)
def q11EdgeS005G009082F02LogP6 : Rat := ((8802804492664027849868164298241364465070500827628587185275401894835840215113129488906114431344535907734733512113639528710416001 : Rat) / 323371170037009396411237779037011402753336453014420485643798205308511848915462387980890258325971536321194139166013195817989579167599982945921)
theorem q11EdgeS005G009082F02LogH6_exact : hsum (q11EdgeS005G009082F02LogY ^ 2) 6 0 = q11EdgeS005G009082F02LogH6 := by
  have hBridge1 : q11EdgeS005G009082F02LogY = N3.frac (-37906913249) (511848900639) := by simp only [q11EdgeS005G009082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37906913249 : Int) * (-37906913249 : Int) * (261989297085352894608321 : Int) = (1436934072067211736001 : Int) * 511848900639 * 511848900639 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) = N3.frac (1436934072067211736001) (261989297085352894608321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F02LogY ^ 2) = (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) := pow_two q11EdgeS005G009082F02LogY
  have hBridge8 : (q11EdgeS005G009082F02LogY ^ 2) = N3.frac (1436934072067211736001) (261989297085352894608321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G009082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G009082F02LogH5_exact : hsum (q11EdgeS005G009082F02LogY ^ 2) 5 1 = q11EdgeS005G009082F02LogH5 := by
  have hBridge1 : q11EdgeS005G009082F02LogY = N3.frac (-37906913249) (511848900639) := by simp only [q11EdgeS005G009082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37906913249 : Int) * (-37906913249 : Int) * (261989297085352894608321 : Int) = (1436934072067211736001 : Int) * 511848900639 * 511848900639 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) = N3.frac (1436934072067211736001) (261989297085352894608321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F02LogY ^ 2) = (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) := pow_two q11EdgeS005G009082F02LogY
  have hBridge8 : (q11EdgeS005G009082F02LogY ^ 2) = N3.frac (1436934072067211736001) (261989297085352894608321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1436934072067211736001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 261989297085352894608321 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F02LogY ^ 2) * q11EdgeS005G009082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082F02LogY ^ 2) * q11EdgeS005G009082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082F02LogY ^ 2) * q11EdgeS005G009082F02LogH6)) = q11EdgeS005G009082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F02LogY ^ 2) 5 0 q11EdgeS005G009082F02LogH6 q11EdgeS005G009082F02LogH5 q11EdgeS005G009082F02LogH6_exact hBridge32
theorem q11EdgeS005G009082F02LogH4_exact : hsum (q11EdgeS005G009082F02LogY ^ 2) 4 2 = q11EdgeS005G009082F02LogH4 := by
  have hBridge1 : q11EdgeS005G009082F02LogY = N3.frac (-37906913249) (511848900639) := by simp only [q11EdgeS005G009082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37906913249 : Int) * (-37906913249 : Int) * (261989297085352894608321 : Int) = (1436934072067211736001 : Int) * 511848900639 * 511848900639 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) = N3.frac (1436934072067211736001) (261989297085352894608321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F02LogY ^ 2) = (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) := pow_two q11EdgeS005G009082F02LogY
  have hBridge8 : (q11EdgeS005G009082F02LogY ^ 2) = N3.frac (1436934072067211736001) (261989297085352894608321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F02LogH4 = N3.frac (321646074954165194035060) (2881882267938881840691531) := by simp only [q11EdgeS005G009082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2881882267938881840691531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1436934072067211736001 : Int) * (1 : Int) * (2881882267938881840691531 : Int) = (1436934072067211736001 : Int) * 261989297085352894608321 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F02LogY ^ 2) * q11EdgeS005G009082F02LogH5) = N3.frac (1436934072067211736001) (2881882267938881840691531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2881882267938881840691531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2881882267938881840691531 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2881882267938881840691531 + (1436934072067211736001 : Int) * 9) * (2881882267938881840691531 : Int) = (321646074954165194035060 : Int) * 9 * 2881882267938881840691531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082F02LogY ^ 2) * q11EdgeS005G009082F02LogH5)) = N3.frac (321646074954165194035060) (2881882267938881840691531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2881882267938881840691531 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2881882267938881840691531 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (321646074954165194035060 : Int) * 2881882267938881840691531 = (321646074954165194035060 : Int) * 2881882267938881840691531 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082F02LogY ^ 2) * q11EdgeS005G009082F02LogH5)) = q11EdgeS005G009082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F02LogY ^ 2) 4 1 q11EdgeS005G009082F02LogH5 q11EdgeS005G009082F02LogH4 q11EdgeS005G009082F02LogH5_exact hBridge32
theorem q11EdgeS005G009082F02LogH3_exact : hsum (q11EdgeS005G009082F02LogY ^ 2) 3 3 = q11EdgeS005G009082F02LogH3 := by
  have hBridge1 : q11EdgeS005G009082F02LogY = N3.frac (-37906913249) (511848900639) := by simp only [q11EdgeS005G009082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37906913249 : Int) * (-37906913249 : Int) * (261989297085352894608321 : Int) = (1436934072067211736001 : Int) * 511848900639 * 511848900639 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) = N3.frac (1436934072067211736001) (261989297085352894608321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F02LogY ^ 2) = (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) := pow_two q11EdgeS005G009082F02LogY
  have hBridge8 : (q11EdgeS005G009082F02LogY ^ 2) = N3.frac (1436934072067211736001) (261989297085352894608321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F02LogH3 = N3.frac (758257599089788555274724006485952704100634194871) (5285156167620352001284716787199372706464187806157) := by simp only [q11EdgeS005G009082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F02LogH4 = N3.frac (321646074954165194035060) (2881882267938881840691531) := by simp only [q11EdgeS005G009082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2881882267938881840691531 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (755022309660050285897816683885624672352026829451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1436934072067211736001 : Int) * (321646074954165194035060 : Int) * (755022309660050285897816683885624672352026829451 : Int) = (462184204248324196701046085761147392658195060 : Int) * 261989297085352894608321 * 2881882267938881840691531 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F02LogY ^ 2) * q11EdgeS005G009082F02LogH4) = N3.frac (462184204248324196701046085761147392658195060) (755022309660050285897816683885624672352026829451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (755022309660050285897816683885624672352026829451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5285156167620352001284716787199372706464187806157 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 755022309660050285897816683885624672352026829451 + (462184204248324196701046085761147392658195060 : Int) * 7) * (5285156167620352001284716787199372706464187806157 : Int) = (758257599089788555274724006485952704100634194871 : Int) * 7 * 755022309660050285897816683885624672352026829451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082F02LogY ^ 2) * q11EdgeS005G009082F02LogH4)) = N3.frac (758257599089788555274724006485952704100634194871) (5285156167620352001284716787199372706464187806157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5285156167620352001284716787199372706464187806157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5285156167620352001284716787199372706464187806157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (758257599089788555274724006485952704100634194871 : Int) * 5285156167620352001284716787199372706464187806157 = (758257599089788555274724006485952704100634194871 : Int) * 5285156167620352001284716787199372706464187806157 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082F02LogY ^ 2) * q11EdgeS005G009082F02LogH4)) = q11EdgeS005G009082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F02LogY ^ 2) 3 2 q11EdgeS005G009082F02LogH4 q11EdgeS005G009082F02LogH3 q11EdgeS005G009082F02LogH4_exact hBridge32
theorem q11EdgeS005G009082F02LogH2_exact : hsum (q11EdgeS005G009082F02LogY ^ 2) 2 4 = q11EdgeS005G009082F02LogH2 := by
  have hBridge1 : q11EdgeS005G009082F02LogY = N3.frac (-37906913249) (511848900639) := by simp only [q11EdgeS005G009082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37906913249 : Int) * (-37906913249 : Int) * (261989297085352894608321 : Int) = (1436934072067211736001 : Int) * 511848900639 * 511848900639 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) = N3.frac (1436934072067211736001) (261989297085352894608321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F02LogY ^ 2) = (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) := pow_two q11EdgeS005G009082F02LogY
  have hBridge8 : (q11EdgeS005G009082F02LogY ^ 2) = N3.frac (1436934072067211736001) (261989297085352894608321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F02LogH2 = N3.frac (1390102180238853546932147075631724951618182766479692299614783872988486752) (6923271746705867805362718347868923498694543675991426212065060793936161985) := by simp only [q11EdgeS005G009082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F02LogH3 = N3.frac (758257599089788555274724006485952704100634194871) (5285156167620352001284716787199372706464187806157) := by simp only [q11EdgeS005G009082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5285156167620352001284716787199372706464187806157 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1384654349341173561072543669573784699738908735198285242413012158787232397 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1436934072067211736001 : Int) * (758257599089788555274724006485952704100634194871 : Int) * (1384654349341173561072543669573784699738908735198285242413012158787232397 : Int) = (1089566179535997171920681211588050375854806256281411440354342840250871 : Int) * 261989297085352894608321 * 5285156167620352001284716787199372706464187806157 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F02LogY ^ 2) * q11EdgeS005G009082F02LogH3) = N3.frac (1089566179535997171920681211588050375854806256281411440354342840250871) (1384654349341173561072543669573784699738908735198285242413012158787232397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1384654349341173561072543669573784699738908735198285242413012158787232397 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6923271746705867805362718347868923498694543675991426212065060793936161985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1384654349341173561072543669573784699738908735198285242413012158787232397 + (1089566179535997171920681211588050375854806256281411440354342840250871 : Int) * 5) * (6923271746705867805362718347868923498694543675991426212065060793936161985 : Int) = (1390102180238853546932147075631724951618182766479692299614783872988486752 : Int) * 5 * 1384654349341173561072543669573784699738908735198285242413012158787232397 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082F02LogY ^ 2) * q11EdgeS005G009082F02LogH3)) = N3.frac (1390102180238853546932147075631724951618182766479692299614783872988486752) (6923271746705867805362718347868923498694543675991426212065060793936161985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6923271746705867805362718347868923498694543675991426212065060793936161985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6923271746705867805362718347868923498694543675991426212065060793936161985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1390102180238853546932147075631724951618182766479692299614783872988486752 : Int) * 6923271746705867805362718347868923498694543675991426212065060793936161985 = (1390102180238853546932147075631724951618182766479692299614783872988486752 : Int) * 6923271746705867805362718347868923498694543675991426212065060793936161985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082F02LogY ^ 2) * q11EdgeS005G009082F02LogH3)) = q11EdgeS005G009082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F02LogY ^ 2) 2 3 q11EdgeS005G009082F02LogH3 q11EdgeS005G009082F02LogH2 q11EdgeS005G009082F02LogH3_exact hBridge32
theorem q11EdgeS005G009082F02LogH1_exact : hsum (q11EdgeS005G009082F02LogY ^ 2) 1 5 = q11EdgeS005G009082F02LogH1 := by
  have hBridge1 : q11EdgeS005G009082F02LogY = N3.frac (-37906913249) (511848900639) := by simp only [q11EdgeS005G009082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37906913249 : Int) * (-37906913249 : Int) * (261989297085352894608321 : Int) = (1436934072067211736001 : Int) * 511848900639 * 511848900639 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) = N3.frac (1436934072067211736001) (261989297085352894608321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F02LogY ^ 2) = (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) := pow_two q11EdgeS005G009082F02LogY
  have hBridge8 : (q11EdgeS005G009082F02LogY ^ 2) = N3.frac (1436934072067211736001) (261989297085352894608321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F02LogH1 = N3.frac (606605184669891343554978743603535577604263334289941451069553931524845358900768544930679438251147) (1813823098450353655843263786164177655493329456780945467730928245575587981126293468900574584877185) := by simp only [q11EdgeS005G009082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F02LogH2 = N3.frac (1390102180238853546932147075631724951618182766479692299614783872988486752) (6923271746705867805362718347868923498694543675991426212065060793936161985) := by simp only [q11EdgeS005G009082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6923271746705867805362718347868923498694543675991426212065060793936161985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1813823098450353655843263786164177655493329456780945467730928245575587981126293468900574584877185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1436934072067211736001 : Int) * (1390102180238853546932147075631724951618182766479692299614783872988486752 : Int) * (1813823098450353655843263786164177655493329456780945467730928245575587981126293468900574584877185 : Int) = (1997485186440124940557481548809692439820182029626295159244516332982698525337388630487909958752 : Int) * 261989297085352894608321 * 6923271746705867805362718347868923498694543675991426212065060793936161985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F02LogY ^ 2) * q11EdgeS005G009082F02LogH2) = N3.frac (1997485186440124940557481548809692439820182029626295159244516332982698525337388630487909958752) (1813823098450353655843263786164177655493329456780945467730928245575587981126293468900574584877185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1813823098450353655843263786164177655493329456780945467730928245575587981126293468900574584877185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1813823098450353655843263786164177655493329456780945467730928245575587981126293468900574584877185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1813823098450353655843263786164177655493329456780945467730928245575587981126293468900574584877185 + (1997485186440124940557481548809692439820182029626295159244516332982698525337388630487909958752 : Int) * 3) * (1813823098450353655843263786164177655493329456780945467730928245575587981126293468900574584877185 : Int) = (606605184669891343554978743603535577604263334289941451069553931524845358900768544930679438251147 : Int) * 3 * 1813823098450353655843263786164177655493329456780945467730928245575587981126293468900574584877185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082F02LogY ^ 2) * q11EdgeS005G009082F02LogH2)) = N3.frac (606605184669891343554978743603535577604263334289941451069553931524845358900768544930679438251147) (1813823098450353655843263786164177655493329456780945467730928245575587981126293468900574584877185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1813823098450353655843263786164177655493329456780945467730928245575587981126293468900574584877185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1813823098450353655843263786164177655493329456780945467730928245575587981126293468900574584877185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (606605184669891343554978743603535577604263334289941451069553931524845358900768544930679438251147 : Int) * 1813823098450353655843263786164177655493329456780945467730928245575587981126293468900574584877185 = (606605184669891343554978743603535577604263334289941451069553931524845358900768544930679438251147 : Int) * 1813823098450353655843263786164177655493329456780945467730928245575587981126293468900574584877185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082F02LogY ^ 2) * q11EdgeS005G009082F02LogH2)) = q11EdgeS005G009082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F02LogY ^ 2) 1 4 q11EdgeS005G009082F02LogH2 q11EdgeS005G009082F02LogH1 q11EdgeS005G009082F02LogH2_exact hBridge32
theorem q11EdgeS005G009082F02LogH0_exact : hsum (q11EdgeS005G009082F02LogY ^ 2) 0 6 = q11EdgeS005G009082F02LogH0 := by
  have hBridge1 : q11EdgeS005G009082F02LogY = N3.frac (-37906913249) (511848900639) := by simp only [q11EdgeS005G009082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37906913249 : Int) * (-37906913249 : Int) * (261989297085352894608321 : Int) = (1436934072067211736001 : Int) * 511848900639 * 511848900639 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) = N3.frac (1436934072067211736001) (261989297085352894608321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F02LogY ^ 2) = (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) := pow_two q11EdgeS005G009082F02LogY
  have hBridge8 : (q11EdgeS005G009082F02LogY ^ 2) = N3.frac (1436934072067211736001) (261989297085352894608321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F02LogH0 = N3.frac (476073890258329785387548779596067436131813377879254860078424706862900161407362087677318226432662316816757685443763499532) (475202238600184995455927902444831391376545364261101168485221364421251522478692025350486681718731537866127806370464056385) := by simp only [q11EdgeS005G009082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F02LogH1 = N3.frac (606605184669891343554978743603535577604263334289941451069553931524845358900768544930679438251147) (1813823098450353655843263786164177655493329456780945467730928245575587981126293468900574584877185) := by simp only [q11EdgeS005G009082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1813823098450353655843263786164177655493329456780945467730928245575587981126293468900574584877185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (475202238600184995455927902444831391376545364261101168485221364421251522478692025350486681718731537866127806370464056385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1436934072067211736001 : Int) * (606605184669891343554978743603535577604263334289941451069553931524845358900768544930679438251147 : Int) * (475202238600184995455927902444831391376545364261101168485221364421251522478692025350486681718731537866127806370464056385 : Int) = (871651658144789931620877151236044755268013618153691593203342441648638928670062326831544713930778950629879073299443147 : Int) * 261989297085352894608321 * 1813823098450353655843263786164177655493329456780945467730928245575587981126293468900574584877185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F02LogY ^ 2) * q11EdgeS005G009082F02LogH1) = N3.frac (871651658144789931620877151236044755268013618153691593203342441648638928670062326831544713930778950629879073299443147) (475202238600184995455927902444831391376545364261101168485221364421251522478692025350486681718731537866127806370464056385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (475202238600184995455927902444831391376545364261101168485221364421251522478692025350486681718731537866127806370464056385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (475202238600184995455927902444831391376545364261101168485221364421251522478692025350486681718731537866127806370464056385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 475202238600184995455927902444831391376545364261101168485221364421251522478692025350486681718731537866127806370464056385 + (871651658144789931620877151236044755268013618153691593203342441648638928670062326831544713930778950629879073299443147 : Int) * 1) * (475202238600184995455927902444831391376545364261101168485221364421251522478692025350486681718731537866127806370464056385 : Int) = (476073890258329785387548779596067436131813377879254860078424706862900161407362087677318226432662316816757685443763499532 : Int) * 1 * 475202238600184995455927902444831391376545364261101168485221364421251522478692025350486681718731537866127806370464056385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082F02LogY ^ 2) * q11EdgeS005G009082F02LogH1)) = N3.frac (476073890258329785387548779596067436131813377879254860078424706862900161407362087677318226432662316816757685443763499532) (475202238600184995455927902444831391376545364261101168485221364421251522478692025350486681718731537866127806370464056385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (475202238600184995455927902444831391376545364261101168485221364421251522478692025350486681718731537866127806370464056385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (475202238600184995455927902444831391376545364261101168485221364421251522478692025350486681718731537866127806370464056385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (476073890258329785387548779596067436131813377879254860078424706862900161407362087677318226432662316816757685443763499532 : Int) * 475202238600184995455927902444831391376545364261101168485221364421251522478692025350486681718731537866127806370464056385 = (476073890258329785387548779596067436131813377879254860078424706862900161407362087677318226432662316816757685443763499532 : Int) * 475202238600184995455927902444831391376545364261101168485221364421251522478692025350486681718731537866127806370464056385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082F02LogY ^ 2) * q11EdgeS005G009082F02LogH1)) = q11EdgeS005G009082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F02LogY ^ 2) 0 5 q11EdgeS005G009082F02LogH1 q11EdgeS005G009082F02LogH0 q11EdgeS005G009082F02LogH1_exact hBridge32
theorem q11EdgeS005G009082F02LogP0_exact : (q11EdgeS005G009082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G009082F02LogP0 := by
  have hBridge1 : q11EdgeS005G009082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G009082F02LogP1_exact : (q11EdgeS005G009082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G009082F02LogP1 := by
  have hBridge1 : q11EdgeS005G009082F02LogP1 = N3.frac (1436934072067211736001) (261989297085352894608321) := by simp only [q11EdgeS005G009082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F02LogY = N3.frac (-37906913249) (511848900639) := by simp only [q11EdgeS005G009082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37906913249 : Int) * (-37906913249 : Int) * (261989297085352894608321 : Int) = (1436934072067211736001 : Int) * 511848900639 * 511848900639 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) = N3.frac (1436934072067211736001) (261989297085352894608321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F02LogY ^ 2) = (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) := pow_two q11EdgeS005G009082F02LogY
  have hBridge10 : (q11EdgeS005G009082F02LogY ^ 2) = N3.frac (1436934072067211736001) (261989297085352894608321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1436934072067211736001 : Int) * (261989297085352894608321 : Int) = (1436934072067211736001 : Int) * 1 * 261989297085352894608321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F02LogP0 * (q11EdgeS005G009082F02LogY ^ 2)) = N3.frac (1436934072067211736001) (261989297085352894608321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1436934072067211736001 : Int) * 261989297085352894608321 = (1436934072067211736001 : Int) * 261989297085352894608321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F02LogP0 * (q11EdgeS005G009082F02LogY ^ 2)) = q11EdgeS005G009082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F02LogY ^ 2) 0 q11EdgeS005G009082F02LogP0 q11EdgeS005G009082F02LogP1 q11EdgeS005G009082F02LogP0_exact hBridge19
theorem q11EdgeS005G009082F02LogP2_exact : (q11EdgeS005G009082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G009082F02LogP2 := by
  have hBridge1 : q11EdgeS005G009082F02LogP2 = N3.frac (2064779527467658851000729269600268119472001) (68638391787277298717983334898693152032002439041) := by simp only [q11EdgeS005G009082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F02LogP1 = N3.frac (1436934072067211736001) (261989297085352894608321) := by simp only [q11EdgeS005G009082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F02LogY = N3.frac (-37906913249) (511848900639) := by simp only [q11EdgeS005G009082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37906913249 : Int) * (-37906913249 : Int) * (261989297085352894608321 : Int) = (1436934072067211736001 : Int) * 511848900639 * 511848900639 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) = N3.frac (1436934072067211736001) (261989297085352894608321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F02LogY ^ 2) = (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) := pow_two q11EdgeS005G009082F02LogY
  have hBridge10 : (q11EdgeS005G009082F02LogY ^ 2) = N3.frac (1436934072067211736001) (261989297085352894608321) := hBridge9.trans hBridge8
  have hInt11 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (68638391787277298717983334898693152032002439041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1436934072067211736001 : Int) * (1436934072067211736001 : Int) * (68638391787277298717983334898693152032002439041 : Int) = (2064779527467658851000729269600268119472001 : Int) * 261989297085352894608321 * 261989297085352894608321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F02LogP1 * (q11EdgeS005G009082F02LogY ^ 2)) = N3.frac (2064779527467658851000729269600268119472001) (68638391787277298717983334898693152032002439041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68638391787277298717983334898693152032002439041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (68638391787277298717983334898693152032002439041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2064779527467658851000729269600268119472001 : Int) * 68638391787277298717983334898693152032002439041 = (2064779527467658851000729269600268119472001 : Int) * 68638391787277298717983334898693152032002439041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F02LogP1 * (q11EdgeS005G009082F02LogY ^ 2)) = q11EdgeS005G009082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F02LogY ^ 2) 1 q11EdgeS005G009082F02LogP1 q11EdgeS005G009082F02LogP2 q11EdgeS005G009082F02LogP1_exact hBridge19
theorem q11EdgeS005G009082F02LogP3_exact : (q11EdgeS005G009082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G009082F02LogP3 := by
  have hBridge1 : q11EdgeS005G009082F02LogP3 = N3.frac (2966952054325116297575744999095291091531531662562840858723208001) (17982524017417838455487580124334866230375438119458249901467690373860161) := by simp only [q11EdgeS005G009082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F02LogP2 = N3.frac (2064779527467658851000729269600268119472001) (68638391787277298717983334898693152032002439041) := by simp only [q11EdgeS005G009082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F02LogY = N3.frac (-37906913249) (511848900639) := by simp only [q11EdgeS005G009082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37906913249 : Int) * (-37906913249 : Int) * (261989297085352894608321 : Int) = (1436934072067211736001 : Int) * 511848900639 * 511848900639 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) = N3.frac (1436934072067211736001) (261989297085352894608321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F02LogY ^ 2) = (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) := pow_two q11EdgeS005G009082F02LogY
  have hBridge10 : (q11EdgeS005G009082F02LogY ^ 2) = N3.frac (1436934072067211736001) (261989297085352894608321) := hBridge9.trans hBridge8
  have hInt11 : (68638391787277298717983334898693152032002439041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17982524017417838455487580124334866230375438119458249901467690373860161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2064779527467658851000729269600268119472001 : Int) * (1436934072067211736001 : Int) * (17982524017417838455487580124334866230375438119458249901467690373860161 : Int) = (2966952054325116297575744999095291091531531662562840858723208001 : Int) * 68638391787277298717983334898693152032002439041 * 261989297085352894608321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F02LogP2 * (q11EdgeS005G009082F02LogY ^ 2)) = N3.frac (2966952054325116297575744999095291091531531662562840858723208001) (17982524017417838455487580124334866230375438119458249901467690373860161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17982524017417838455487580124334866230375438119458249901467690373860161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17982524017417838455487580124334866230375438119458249901467690373860161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2966952054325116297575744999095291091531531662562840858723208001 : Int) * 17982524017417838455487580124334866230375438119458249901467690373860161 = (2966952054325116297575744999095291091531531662562840858723208001 : Int) * 17982524017417838455487580124334866230375438119458249901467690373860161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F02LogP2 * (q11EdgeS005G009082F02LogY ^ 2)) = q11EdgeS005G009082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F02LogY ^ 2) 2 q11EdgeS005G009082F02LogP2 q11EdgeS005G009082F02LogP3 q11EdgeS005G009082F02LogP2_exact hBridge19
theorem q11EdgeS005G009082F02LogP4_exact : (q11EdgeS005G009082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G009082F02LogP4 := by
  have hBridge1 : q11EdgeS005G009082F02LogP4 = N3.frac (4263314497049568571552003316799916473359817196969617303884462268648990466095022944001) (4711228827143775729463022821205656248034621965664793422677735702793735015912450568572920999681) := by simp only [q11EdgeS005G009082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F02LogP3 = N3.frac (2966952054325116297575744999095291091531531662562840858723208001) (17982524017417838455487580124334866230375438119458249901467690373860161) := by simp only [q11EdgeS005G009082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F02LogY = N3.frac (-37906913249) (511848900639) := by simp only [q11EdgeS005G009082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37906913249 : Int) * (-37906913249 : Int) * (261989297085352894608321 : Int) = (1436934072067211736001 : Int) * 511848900639 * 511848900639 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) = N3.frac (1436934072067211736001) (261989297085352894608321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F02LogY ^ 2) = (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) := pow_two q11EdgeS005G009082F02LogY
  have hBridge10 : (q11EdgeS005G009082F02LogY ^ 2) = N3.frac (1436934072067211736001) (261989297085352894608321) := hBridge9.trans hBridge8
  have hInt11 : (17982524017417838455487580124334866230375438119458249901467690373860161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4711228827143775729463022821205656248034621965664793422677735702793735015912450568572920999681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2966952054325116297575744999095291091531531662562840858723208001 : Int) * (1436934072067211736001 : Int) * (4711228827143775729463022821205656248034621965664793422677735702793735015912450568572920999681 : Int) = (4263314497049568571552003316799916473359817196969617303884462268648990466095022944001 : Int) * 17982524017417838455487580124334866230375438119458249901467690373860161 * 261989297085352894608321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F02LogP3 * (q11EdgeS005G009082F02LogY ^ 2)) = N3.frac (4263314497049568571552003316799916473359817196969617303884462268648990466095022944001) (4711228827143775729463022821205656248034621965664793422677735702793735015912450568572920999681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4711228827143775729463022821205656248034621965664793422677735702793735015912450568572920999681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4711228827143775729463022821205656248034621965664793422677735702793735015912450568572920999681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4263314497049568571552003316799916473359817196969617303884462268648990466095022944001 : Int) * 4711228827143775729463022821205656248034621965664793422677735702793735015912450568572920999681 = (4263314497049568571552003316799916473359817196969617303884462268648990466095022944001 : Int) * 4711228827143775729463022821205656248034621965664793422677735702793735015912450568572920999681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F02LogP3 * (q11EdgeS005G009082F02LogY ^ 2)) = q11EdgeS005G009082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F02LogY ^ 2) 3 q11EdgeS005G009082F02LogP3 q11EdgeS005G009082F02LogP4 q11EdgeS005G009082F02LogP3_exact hBridge19
theorem q11EdgeS005G009082F02LogP5_exact : (q11EdgeS005G009082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G009082F02LogP5 := by
  have hBridge1 : q11EdgeS005G009082F02LogP5 = N3.frac (6126101860748613321828375182008909913096234000163489235676703520666835678941380743999129525564233018680001) (1234291528831649338846565980376185432146871076002860177883691855639614344100498767144121251217484513937994302260945601) := by simp only [q11EdgeS005G009082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F02LogP4 = N3.frac (4263314497049568571552003316799916473359817196969617303884462268648990466095022944001) (4711228827143775729463022821205656248034621965664793422677735702793735015912450568572920999681) := by simp only [q11EdgeS005G009082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F02LogY = N3.frac (-37906913249) (511848900639) := by simp only [q11EdgeS005G009082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37906913249 : Int) * (-37906913249 : Int) * (261989297085352894608321 : Int) = (1436934072067211736001 : Int) * 511848900639 * 511848900639 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) = N3.frac (1436934072067211736001) (261989297085352894608321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F02LogY ^ 2) = (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) := pow_two q11EdgeS005G009082F02LogY
  have hBridge10 : (q11EdgeS005G009082F02LogY ^ 2) = N3.frac (1436934072067211736001) (261989297085352894608321) := hBridge9.trans hBridge8
  have hInt11 : (4711228827143775729463022821205656248034621965664793422677735702793735015912450568572920999681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1234291528831649338846565980376185432146871076002860177883691855639614344100498767144121251217484513937994302260945601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4263314497049568571552003316799916473359817196969617303884462268648990466095022944001 : Int) * (1436934072067211736001 : Int) * (1234291528831649338846565980376185432146871076002860177883691855639614344100498767144121251217484513937994302260945601 : Int) = (6126101860748613321828375182008909913096234000163489235676703520666835678941380743999129525564233018680001 : Int) * 4711228827143775729463022821205656248034621965664793422677735702793735015912450568572920999681 * 261989297085352894608321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F02LogP4 * (q11EdgeS005G009082F02LogY ^ 2)) = N3.frac (6126101860748613321828375182008909913096234000163489235676703520666835678941380743999129525564233018680001) (1234291528831649338846565980376185432146871076002860177883691855639614344100498767144121251217484513937994302260945601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1234291528831649338846565980376185432146871076002860177883691855639614344100498767144121251217484513937994302260945601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1234291528831649338846565980376185432146871076002860177883691855639614344100498767144121251217484513937994302260945601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6126101860748613321828375182008909913096234000163489235676703520666835678941380743999129525564233018680001 : Int) * 1234291528831649338846565980376185432146871076002860177883691855639614344100498767144121251217484513937994302260945601 = (6126101860748613321828375182008909913096234000163489235676703520666835678941380743999129525564233018680001 : Int) * 1234291528831649338846565980376185432146871076002860177883691855639614344100498767144121251217484513937994302260945601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F02LogP4 * (q11EdgeS005G009082F02LogY ^ 2)) = q11EdgeS005G009082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F02LogY ^ 2) 4 q11EdgeS005G009082F02LogP4 q11EdgeS005G009082F02LogP5 q11EdgeS005G009082F02LogP4_exact hBridge19
theorem q11EdgeS005G009082F02LogP6_exact : (q11EdgeS005G009082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G009082F02LogP6 := by
  have hBridge1 : q11EdgeS005G009082F02LogP6 = N3.frac (8802804492664027849868164298241364465070500827628587185275401894835840215113129488906114431344535907734733512113639528710416001) (323371170037009396411237779037011402753336453014420485643798205308511848915462387980890258325971536321194139166013195817989579167599982945921) := by simp only [q11EdgeS005G009082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F02LogP5 = N3.frac (6126101860748613321828375182008909913096234000163489235676703520666835678941380743999129525564233018680001) (1234291528831649338846565980376185432146871076002860177883691855639614344100498767144121251217484513937994302260945601) := by simp only [q11EdgeS005G009082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F02LogY = N3.frac (-37906913249) (511848900639) := by simp only [q11EdgeS005G009082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37906913249 : Int) * (-37906913249 : Int) * (261989297085352894608321 : Int) = (1436934072067211736001 : Int) * 511848900639 * 511848900639 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) = N3.frac (1436934072067211736001) (261989297085352894608321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F02LogY ^ 2) = (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) := pow_two q11EdgeS005G009082F02LogY
  have hBridge10 : (q11EdgeS005G009082F02LogY ^ 2) = N3.frac (1436934072067211736001) (261989297085352894608321) := hBridge9.trans hBridge8
  have hInt11 : (1234291528831649338846565980376185432146871076002860177883691855639614344100498767144121251217484513937994302260945601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (323371170037009396411237779037011402753336453014420485643798205308511848915462387980890258325971536321194139166013195817989579167599982945921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6126101860748613321828375182008909913096234000163489235676703520666835678941380743999129525564233018680001 : Int) * (1436934072067211736001 : Int) * (323371170037009396411237779037011402753336453014420485643798205308511848915462387980890258325971536321194139166013195817989579167599982945921 : Int) = (8802804492664027849868164298241364465070500827628587185275401894835840215113129488906114431344535907734733512113639528710416001 : Int) * 1234291528831649338846565980376185432146871076002860177883691855639614344100498767144121251217484513937994302260945601 * 261989297085352894608321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F02LogP5 * (q11EdgeS005G009082F02LogY ^ 2)) = N3.frac (8802804492664027849868164298241364465070500827628587185275401894835840215113129488906114431344535907734733512113639528710416001) (323371170037009396411237779037011402753336453014420485643798205308511848915462387980890258325971536321194139166013195817989579167599982945921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (323371170037009396411237779037011402753336453014420485643798205308511848915462387980890258325971536321194139166013195817989579167599982945921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (323371170037009396411237779037011402753336453014420485643798205308511848915462387980890258325971536321194139166013195817989579167599982945921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8802804492664027849868164298241364465070500827628587185275401894835840215113129488906114431344535907734733512113639528710416001 : Int) * 323371170037009396411237779037011402753336453014420485643798205308511848915462387980890258325971536321194139166013195817989579167599982945921 = (8802804492664027849868164298241364465070500827628587185275401894835840215113129488906114431344535907734733512113639528710416001 : Int) * 323371170037009396411237779037011402753336453014420485643798205308511848915462387980890258325971536321194139166013195817989579167599982945921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F02LogP5 * (q11EdgeS005G009082F02LogY ^ 2)) = q11EdgeS005G009082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F02LogY ^ 2) 5 q11EdgeS005G009082F02LogP5 q11EdgeS005G009082F02LogP6 q11EdgeS005G009082F02LogP5_exact hBridge19
def q11EdgeS005G009082F02LogPositive : QI := ⟨((1442668900085 : Rat) / 549755813888), ((2885337800173 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G009082F02LogPositive_exact : logPos q11EdgeS005G009082F02LogArgument q11EdgeS005G009082F02LogK = q11EdgeS005G009082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G009082F02LogArgument q11EdgeS005G009082F02LogK q11EdgeS005G009082F02LogDown q11EdgeS005G009082F02LogUp q11EdgeS005G009082F02LogY q11EdgeS005G009082F02LogH0 q11EdgeS005G009082F02LogP6 q11EdgeS005G009082F02LogPositive
    q11EdgeS005G009082F02LogDown_exact q11EdgeS005G009082F02LogUp_exact q11EdgeS005G009082F02LogY_exact q11EdgeS005G009082F02LogH0_exact q11EdgeS005G009082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F02LogDown = N3.frac (236970993695) (274877906944) := by simp only [q11EdgeS005G009082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082F02LogUp = N3.frac (947883974781) (1099511627776) := by simp only [q11EdgeS005G009082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082F02LogY = N3.frac (-37906913249) (511848900639) := by simp only [q11EdgeS005G009082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G009082F02LogH0 = N3.frac (476073890258329785387548779596067436131813377879254860078424706862900161407362087677318226432662316816757685443763499532) (475202238600184995455927902444831391376545364261101168485221364421251522478692025350486681718731537866127806370464056385) := by simp only [q11EdgeS005G009082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082F02LogP6 = N3.frac (8802804492664027849868164298241364465070500827628587185275401894835840215113129488906114431344535907734733512113639528710416001) (323371170037009396411237779037011402753336453014420485643798205308511848915462387980890258325971536321194139166013195817989579167599982945921) := by simp only [q11EdgeS005G009082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (236970993695 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G009082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (511848900639 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-37906913249 : Int) * 1 < (0 : Int) * 511848900639 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G009082F02LogY) = N3.frac (37906913249) (511848900639) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-37906913249) (511848900639))
  have hInt18 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (475202238600184995455927902444831391376545364261101168485221364421251522478692025350486681718731537866127806370464056385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (243231743408696460186139907442032188023801489586756433640718868297573180269223509478302926701343836670355317646590688020926758530015 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-37906913249 : Int) * (476073890258329785387548779596067436131813377879254860078424706862900161407362087677318226432662316816757685443763499532 : Int) * (243231743408696460186139907442032188023801489586756433640718868297573180269223509478302926701343836670355317646590688020926758530015 : Int) = (-18046491658136453374318599432903949563002497844326569577754478699630211355016972407515633914349469183684187411570773044832176099468 : Int) * 511848900639 * 475202238600184995455927902444831391376545364261101168485221364421251522478692025350486681718731537866127806370464056385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogH0) = N3.frac (-18046491658136453374318599432903949563002497844326569577754478699630211355016972407515633914349469183684187411570773044832176099468) (243231743408696460186139907442032188023801489586756433640718868297573180269223509478302926701343836670355317646590688020926758530015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (243231743408696460186139907442032188023801489586756433640718868297573180269223509478302926701343836670355317646590688020926758530015 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (243231743408696460186139907442032188023801489586756433640718868297573180269223509478302926701343836670355317646590688020926758530015 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-18046491658136453374318599432903949563002497844326569577754478699630211355016972407515633914349469183684187411570773044832176099468 : Int) * (243231743408696460186139907442032188023801489586756433640718868297573180269223509478302926701343836670355317646590688020926758530015 : Int) = (-36092983316272906748637198865807899126004995688653139155508957399260422710033944815031267828698938367368374823141546089664352198936 : Int) * 1 * 243231743408696460186139907442032188023801489586756433640718868297573180269223509478302926701343836670355317646590688020926758530015 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogH0)) = N3.frac (-36092983316272906748637198865807899126004995688653139155508957399260422710033944815031267828698938367368374823141546089664352198936) (243231743408696460186139907442032188023801489586756433640718868297573180269223509478302926701343836670355317646590688020926758530015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (323371170037009396411237779037011402753336453014420485643798205308511848915462387980890258325971536321194139166013195817989579167599982945921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (165517177881790396496405009145318286591402521164714803190458593535523003696484687736372365664653247367609078527813826592004998436094307998984812439343519 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37906913249 : Int) * (8802804492664027849868164298241364465070500827628587185275401894835840215113129488906114431344535907734733512113639528710416001 : Int) * (165517177881790396496405009145318286591402521164714803190458593535523003696484687736372365664653247367609078527813826592004998436094307998984812439343519 : Int) = (333687146251322760607872500140314366040818765541899556824667749801152416130318898256867787654644289084666011347824824244482984192608497249 : Int) * 511848900639 * 323371170037009396411237779037011402753336453014420485643798205308511848915462387980890258325971536321194139166013195817989579167599982945921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G009082F02LogY) * q11EdgeS005G009082F02LogP6) = N3.frac (333687146251322760607872500140314366040818765541899556824667749801152416130318898256867787654644289084666011347824824244482984192608497249) (165517177881790396496405009145318286591402521164714803190458593535523003696484687736372365664653247367609078527813826592004998436094307998984812439343519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (511848900639 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-37906913249 : Int) * (-37906913249 : Int) * (261989297085352894608321 : Int) = (1436934072067211736001 : Int) * 511848900639 * 511848900639 := by decide +kernel
  have hBridge37 : (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) = N3.frac (1436934072067211736001) (261989297085352894608321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G009082F02LogY ^ 2) = (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogY) := pow_two q11EdgeS005G009082F02LogY
  have hBridge39 : (q11EdgeS005G009082F02LogY ^ 2) = N3.frac (1436934072067211736001) (261989297085352894608321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 261989297085352894608321 - (1436934072067211736001 : Int) * 1) * (261989297085352894608321 : Int) = (260552363013285682872320 : Int) * 1 * 261989297085352894608321 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G009082F02LogY ^ 2)) = N3.frac (260552363013285682872320) (261989297085352894608321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (165517177881790396496405009145318286591402521164714803190458593535523003696484687736372365664653247367609078527813826592004998436094307998984812439343519 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (261989297085352894608321 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (164609364947992304567905517785598919166284715580340871608416797243487128866609047812595686566630395563334291608346332049855073609368950412936095444500480 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (260552363013285682872320 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (333687146251322760607872500140314366040818765541899556824667749801152416130318898256867787654644289084666011347824824244482984192608497249 : Int) * 261989297085352894608321 * (164609364947992304567905517785598919166284715580340871608416797243487128866609047812595686566630395563334291608346332049855073609368950412936095444500480 : Int) = (333687146251322760607872500140314366040818765541899556824667749801152416130318898256867787654644289084666011347824824244482984192608497249 : Int) * 165517177881790396496405009145318286591402521164714803190458593535523003696484687736372365664653247367609078527813826592004998436094307998984812439343519 * (260552363013285682872320 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G009082F02LogY) * q11EdgeS005G009082F02LogP6) / ((1 : Rat) - (q11EdgeS005G009082F02LogY ^ 2))) = N3.frac (333687146251322760607872500140314366040818765541899556824667749801152416130318898256867787654644289084666011347824824244482984192608497249) (164609364947992304567905517785598919166284715580340871608416797243487128866609047812595686566630395563334291608346332049855073609368950412936095444500480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (164609364947992304567905517785598919166284715580340871608416797243487128866609047812595686566630395563334291608346332049855073609368950412936095444500480 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (82304682473996152283952758892799459583142357790170435804208398621743564433304523906297843283315197781667145804173166024927536804684475206468047722250240 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (333687146251322760607872500140314366040818765541899556824667749801152416130318898256867787654644289084666011347824824244482984192608497249 : Int) * (82304682473996152283952758892799459583142357790170435804208398621743564433304523906297843283315197781667145804173166024927536804684475206468047722250240 : Int) = (333687146251322760607872500140314366040818765541899556824667749801152416130318898256867787654644289084666011347824824244482984192608497249 : Int) * 1 * 164609364947992304567905517785598919166284715580340871608416797243487128866609047812595686566630395563334291608346332049855073609368950412936095444500480 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G009082F02LogY) * q11EdgeS005G009082F02LogP6) / ((1 : Rat) - (q11EdgeS005G009082F02LogY ^ 2)))) = N3.frac (333687146251322760607872500140314366040818765541899556824667749801152416130318898256867787654644289084666011347824824244482984192608497249) (82304682473996152283952758892799459583142357790170435804208398621743564433304523906297843283315197781667145804173166024927536804684475206468047722250240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G009082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G009082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G009082F02LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G009082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((947883974781 : Int) * 274877906944 - (236970993695 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G009082F02LogUp - q11EdgeS005G009082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (947883974780 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (236970993695 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (947883974780 : Int) = (1 : Int) * 1099511627776 * (236970993695 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082F02LogUp - q11EdgeS005G009082F02LogDown) / q11EdgeS005G009082F02LogDown) = N3.frac (1) (947883974780) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (243231743408696460186139907442032188023801489586756433640718868297573180269223509478302926701343836670355317646590688020926758530015 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (82304682473996152283952758892799459583142357790170435804208398621743564433304523906297843283315197781667145804173166024927536804684475206468047722250240 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1267492110099540745172872486949111677580392309968624711384809338774850892272889668156986786563054045837674045384266756783884066792140918179607934922653696 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-36092983316272906748637198865807899126004995688653139155508957399260422710033944815031267828698938367368374823141546089664352198936 : Int) * 82304682473996152283952758892799459583142357790170435804208398621743564433304523906297843283315197781667145804173166024927536804684475206468047722250240 - (333687146251322760607872500140314366040818765541899556824667749801152416130318898256867787654644289084666011347824824244482984192608497249 : Int) * 243231743408696460186139907442032188023801489586756433640718868297573180269223509478302926701343836670355317646590688020926758530015) * (1267492110099540745172872486949111677580392309968624711384809338774850892272889668156986786563054045837674045384266756783884066792140918179607934922653696 : Int) = (-188082241825085181511892423668841317112888603080859319870252900699002789758744994979247124712798207617653726979178908626880804309402933853058009061414665 : Int) * 243231743408696460186139907442032188023801489586756433640718868297573180269223509478302926701343836670355317646590688020926758530015 * 82304682473996152283952758892799459583142357790170435804208398621743564433304523906297843283315197781667145804173166024927536804684475206468047722250240 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F02LogY) * q11EdgeS005G009082F02LogP6) / ((1 : Rat) - (q11EdgeS005G009082F02LogY ^ 2))))) = N3.frac (-188082241825085181511892423668841317112888603080859319870252900699002789758744994979247124712798207617653726979178908626880804309402933853058009061414665) (1267492110099540745172872486949111677580392309968624711384809338774850892272889668156986786563054045837674045384266756783884066792140918179607934922653696) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G009082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1267492110099540745172872486949111677580392309968624711384809338774850892272889668156986786563054045837674045384266756783884066792140918179607934922653696 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (604387335824747440897403949236446226873584895119011264507679623973298498283810457304471390992667220038258574192174318687383683582373103227428405248000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-188082241825085181511892423668841317112888603080859319870252900699002789758744994979247124712798207617653726979178908626880804309402933853058009061414665 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1267492110099540745172872486949111677580392309968624711384809338774850892272889668156986786563054045837674045384266756783884066792140918179607934922653696) * (604387335824747440897403949236446226873584895119011264507679623973298498283810457304471390992667220038258574192174318687383683582373103227428405248000000000000000000000 : Int) = (1586032909471895510114661491654541144182400960567977888307114029718439562251255176088564199184626904464704334735053798626057165255684733799978470584591496942502982653539 : Int) * 1267492110099540745172872486949111677580392309968624711384809338774850892272889668156986786563054045837674045384266756783884066792140918179607934922653696 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F02LogY) * q11EdgeS005G009082F02LogP6) / ((1 : Rat) - (q11EdgeS005G009082F02LogY ^ 2))))) + ((q11EdgeS005G009082F02LogK : Rat) * L2.lo)) = N3.frac (1586032909471895510114661491654541144182400960567977888307114029718439562251255176088564199184626904464704334735053798626057165255684733799978470584591496942502982653539) (604387335824747440897403949236446226873584895119011264507679623973298498283810457304471390992667220038258574192174318687383683582373103227428405248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (243231743408696460186139907442032188023801489586756433640718868297573180269223509478302926701343836670355317646590688020926758530015 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (82304682473996152283952758892799459583142357790170435804208398621743564433304523906297843283315197781667145804173166024927536804684475206468047722250240 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2112486850165901241954787478248519462633987183281041185641348897958084820454816113594977977605090076396123408973777927973140111320234863632679891537756160 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-36092983316272906748637198865807899126004995688653139155508957399260422710033944815031267828698938367368374823141546089664352198936 : Int) * 82304682473996152283952758892799459583142357790170435804208398621743564433304523906297843283315197781667145804173166024927536804684475206468047722250240 + (333687146251322760607872500140314366040818765541899556824667749801152416130318898256867787654644289084666011347824824244482984192608497249 : Int) * 243231743408696460186139907442032188023801489586756433640718868297573180269223509478302926701343836670355317646590688020926758530015) * (2112486850165901241954787478248519462633987183281041185641348897958084820454816113594977977605090076396123408973777927973140111320234863632679891537756160 : Int) = (-313470403041791506579646471546357657733140468997308771087123683654420983320085199141383851484553160149656606558458501522885485508027006295241461199498993 : Int) * 243231743408696460186139907442032188023801489586756433640718868297573180269223509478302926701343836670355317646590688020926758530015 * 82304682473996152283952758892799459583142357790170435804208398621743564433304523906297843283315197781667145804173166024927536804684475206468047722250240 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F02LogY) * q11EdgeS005G009082F02LogP6) / ((1 : Rat) - (q11EdgeS005G009082F02LogY ^ 2))))) = N3.frac (-313470403041791506579646471546357657733140468997308771087123683654420983320085199141383851484553160149656606558458501522885485508027006295241461199498993) (2112486850165901241954787478248519462633987183281041185641348897958084820454816113594977977605090076396123408973777927973140111320234863632679891537756160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2112486850165901241954787478248519462633987183281041185641348897958084820454816113594977977605090076396123408973777927973140111320234863632679891537756160 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (947883974780 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (2112486850165901241954787478248519462633987183281041185641348897958084820454816113594977977605090076396123408973777927973140111320234863632679891537756160 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-313470403041791506579646471546357657733140468997308771087123683654420983320085199141383851484553160149656606558458501522885485508027006295241461199498993 : Int) * 947883974780 + (1 : Int) * 2112486850165901241954787478248519462633987183281041185641348897958084820454816113594977977605090076396123408973777927973140111320234863632679891537756160) * (2112486850165901241954787478248519462633987183281041185641348897958084820454816113594977977605090076396123408973777927973140111320234863632679891537756160 : Int) = (-313470403039562872161962386514911392186593279102180130516731782988384755579779688729814726261036025020561445091257772729302981634004564926713027152801521 : Int) * 2112486850165901241954787478248519462633987183281041185641348897958084820454816113594977977605090076396123408973777927973140111320234863632679891537756160 * 947883974780 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F02LogY) * q11EdgeS005G009082F02LogP6) / ((1 : Rat) - (q11EdgeS005G009082F02LogY ^ 2))))) + ((q11EdgeS005G009082F02LogUp - q11EdgeS005G009082F02LogDown) / q11EdgeS005G009082F02LogDown)) = N3.frac (-313470403039562872161962386514911392186593279102180130516731782988384755579779688729814726261036025020561445091257772729302981634004564926713027152801521) (2112486850165901241954787478248519462633987183281041185641348897958084820454816113594977977605090076396123408973777927973140111320234863632679891537756160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G009082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2112486850165901241954787478248519462633987183281041185641348897958084820454816113594977977605090076396123408973777927973140111320234863632679891537756160 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (201462445274915813632467983078815408957861631706337088169226541324432832761270152434823796997555740012752858064058106229127894527457701075809468416000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-313470403039562872161962386514911392186593279102180130516731782988384755579779688729814726261036025020561445091257772729302981634004564926713027152801521 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 2112486850165901241954787478248519462633987183281041185641348897958084820454816113594977977605090076396123408973777927973140111320234863632679891537756160) * (201462445274915813632467983078815408957861631706337088169226541324432832761270152434823796997555740012752858064058106229127894527457701075809468416000000000000000000000 : Int) = (528677636490846009420993731299495206576352860899671499361924521414110088365993613265505199428193860567396232615942002148450652399194560493192383222630746057618847976927 : Int) * 2112486850165901241954787478248519462633987183281041185641348897958084820454816113594977977605090076396123408973777927973140111320234863632679891537756160 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F02LogY) * q11EdgeS005G009082F02LogP6) / ((1 : Rat) - (q11EdgeS005G009082F02LogY ^ 2))))) + ((q11EdgeS005G009082F02LogUp - q11EdgeS005G009082F02LogDown) / q11EdgeS005G009082F02LogDown)) + ((q11EdgeS005G009082F02LogK : Rat) * L2.hi)) = N3.frac (528677636490846009420993731299495206576352860899671499361924521414110088365993613265505199428193860567396232615942002148450652399194560493192383222630746057618847976927) (201462445274915813632467983078815408957861631706337088169226541324432832761270152434823796997555740012752858064058106229127894527457701075809468416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (604387335824747440897403949236446226873584895119011264507679623973298498283810457304471390992667220038258574192174318687383683582373103227428405248000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2885337800170 : Int) * 604387335824747440897403949236446226873584895119011264507679623973298498283810457304471390992667220038258574192174318687383683582373103227428405248000000000000000000000 ≤ (1586032909471895510114661491654541144182400960567977888307114029718439562251255176088564199184626904464704334735053798626057165255684733799978470584591496942502982653539 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1586032909471895510114661491654541144182400960567977888307114029718439562251255176088564199184626904464704334735053798626057165255684733799978470584591496942502982653539 : Int) * 1099511627776 < ((2885337800170 : Int)+1) * 604387335824747440897403949236446226873584895119011264507679623973298498283810457304471390992667220038258574192174318687383683582373103227428405248000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F02LogY) * q11EdgeS005G009082F02LogP6) / ((1 : Rat) - (q11EdgeS005G009082F02LogY ^ 2))))) + ((q11EdgeS005G009082F02LogK : Rat) * L2.lo))) = N3.frac (2885337800170) 1099511627776 := root129_rdn_cert (2885337800170 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (201462445274915813632467983078815408957861631706337088169226541324432832761270152434823796997555740012752858064058106229127894527457701075809468416000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2885337800173 : Int)-1) * 201462445274915813632467983078815408957861631706337088169226541324432832761270152434823796997555740012752858064058106229127894527457701075809468416000000000000000000000 < (528677636490846009420993731299495206576352860899671499361924521414110088365993613265505199428193860567396232615942002148450652399194560493192383222630746057618847976927 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (528677636490846009420993731299495206576352860899671499361924521414110088365993613265505199428193860567396232615942002148450652399194560493192383222630746057618847976927 : Int) * 1099511627776 ≤ (2885337800173 : Int) * 201462445274915813632467983078815408957861631706337088169226541324432832761270152434823796997555740012752858064058106229127894527457701075809468416000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F02LogY) * q11EdgeS005G009082F02LogP6) / ((1 : Rat) - (q11EdgeS005G009082F02LogY ^ 2))))) + ((q11EdgeS005G009082F02LogUp - q11EdgeS005G009082F02LogDown) / q11EdgeS005G009082F02LogDown)) + ((q11EdgeS005G009082F02LogK : Rat) * L2.hi))) = N3.frac (2885337800173) 1099511627776 := root129_rup_cert (2885337800173 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G009082F02LogPositive.lo = N3.frac (1442668900085) (549755813888) := by simp only [q11EdgeS005G009082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G009082F02LogPositive.hi = N3.frac (2885337800173) (1099511627776) := by simp only [q11EdgeS005G009082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2885337800170 : Int) * 549755813888 = (1442668900085 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F02LogY) * q11EdgeS005G009082F02LogP6) / ((1 : Rat) - (q11EdgeS005G009082F02LogY ^ 2))))) + ((q11EdgeS005G009082F02LogK : Rat) * L2.lo))) = q11EdgeS005G009082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2885337800173 : Int) * 1099511627776 = (2885337800173 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G009082F02LogY * q11EdgeS005G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F02LogY) * q11EdgeS005G009082F02LogP6) / ((1 : Rat) - (q11EdgeS005G009082F02LogY ^ 2))))) + ((q11EdgeS005G009082F02LogUp - q11EdgeS005G009082F02LogDown) / q11EdgeS005G009082F02LogDown)) + ((q11EdgeS005G009082F02LogK : Rat) * L2.hi))) = q11EdgeS005G009082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G009082F02LogValue : QI := ⟨((1442668900085 : Rat) / 549755813888), ((2885337800173 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G009082F02LogValue_exact : logI q11EdgeS005G009082F02LogArgument = q11EdgeS005G009082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G009082F02LogArgument q11EdgeS005G009082F02LogK q11EdgeS005G009082F02LogPositive q11EdgeS005G009082F02LogValue q11EdgeS005G009082F02LogK_exact q11EdgeS005G009082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F02LogArgument = N3.frac (392360312374468716195907161390402097435321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28445248654619148752787401572908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28445248654619148752787401572908025000000 < (392360312374468716195907161390402097435321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G009082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082F02LogPositive.lo = N3.frac (1442668900085) (549755813888) := by simp only [q11EdgeS005G009082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G009082F02LogPositive.hi = N3.frac (2885337800173) (1099511627776) := by simp only [q11EdgeS005G009082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G009082F02LogValue.lo = N3.frac (1442668900085) (549755813888) := by simp only [q11EdgeS005G009082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G009082F02LogValue.hi = N3.frac (2885337800173) (1099511627776) := by simp only [q11EdgeS005G009082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1442668900085 : Int) * 549755813888 = (1442668900085 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082F02LogPositive.lo = q11EdgeS005G009082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2885337800173 : Int) * 1099511627776 = (2885337800173 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G009082F02LogPositive.hi = q11EdgeS005G009082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G009082F02AtanMagnitude : Rat := ((596045046442504627861 : Rat) / 192589239018750000000)
def q11EdgeS005G009082F02AtanReduced : Rat := ((192589239018750000000 : Rat) / 596045046442504627861)
def q11EdgeS005G009082F02AtanRatio : Rat := ((10253641743087963067 : Rat) / 151574672046398147732)
def q11EdgeS005G009082F02AtanDown : Rat := ((18594792539 : Rat) / 274877906944)
def q11EdgeS005G009082F02AtanUp : Rat := ((74379170157 : Rat) / 1099511627776)
def q11EdgeS005G009082F02AtanIndex : Nat := 1
theorem q11EdgeS005G009082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G009082F02AtanArgument = q11EdgeS005G009082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G009082F02AtanArgument = N3.frac (596045046442504627861) (192589239018750000000) := by simp only [q11EdgeS005G009082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 192589239018750000000 ≤ (596045046442504627861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G009082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082F02AtanMagnitude = N3.frac (596045046442504627861) (192589239018750000000) := by simp only [q11EdgeS005G009082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (596045046442504627861 : Int) * 192589239018750000000 = (596045046442504627861 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082F02AtanArgument = q11EdgeS005G009082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G009082F02AtanMagnitude = q11EdgeS005G009082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G009082F02AtanMagnitude = N3.frac (596045046442504627861) (192589239018750000000) := by simp only [q11EdgeS005G009082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 192589239018750000000 < (596045046442504627861 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G009082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (596045046442504627861 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (596045046442504627861 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 192589239018750000000 * (596045046442504627861 : Int) = (192589239018750000000 : Int) * 1 * (596045046442504627861 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G009082F02AtanMagnitude) = N3.frac (192589239018750000000) (596045046442504627861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G009082F02AtanReduced = N3.frac (192589239018750000000) (596045046442504627861) := by simp only [q11EdgeS005G009082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (596045046442504627861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (596045046442504627861 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (192589239018750000000 : Int) * 596045046442504627861 = (192589239018750000000 : Int) * 596045046442504627861 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G009082F02AtanMagnitude) = q11EdgeS005G009082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G009082F02AtanIndex_exact : atIdx q11EdgeS005G009082F02AtanReduced = q11EdgeS005G009082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G009082F02AtanReduced = N3.frac (192589239018750000000) (596045046442504627861) := by simp only [q11EdgeS005G009082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (596045046442504627861 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 596045046442504627861 ≤ (192589239018750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (596045046442504627861 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (192589239018750000000 : Int) * 8 < (3 : Int) * 596045046442504627861 := by decide +kernel
  have hBridge25 : q11EdgeS005G009082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G009082F02AtanIndex]
theorem q11EdgeS005G009082F02AtanRatio_exact : (q11EdgeS005G009082F02AtanReduced - (q11EdgeS005G009082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G009082F02AtanReduced * ((q11EdgeS005G009082F02AtanIndex : Rat) / 4)) = q11EdgeS005G009082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G009082F02AtanReduced = N3.frac (192589239018750000000) (596045046442504627861) := by simp only [q11EdgeS005G009082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G009082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G009082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G009082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G009082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (596045046442504627861 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2384180185770018511444 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((192589239018750000000 : Int) * 4 - (1 : Int) * 596045046442504627861) * (2384180185770018511444 : Int) = (174311909632495372139 : Int) * 596045046442504627861 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G009082F02AtanReduced - ((q11EdgeS005G009082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (174311909632495372139) (2384180185770018511444) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (596045046442504627861 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (596045046442504627861 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (192589239018750000000 : Int) * (1 : Int) * (596045046442504627861 : Int) = (48147309754687500000 : Int) * 596045046442504627861 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082F02AtanReduced * ((q11EdgeS005G009082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (48147309754687500000) (596045046442504627861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (596045046442504627861 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (596045046442504627861 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 596045046442504627861 + (48147309754687500000 : Int) * 1) * (596045046442504627861 : Int) = (644192356197192127861 : Int) * 1 * 596045046442504627861 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G009082F02AtanReduced * ((q11EdgeS005G009082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (644192356197192127861) (596045046442504627861) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2384180185770018511444 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (596045046442504627861 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (151574672046398147732 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (644192356197192127861 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (174311909632495372139 : Int) * 596045046442504627861 * (151574672046398147732 : Int) = (10253641743087963067 : Int) * 2384180185770018511444 * (644192356197192127861 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G009082F02AtanReduced - ((q11EdgeS005G009082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082F02AtanReduced * ((q11EdgeS005G009082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10253641743087963067) (151574672046398147732) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G009082F02AtanRatio = N3.frac (10253641743087963067) (151574672046398147732) := by simp only [q11EdgeS005G009082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (151574672046398147732 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (151574672046398147732 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (10253641743087963067 : Int) * 151574672046398147732 = (10253641743087963067 : Int) * 151574672046398147732 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G009082F02AtanReduced - ((q11EdgeS005G009082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082F02AtanReduced * ((q11EdgeS005G009082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G009082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G009082F02AtanDown_exact : rdn q11EdgeS005G009082F02AtanRatio = q11EdgeS005G009082F02AtanDown := by
  have hBridge1 : q11EdgeS005G009082F02AtanRatio = N3.frac (10253641743087963067) (151574672046398147732) := by simp only [q11EdgeS005G009082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (151574672046398147732 : Nat) := by decide +kernel
  have hInt3 : (74379170156 : Int) * 151574672046398147732 ≤ (10253641743087963067 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (10253641743087963067 : Int) * 1099511627776 < ((74379170156 : Int)+1) * 151574672046398147732 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G009082F02AtanRatio) = N3.frac (74379170156) 1099511627776 := root129_rdn_cert (74379170156 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082F02AtanDown = N3.frac (18594792539) (274877906944) := by simp only [q11EdgeS005G009082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (74379170156 : Int) * 274877906944 = (18594792539 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G009082F02AtanRatio) = q11EdgeS005G009082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G009082F02AtanUp_exact : rup q11EdgeS005G009082F02AtanRatio = q11EdgeS005G009082F02AtanUp := by
  have hBridge1 : q11EdgeS005G009082F02AtanRatio = N3.frac (10253641743087963067) (151574672046398147732) := by simp only [q11EdgeS005G009082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (151574672046398147732 : Nat) := by decide +kernel
  have hInt3 : ((74379170157 : Int)-1) * 151574672046398147732 < (10253641743087963067 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (10253641743087963067 : Int) * 1099511627776 ≤ (74379170157 : Int) * 151574672046398147732 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G009082F02AtanRatio) = N3.frac (74379170157) 1099511627776 := root129_rup_cert (74379170157 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082F02AtanUp = N3.frac (74379170157) (1099511627776) := by simp only [q11EdgeS005G009082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (74379170157 : Int) * 1099511627776 = (74379170157 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G009082F02AtanRatio) = q11EdgeS005G009082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G009082F02AtanH0 : Rat := ((8520016415253384362926188171449667359828601198330709349194765461841926598602849573633587896696284885990733194889256413 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G009082F02AtanH1 : Rat := ((37541400923346263995963052742833831814590455741628297649111083079943278810611316674046708244187 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G009082F02AtanH2 : Rat := ((297958234981374370347290166294238391915249346560681546905922566978377133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G009082F02AtanH3 : Rat := ((563185965230179901063611262052276985267990768975 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G009082F02AtanH4 : Rat := ((828024604198941507011807 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G009082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082F02AtanP1 : Rat := ((345766309568450066521 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G009082F02AtanP2 : Rat := ((119554340832585244026676760105729325043441 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G009082F02AtanP3 : Rat := ((41337863222571659754125709369203900653998453043433467664738761 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G009082F02AtanP4 : Rat := ((14293240411913959379894753466518488992656001476115902838678420436461600216537120481 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G009082F02AtanP5 : Rat := ((4942120989002122823315273365012717537269124151246857700300419033618217355939443407156308770690241516601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G009082F02AtanP6 : Rat := ((1708818935808042606735468243070236555017893795511000655336788005235512211667370765708034408951610799657373520906394375815121 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G009082F02AtanH6_exact : hsum (-q11EdgeS005G009082F02AtanDown ^ 2) 6 0 = q11EdgeS005G009082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G009082F02AtanDown = N3.frac (18594792539) (274877906944) := by simp only [q11EdgeS005G009082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18594792539 : Int) * (18594792539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (345766309568450066521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F02AtanDown ^ 2) = (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) := pow_two q11EdgeS005G009082F02AtanDown
  have hBridge8 : (q11EdgeS005G009082F02AtanDown ^ 2) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F02AtanDown ^ 2)) = N3.frac (-345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G009082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G009082F02AtanH5_exact : hsum (-q11EdgeS005G009082F02AtanDown ^ 2) 5 1 = q11EdgeS005G009082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G009082F02AtanDown = N3.frac (18594792539) (274877906944) := by simp only [q11EdgeS005G009082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18594792539 : Int) * (18594792539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (345766309568450066521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F02AtanDown ^ 2) = (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) := pow_two q11EdgeS005G009082F02AtanDown
  have hBridge8 : (q11EdgeS005G009082F02AtanDown ^ 2) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F02AtanDown ^ 2)) = N3.frac (-345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-345766309568450066521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F02AtanDown ^ 2)) * q11EdgeS005G009082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082F02AtanDown ^ 2)) * q11EdgeS005G009082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082F02AtanDown ^ 2)) * q11EdgeS005G009082F02AtanH6)) = q11EdgeS005G009082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F02AtanDown ^ 2) 5 0 q11EdgeS005G009082F02AtanH6 q11EdgeS005G009082F02AtanH5 q11EdgeS005G009082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c4cf119745ef5720 : q11EdgeS005G009082F02AtanH4 = N3.frac (828024604198941507011807) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G009082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F02AtanH4_exact : hsum (-q11EdgeS005G009082F02AtanDown ^ 2) 4 2 = q11EdgeS005G009082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G009082F02AtanDown = N3.frac (18594792539) (274877906944) := by simp only [q11EdgeS005G009082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18594792539 : Int) * (18594792539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (345766309568450066521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F02AtanDown ^ 2) = (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) := pow_two q11EdgeS005G009082F02AtanDown
  have hBridge8 : (q11EdgeS005G009082F02AtanDown ^ 2) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F02AtanDown ^ 2)) = N3.frac (-345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F02AtanH4 = N3.frac (828024604198941507011807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c4cf119745ef5720
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-345766309568450066521 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-345766309568450066521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F02AtanDown ^ 2)) * q11EdgeS005G009082F02AtanH5) = N3.frac (-345766309568450066521) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-345766309568450066521 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828024604198941507011807 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082F02AtanDown ^ 2)) * q11EdgeS005G009082F02AtanH5)) = N3.frac (828024604198941507011807) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828024604198941507011807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828024604198941507011807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082F02AtanDown ^ 2)) * q11EdgeS005G009082F02AtanH5)) = q11EdgeS005G009082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F02AtanDown ^ 2) 4 1 q11EdgeS005G009082F02AtanH5 q11EdgeS005G009082F02AtanH4 q11EdgeS005G009082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f0bd10aa2f4859b6 : q11EdgeS005G009082F02AtanH3 = N3.frac (563185965230179901063611262052276985267990768975) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G009082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F02AtanH3_exact : hsum (-q11EdgeS005G009082F02AtanDown ^ 2) 3 3 = q11EdgeS005G009082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G009082F02AtanDown = N3.frac (18594792539) (274877906944) := by simp only [q11EdgeS005G009082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18594792539 : Int) * (18594792539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (345766309568450066521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F02AtanDown ^ 2) = (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) := pow_two q11EdgeS005G009082F02AtanDown
  have hBridge8 : (q11EdgeS005G009082F02AtanDown ^ 2) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F02AtanDown ^ 2)) = N3.frac (-345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F02AtanH3 = N3.frac (563185965230179901063611262052276985267990768975) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f0bd10aa2f4859b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F02AtanH4 = N3.frac (828024604198941507011807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c4cf119745ef5720
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-345766309568450066521 : Int) * (828024604198941507011807 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-286303011625744547924283121389012677082413447 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F02AtanDown ^ 2)) * q11EdgeS005G009082F02AtanH4) = N3.frac (-286303011625744547924283121389012677082413447) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-286303011625744547924283121389012677082413447 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563185965230179901063611262052276985267990768975 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082F02AtanDown ^ 2)) * q11EdgeS005G009082F02AtanH4)) = N3.frac (563185965230179901063611262052276985267990768975) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563185965230179901063611262052276985267990768975 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563185965230179901063611262052276985267990768975 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082F02AtanDown ^ 2)) * q11EdgeS005G009082F02AtanH4)) = q11EdgeS005G009082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F02AtanDown ^ 2) 3 2 q11EdgeS005G009082F02AtanH4 q11EdgeS005G009082F02AtanH3 q11EdgeS005G009082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7e4fe6440c18bd4f : q11EdgeS005G009082F02AtanH2 = N3.frac (297958234981374370347290166294238391915249346560681546905922566978377133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G009082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F02AtanH2_exact : hsum (-q11EdgeS005G009082F02AtanDown ^ 2) 2 4 = q11EdgeS005G009082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G009082F02AtanDown = N3.frac (18594792539) (274877906944) := by simp only [q11EdgeS005G009082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18594792539 : Int) * (18594792539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (345766309568450066521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F02AtanDown ^ 2) = (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) := pow_two q11EdgeS005G009082F02AtanDown
  have hBridge8 : (q11EdgeS005G009082F02AtanDown ^ 2) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F02AtanDown ^ 2)) = N3.frac (-345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F02AtanH2 = N3.frac (297958234981374370347290166294238391915249346560681546905922566978377133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7e4fe6440c18bd4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F02AtanH3 = N3.frac (563185965230179901063611262052276985267990768975) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f0bd10aa2f4859b6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-345766309568450066521 : Int) * (563185965230179901063611262052276985267990768975 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-194730732798384739195539398127054598807862159289664152910852692985975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F02AtanDown ^ 2)) * q11EdgeS005G009082F02AtanH3) = N3.frac (-194730732798384739195539398127054598807862159289664152910852692985975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-194730732798384739195539398127054598807862159289664152910852692985975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297958234981374370347290166294238391915249346560681546905922566978377133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082F02AtanDown ^ 2)) * q11EdgeS005G009082F02AtanH3)) = N3.frac (297958234981374370347290166294238391915249346560681546905922566978377133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297958234981374370347290166294238391915249346560681546905922566978377133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297958234981374370347290166294238391915249346560681546905922566978377133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082F02AtanDown ^ 2)) * q11EdgeS005G009082F02AtanH3)) = q11EdgeS005G009082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F02AtanDown ^ 2) 2 3 q11EdgeS005G009082F02AtanH3 q11EdgeS005G009082F02AtanH2 q11EdgeS005G009082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5ad4a7a0e657846c : q11EdgeS005G009082F02AtanH1 = N3.frac (37541400923346263995963052742833831814590455741628297649111083079943278810611316674046708244187) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G009082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F02AtanH1_exact : hsum (-q11EdgeS005G009082F02AtanDown ^ 2) 1 5 = q11EdgeS005G009082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G009082F02AtanDown = N3.frac (18594792539) (274877906944) := by simp only [q11EdgeS005G009082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18594792539 : Int) * (18594792539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (345766309568450066521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F02AtanDown ^ 2) = (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) := pow_two q11EdgeS005G009082F02AtanDown
  have hBridge8 : (q11EdgeS005G009082F02AtanDown ^ 2) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F02AtanDown ^ 2)) = N3.frac (-345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F02AtanH1 = N3.frac (37541400923346263995963052742833831814590455741628297649111083079943278810611316674046708244187) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5ad4a7a0e657846c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F02AtanH2 = N3.frac (297958234981374370347290166294238391915249346560681546905922566978377133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7e4fe6440c18bd4f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-345766309568450066521 : Int) * (297958234981374370347290166294238391915249346560681546905922566978377133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-103023919315038878277823578971476601640680173318204262644792424125687609015145656222475264293 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F02AtanDown ^ 2)) * q11EdgeS005G009082F02AtanH2) = N3.frac (-103023919315038878277823578971476601640680173318204262644792424125687609015145656222475264293) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-103023919315038878277823578971476601640680173318204262644792424125687609015145656222475264293 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37541400923346263995963052742833831814590455741628297649111083079943278810611316674046708244187 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082F02AtanDown ^ 2)) * q11EdgeS005G009082F02AtanH2)) = N3.frac (37541400923346263995963052742833831814590455741628297649111083079943278810611316674046708244187) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37541400923346263995963052742833831814590455741628297649111083079943278810611316674046708244187 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37541400923346263995963052742833831814590455741628297649111083079943278810611316674046708244187 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082F02AtanDown ^ 2)) * q11EdgeS005G009082F02AtanH2)) = q11EdgeS005G009082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F02AtanDown ^ 2) 1 4 q11EdgeS005G009082F02AtanH2 q11EdgeS005G009082F02AtanH1 q11EdgeS005G009082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_234a3943a2122df0 : q11EdgeS005G009082F02AtanH0 = N3.frac (8520016415253384362926188171449667359828601198330709349194765461841926598602849573633587896696284885990733194889256413) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G009082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F02AtanH0_exact : hsum (-q11EdgeS005G009082F02AtanDown ^ 2) 0 6 = q11EdgeS005G009082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G009082F02AtanDown = N3.frac (18594792539) (274877906944) := by simp only [q11EdgeS005G009082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18594792539 : Int) * (18594792539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (345766309568450066521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F02AtanDown ^ 2) = (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) := pow_two q11EdgeS005G009082F02AtanDown
  have hBridge8 : (q11EdgeS005G009082F02AtanDown ^ 2) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F02AtanDown ^ 2)) = N3.frac (-345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F02AtanH0 = N3.frac (8520016415253384362926188171449667359828601198330709349194765461841926598602849573633587896696284885990733194889256413) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_234a3943a2122df0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F02AtanH1 = N3.frac (37541400923346263995963052742833831814590455741628297649111083079943278810611316674046708244187) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5ad4a7a0e657846c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-345766309568450066521 : Int) * (37541400923346263995963052742833831814590455741628297649111083079943278810611316674046708244187 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-12980551653295041482991450237684004833979837429463944832786828515037522537015099400814139127229657471452179261563427 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F02AtanDown ^ 2)) * q11EdgeS005G009082F02AtanH1) = N3.frac (-12980551653295041482991450237684004833979837429463944832786828515037522537015099400814139127229657471452179261563427) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-12980551653295041482991450237684004833979837429463944832786828515037522537015099400814139127229657471452179261563427 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8520016415253384362926188171449667359828601198330709349194765461841926598602849573633587896696284885990733194889256413 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082F02AtanDown ^ 2)) * q11EdgeS005G009082F02AtanH1)) = N3.frac (8520016415253384362926188171449667359828601198330709349194765461841926598602849573633587896696284885990733194889256413) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8520016415253384362926188171449667359828601198330709349194765461841926598602849573633587896696284885990733194889256413 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8520016415253384362926188171449667359828601198330709349194765461841926598602849573633587896696284885990733194889256413 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082F02AtanDown ^ 2)) * q11EdgeS005G009082F02AtanH1)) = q11EdgeS005G009082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F02AtanDown ^ 2) 0 5 q11EdgeS005G009082F02AtanH1 q11EdgeS005G009082F02AtanH0 q11EdgeS005G009082F02AtanH1_exact hBridge33
theorem q11EdgeS005G009082F02AtanP0_exact : (q11EdgeS005G009082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G009082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G009082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a0b28f17dbb15a13 : q11EdgeS005G009082F02AtanP1 = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G009082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F02AtanP1_exact : (q11EdgeS005G009082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G009082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G009082F02AtanP1 = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a0b28f17dbb15a13
  have hBridge2 : q11EdgeS005G009082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F02AtanDown = N3.frac (18594792539) (274877906944) := by simp only [q11EdgeS005G009082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18594792539 : Int) * (18594792539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (345766309568450066521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F02AtanDown ^ 2) = (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) := pow_two q11EdgeS005G009082F02AtanDown
  have hBridge10 : (q11EdgeS005G009082F02AtanDown ^ 2) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (345766309568450066521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (345766309568450066521 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F02AtanP0 * (q11EdgeS005G009082F02AtanDown ^ 2)) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (345766309568450066521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (345766309568450066521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F02AtanP0 * (q11EdgeS005G009082F02AtanDown ^ 2)) = q11EdgeS005G009082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F02AtanDown ^ 2) 0 q11EdgeS005G009082F02AtanP0 q11EdgeS005G009082F02AtanP1 q11EdgeS005G009082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a94c1f449d2c7bbb : q11EdgeS005G009082F02AtanP2 = N3.frac (119554340832585244026676760105729325043441) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G009082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F02AtanP2_exact : (q11EdgeS005G009082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G009082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G009082F02AtanP2 = N3.frac (119554340832585244026676760105729325043441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a94c1f449d2c7bbb
  have hBridge2 : q11EdgeS005G009082F02AtanP1 = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a0b28f17dbb15a13
  have hBridge3 : q11EdgeS005G009082F02AtanDown = N3.frac (18594792539) (274877906944) := by simp only [q11EdgeS005G009082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18594792539 : Int) * (18594792539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (345766309568450066521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F02AtanDown ^ 2) = (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) := pow_two q11EdgeS005G009082F02AtanDown
  have hBridge10 : (q11EdgeS005G009082F02AtanDown ^ 2) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (345766309568450066521 : Int) * (345766309568450066521 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (119554340832585244026676760105729325043441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F02AtanP1 * (q11EdgeS005G009082F02AtanDown ^ 2)) = N3.frac (119554340832585244026676760105729325043441) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119554340832585244026676760105729325043441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (119554340832585244026676760105729325043441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F02AtanP1 * (q11EdgeS005G009082F02AtanDown ^ 2)) = q11EdgeS005G009082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F02AtanDown ^ 2) 1 q11EdgeS005G009082F02AtanP1 q11EdgeS005G009082F02AtanP2 q11EdgeS005G009082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0662a594b00977d5 : q11EdgeS005G009082F02AtanP3 = N3.frac (41337863222571659754125709369203900653998453043433467664738761) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G009082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F02AtanP3_exact : (q11EdgeS005G009082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G009082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G009082F02AtanP3 = N3.frac (41337863222571659754125709369203900653998453043433467664738761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0662a594b00977d5
  have hBridge2 : q11EdgeS005G009082F02AtanP2 = N3.frac (119554340832585244026676760105729325043441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a94c1f449d2c7bbb
  have hBridge3 : q11EdgeS005G009082F02AtanDown = N3.frac (18594792539) (274877906944) := by simp only [q11EdgeS005G009082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18594792539 : Int) * (18594792539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (345766309568450066521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F02AtanDown ^ 2) = (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) := pow_two q11EdgeS005G009082F02AtanDown
  have hBridge10 : (q11EdgeS005G009082F02AtanDown ^ 2) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119554340832585244026676760105729325043441 : Int) * (345766309568450066521 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (41337863222571659754125709369203900653998453043433467664738761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F02AtanP2 * (q11EdgeS005G009082F02AtanDown ^ 2)) = N3.frac (41337863222571659754125709369203900653998453043433467664738761) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41337863222571659754125709369203900653998453043433467664738761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (41337863222571659754125709369203900653998453043433467664738761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F02AtanP2 * (q11EdgeS005G009082F02AtanDown ^ 2)) = q11EdgeS005G009082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F02AtanDown ^ 2) 2 q11EdgeS005G009082F02AtanP2 q11EdgeS005G009082F02AtanP3 q11EdgeS005G009082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a7c4de37df679f76 : q11EdgeS005G009082F02AtanP4 = N3.frac (14293240411913959379894753466518488992656001476115902838678420436461600216537120481) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G009082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F02AtanP4_exact : (q11EdgeS005G009082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G009082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G009082F02AtanP4 = N3.frac (14293240411913959379894753466518488992656001476115902838678420436461600216537120481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a7c4de37df679f76
  have hBridge2 : q11EdgeS005G009082F02AtanP3 = N3.frac (41337863222571659754125709369203900653998453043433467664738761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0662a594b00977d5
  have hBridge3 : q11EdgeS005G009082F02AtanDown = N3.frac (18594792539) (274877906944) := by simp only [q11EdgeS005G009082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18594792539 : Int) * (18594792539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (345766309568450066521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F02AtanDown ^ 2) = (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) := pow_two q11EdgeS005G009082F02AtanDown
  have hBridge10 : (q11EdgeS005G009082F02AtanDown ^ 2) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41337863222571659754125709369203900653998453043433467664738761 : Int) * (345766309568450066521 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (14293240411913959379894753466518488992656001476115902838678420436461600216537120481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F02AtanP3 * (q11EdgeS005G009082F02AtanDown ^ 2)) = N3.frac (14293240411913959379894753466518488992656001476115902838678420436461600216537120481) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14293240411913959379894753466518488992656001476115902838678420436461600216537120481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (14293240411913959379894753466518488992656001476115902838678420436461600216537120481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F02AtanP3 * (q11EdgeS005G009082F02AtanDown ^ 2)) = q11EdgeS005G009082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F02AtanDown ^ 2) 3 q11EdgeS005G009082F02AtanP3 q11EdgeS005G009082F02AtanP4 q11EdgeS005G009082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_183f228aadcb8408 : q11EdgeS005G009082F02AtanP5 = N3.frac (4942120989002122823315273365012717537269124151246857700300419033618217355939443407156308770690241516601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G009082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F02AtanP5_exact : (q11EdgeS005G009082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G009082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G009082F02AtanP5 = N3.frac (4942120989002122823315273365012717537269124151246857700300419033618217355939443407156308770690241516601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_183f228aadcb8408
  have hBridge2 : q11EdgeS005G009082F02AtanP4 = N3.frac (14293240411913959379894753466518488992656001476115902838678420436461600216537120481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a7c4de37df679f76
  have hBridge3 : q11EdgeS005G009082F02AtanDown = N3.frac (18594792539) (274877906944) := by simp only [q11EdgeS005G009082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18594792539 : Int) * (18594792539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (345766309568450066521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F02AtanDown ^ 2) = (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) := pow_two q11EdgeS005G009082F02AtanDown
  have hBridge10 : (q11EdgeS005G009082F02AtanDown ^ 2) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14293240411913959379894753466518488992656001476115902838678420436461600216537120481 : Int) * (345766309568450066521 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (4942120989002122823315273365012717537269124151246857700300419033618217355939443407156308770690241516601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F02AtanP4 * (q11EdgeS005G009082F02AtanDown ^ 2)) = N3.frac (4942120989002122823315273365012717537269124151246857700300419033618217355939443407156308770690241516601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4942120989002122823315273365012717537269124151246857700300419033618217355939443407156308770690241516601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (4942120989002122823315273365012717537269124151246857700300419033618217355939443407156308770690241516601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F02AtanP4 * (q11EdgeS005G009082F02AtanDown ^ 2)) = q11EdgeS005G009082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F02AtanDown ^ 2) 4 q11EdgeS005G009082F02AtanP4 q11EdgeS005G009082F02AtanP5 q11EdgeS005G009082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1d92528cafd58628 : q11EdgeS005G009082F02AtanP6 = N3.frac (1708818935808042606735468243070236555017893795511000655336788005235512211667370765708034408951610799657373520906394375815121) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G009082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F02AtanP6_exact : (q11EdgeS005G009082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G009082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G009082F02AtanP6 = N3.frac (1708818935808042606735468243070236555017893795511000655336788005235512211667370765708034408951610799657373520906394375815121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1d92528cafd58628
  have hBridge2 : q11EdgeS005G009082F02AtanP5 = N3.frac (4942120989002122823315273365012717537269124151246857700300419033618217355939443407156308770690241516601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_183f228aadcb8408
  have hBridge3 : q11EdgeS005G009082F02AtanDown = N3.frac (18594792539) (274877906944) := by simp only [q11EdgeS005G009082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18594792539 : Int) * (18594792539 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (345766309568450066521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F02AtanDown ^ 2) = (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanDown) := pow_two q11EdgeS005G009082F02AtanDown
  have hBridge10 : (q11EdgeS005G009082F02AtanDown ^ 2) = N3.frac (345766309568450066521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4942120989002122823315273365012717537269124151246857700300419033618217355939443407156308770690241516601 : Int) * (345766309568450066521 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1708818935808042606735468243070236555017893795511000655336788005235512211667370765708034408951610799657373520906394375815121 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F02AtanP5 * (q11EdgeS005G009082F02AtanDown ^ 2)) = N3.frac (1708818935808042606735468243070236555017893795511000655336788005235512211667370765708034408951610799657373520906394375815121) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1708818935808042606735468243070236555017893795511000655336788005235512211667370765708034408951610799657373520906394375815121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1708818935808042606735468243070236555017893795511000655336788005235512211667370765708034408951610799657373520906394375815121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F02AtanP5 * (q11EdgeS005G009082F02AtanDown ^ 2)) = q11EdgeS005G009082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F02AtanDown ^ 2) 5 q11EdgeS005G009082F02AtanP5 q11EdgeS005G009082F02AtanP6 q11EdgeS005G009082F02AtanP5_exact hBridge19
def q11EdgeS005G009082F02AtanSeries : QI := ⟨((155616194823519584468879668199554146777530478847083526672954253485833852727270771979928816827530892955085326457145531161221789985875271672680007766949341 : Rat) / (45045 * 2 ^ 494)), ((155616194825615193492052821984783438834071157452221855526588811593520635677354447978353370128525123677280711070832397059727679627548111519141026669216291 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G009082F02AtanShifted : QI := ⟨((68666802246615667876281667142939845411159773097223953532021248005976497803633086841293640073671989865714390718063185795252619823090184752324299850338668715491939652941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((68666802246815520726984044703853464978148854734064135261599935257812520263631672100091869924473409923830615748922894764580576735667506336803401735280877862498472749747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G009082F02AtanPositive : QI := ⟨((276464549976051743573197949553498268124194120613155668040208039418567296777895087354644332251440152723969186464952355670447338734034560075870545062248207775778535183693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((276464549976251596424998914328857074176047140118871108959180832946468503812037818904429475148922325456759780155284681794782283178739723545727189557069116460375863913139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G009082F02AtanValue : QI := ⟨((345871478579 : Rat) / 274877906944), ((691742957159 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6afe6566d53ffa56 : q11EdgeS005G009082F02AtanSeries.lo = N3.frac (155616194823519584468879668199554146777530478847083526672954253485833852727270771979928816827530892955085326457145531161221789985875271672680007766949341) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d3d3cfcc1657e0ae : q11EdgeS005G009082F02AtanSeries.hi = N3.frac (155616194825615193492052821984783438834071157452221855526588811593520635677354447978353370128525123677280711070832397059727679627548111519141026669216291) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F02AtanSeries_exact : atser q11EdgeS005G009082F02AtanRatio = q11EdgeS005G009082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G009082F02AtanRatio q11EdgeS005G009082F02AtanDown q11EdgeS005G009082F02AtanUp q11EdgeS005G009082F02AtanH0 q11EdgeS005G009082F02AtanP6 q11EdgeS005G009082F02AtanSeries
    q11EdgeS005G009082F02AtanDown_exact q11EdgeS005G009082F02AtanUp_exact q11EdgeS005G009082F02AtanH0_exact q11EdgeS005G009082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F02AtanDown = N3.frac (18594792539) (274877906944) := by simp only [q11EdgeS005G009082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082F02AtanUp = N3.frac (74379170157) (1099511627776) := by simp only [q11EdgeS005G009082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082F02AtanH0 = N3.frac (8520016415253384362926188171449667359828601198330709349194765461841926598602849573633587896696284885990733194889256413) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_234a3943a2122df0
  have hBridge7 : q11EdgeS005G009082F02AtanP6 = N3.frac (1708818935808042606735468243070236555017893795511000655336788005235512211667370765708034408951610799657373520906394375815121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1d92528cafd58628
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (18594792539 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G009082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (18594792539 : Int) * (8520016415253384362926188171449667359828601198330709349194765461841926598602849573633587896696284885990733194889256413 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (158427937670511157346239152018182327436572701881526333460984370467713145913085915075941171341288780947038951235466378079710302607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanH0) = N3.frac (158427937670511157346239152018182327436572701881526333460984370467713145913085915075941171341288780947038951235466378079710302607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18594792539 : Int) * (1708818935808042606735468243070236555017893795511000655336788005235512211667370765708034408951610799657373520906394375815121 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (31775133598065310599918796032913873146211794560262346678280616131977995411355814663934475279928687309500752902886382656798574014182219 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanP6) = N3.frac (31775133598065310599918796032913873146211794560262346678280616131977995411355814663934475279928687309500752902886382656798574014182219) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (31775133598065310599918796032913873146211794560262346678280616131977995411355814663934475279928687309500752902886382656798574014182219 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (31775133598065310599918796032913873146211794560262346678280616131977995411355814663934475279928687309500752902886382656798574014182219 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanP6) / (13 : Rat)) = N3.frac (31775133598065310599918796032913873146211794560262346678280616131977995411355814663934475279928687309500752902886382656798574014182219) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((158427937670511157346239152018182327436572701881526333460984370467713145913085915075941171341288780947038951235466378079710302607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (31775133598065310599918796032913873146211794560262346678280616131977995411355814663934475279928687309500752902886382656798574014182219 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (155616194823519584468879668199554146777530478847083526672954253485833852727270771979928816827530892955085326457145531161221789985875271672680007766949341 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanH0) - ((q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanP6) / (13 : Rat))) = N3.frac (155616194823519584468879668199554146777530478847083526672954253485833852727270771979928816827530892955085326457145531161221789985875271672680007766949341) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((158427937670511157346239152018182327436572701881526333460984370467713145913085915075941171341288780947038951235466378079710302607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (31775133598065310599918796032913873146211794560262346678280616131977995411355814663934475279928687309500752902886382656798574014182219 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (155616194823519804670555502792156604214786986940224429920690556103896333211940566587437017523326514020999016362948586001439406988507083286797926049727011 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanH0) + ((q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanP6) / (13 : Rat))) = N3.frac (155616194823519804670555502792156604214786986940224429920690556103896333211940566587437017523326514020999016362948586001439406988507083286797926049727011) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((74379170157 : Int) * 274877906944 - (18594792539 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G009082F02AtanUp - q11EdgeS005G009082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((155616194823519804670555502792156604214786986940224429920690556103896333211940566587437017523326514020999016362948586001439406988507083286797926049727011 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (155616194825615193492052821984783438834071157452221855526588811593520635677354447978353370128525123677280711070832397059727679627548111519141026669216291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanH0) + ((q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G009082F02AtanUp - q11EdgeS005G009082F02AtanDown)) = N3.frac (155616194825615193492052821984783438834071157452221855526588811593520635677354447978353370128525123677280711070832397059727679627548111519141026669216291) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G009082F02AtanSeries.lo = N3.frac (155616194823519584468879668199554146777530478847083526672954253485833852727270771979928816827530892955085326457145531161221789985875271672680007766949341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6afe6566d53ffa56
  have hBridge52 : q11EdgeS005G009082F02AtanSeries.hi = N3.frac (155616194825615193492052821984783438834071157452221855526588811593520635677354447978353370128525123677280711070832397059727679627548111519141026669216291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d3d3cfcc1657e0ae
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (155616194823519584468879668199554146777530478847083526672954253485833852727270771979928816827530892955085326457145531161221789985875271672680007766949341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (155616194823519584468879668199554146777530478847083526672954253485833852727270771979928816827530892955085326457145531161221789985875271672680007766949341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanH0) - ((q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanP6) / (13 : Rat))) = q11EdgeS005G009082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (155616194825615193492052821984783438834071157452221855526588811593520635677354447978353370128525123677280711070832397059727679627548111519141026669216291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (155616194825615193492052821984783438834071157452221855526588811593520635677354447978353370128525123677280711070832397059727679627548111519141026669216291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanH0) + ((q11EdgeS005G009082F02AtanDown * q11EdgeS005G009082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G009082F02AtanUp - q11EdgeS005G009082F02AtanDown)) = q11EdgeS005G009082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_db6449a9ff17e8a9 : q11EdgeS005G009082F02AtanShifted.lo = N3.frac (68666802246615667876281667142939845411159773097223953532021248005976497803633086841293640073671989865714390718063185795252619823090184752324299850338668715491939652941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d90c5a25ba3c8eb1 : q11EdgeS005G009082F02AtanShifted.hi = N3.frac (68666802246815520726984044703853464978148854734064135261599935257812520263631672100091869924473409923830615748922894764580576735667506336803401735280877862498472749747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F02AtanShifted_exact : atanS q11EdgeS005G009082F02AtanReduced = q11EdgeS005G009082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G009082F02AtanReduced q11EdgeS005G009082F02AtanRatio q11EdgeS005G009082F02AtanIndex q11EdgeS005G009082F02AtanSeries q11EdgeS005G009082F02AtanShifted
    q11EdgeS005G009082F02AtanIndex_exact q11EdgeS005G009082F02AtanRatio_exact q11EdgeS005G009082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082F02AtanSeries.lo = N3.frac (155616194823519584468879668199554146777530478847083526672954253485833852727270771979928816827530892955085326457145531161221789985875271672680007766949341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6afe6566d53ffa56
  have hBridge9 : q11EdgeS005G009082F02AtanSeries.hi = N3.frac (155616194825615193492052821984783438834071157452221855526588811593520635677354447978353370128525123677280711070832397059727679627548111519141026669216291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d3d3cfcc1657e0ae
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (155616194823519584468879668199554146777530478847083526672954253485833852727270771979928816827530892955085326457145531161221789985875271672680007766949341 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (68666802246615667876281667142939845411159773097223953532021248005976497803633086841293640073671989865714390718063185795252619823090184752324299850338668715491939652941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G009082F02AtanSeries.lo) = N3.frac (68666802246615667876281667142939845411159773097223953532021248005976497803633086841293640073671989865714390718063185795252619823090184752324299850338668715491939652941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (155616194825615193492052821984783438834071157452221855526588811593520635677354447978353370128525123677280711070832397059727679627548111519141026669216291 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (68666802246815520726984044703853464978148854734064135261599935257812520263631672100091869924473409923830615748922894764580576735667506336803401735280877862498472749747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G009082F02AtanSeries.hi) = N3.frac (68666802246815520726984044703853464978148854734064135261599935257812520263631672100091869924473409923830615748922894764580576735667506336803401735280877862498472749747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G009082F02AtanShifted.lo = N3.frac (68666802246615667876281667142939845411159773097223953532021248005976497803633086841293640073671989865714390718063185795252619823090184752324299850338668715491939652941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_db6449a9ff17e8a9
  have hBridge21 : q11EdgeS005G009082F02AtanShifted.hi = N3.frac (68666802246815520726984044703853464978148854734064135261599935257812520263631672100091869924473409923830615748922894764580576735667506336803401735280877862498472749747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d90c5a25ba3c8eb1
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (68666802246615667876281667142939845411159773097223953532021248005976497803633086841293640073671989865714390718063185795252619823090184752324299850338668715491939652941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (68666802246615667876281667142939845411159773097223953532021248005976497803633086841293640073671989865714390718063185795252619823090184752324299850338668715491939652941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G009082F02AtanSeries.lo) = q11EdgeS005G009082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (68666802246815520726984044703853464978148854734064135261599935257812520263631672100091869924473409923830615748922894764580576735667506336803401735280877862498472749747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (68666802246815520726984044703853464978148854734064135261599935257812520263631672100091869924473409923830615748922894764580576735667506336803401735280877862498472749747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G009082F02AtanSeries.hi) = q11EdgeS005G009082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G009082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b50250d4832097d1 : q11EdgeS005G009082F02AtanPositive.lo = N3.frac (276464549976051743573197949553498268124194120613155668040208039418567296777895087354644332251440152723969186464952355670447338734034560075870545062248207775778535183693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e795c8a283725ef : q11EdgeS005G009082F02AtanPositive.hi = N3.frac (276464549976251596424998914328857074176047140118871108959180832946468503812037818904429475148922325456759780155284681794782283178739723545727189557069116460375863913139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F02AtanPositive_exact : atanP q11EdgeS005G009082F02AtanMagnitude = q11EdgeS005G009082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G009082F02AtanMagnitude q11EdgeS005G009082F02AtanReduced q11EdgeS005G009082F02AtanShifted q11EdgeS005G009082F02AtanPositive
    q11EdgeS005G009082F02AtanReduced_exact q11EdgeS005G009082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F02AtanMagnitude = N3.frac (596045046442504627861) (192589239018750000000) := by simp only [q11EdgeS005G009082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 192589239018750000000 < (596045046442504627861 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G009082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G009082F02AtanShifted.lo = N3.frac (68666802246615667876281667142939845411159773097223953532021248005976497803633086841293640073671989865714390718063185795252619823090184752324299850338668715491939652941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_db6449a9ff17e8a9
  have hBridge24 : q11EdgeS005G009082F02AtanShifted.hi = N3.frac (68666802246815520726984044703853464978148854734064135261599935257812520263631672100091869924473409923830615748922894764580576735667506336803401735280877862498472749747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d90c5a25ba3c8eb1
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (68666802246815520726984044703853464978148854734064135261599935257812520263631672100091869924473409923830615748922894764580576735667506336803401735280877862498472749747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (276464549976051743573197949553498268124194120613155668040208039418567296777895087354644332251440152723969186464952355670447338734034560075870545062248207775778535183693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G009082F02AtanShifted.hi) = N3.frac (276464549976051743573197949553498268124194120613155668040208039418567296777895087354644332251440152723969186464952355670447338734034560075870545062248207775778535183693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (68666802246615667876281667142939845411159773097223953532021248005976497803633086841293640073671989865714390718063185795252619823090184752324299850338668715491939652941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (276464549976251596424998914328857074176047140118871108959180832946468503812037818904429475148922325456759780155284681794782283178739723545727189557069116460375863913139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G009082F02AtanShifted.lo) = N3.frac (276464549976251596424998914328857074176047140118871108959180832946468503812037818904429475148922325456759780155284681794782283178739723545727189557069116460375863913139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G009082F02AtanPositive.lo = N3.frac (276464549976051743573197949553498268124194120613155668040208039418567296777895087354644332251440152723969186464952355670447338734034560075870545062248207775778535183693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b50250d4832097d1
  have hBridge46 : q11EdgeS005G009082F02AtanPositive.hi = N3.frac (276464549976251596424998914328857074176047140118871108959180832946468503812037818904429475148922325456759780155284681794782283178739723545727189557069116460375863913139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9e795c8a283725ef
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (276464549976051743573197949553498268124194120613155668040208039418567296777895087354644332251440152723969186464952355670447338734034560075870545062248207775778535183693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (276464549976051743573197949553498268124194120613155668040208039418567296777895087354644332251440152723969186464952355670447338734034560075870545062248207775778535183693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G009082F02AtanShifted.hi) = q11EdgeS005G009082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (276464549976251596424998914328857074176047140118871108959180832946468503812037818904429475148922325456759780155284681794782283178739723545727189557069116460375863913139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (276464549976251596424998914328857074176047140118871108959180832946468503812037818904429475148922325456759780155284681794782283178739723545727189557069116460375863913139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G009082F02AtanShifted.lo) = q11EdgeS005G009082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G009082F02AtanValue_exact : atanI q11EdgeS005G009082F02AtanArgument = q11EdgeS005G009082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G009082F02AtanArgument q11EdgeS005G009082F02AtanMagnitude q11EdgeS005G009082F02AtanPositive q11EdgeS005G009082F02AtanValue
    q11EdgeS005G009082F02AtanMagnitude_exact q11EdgeS005G009082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F02AtanArgument = N3.frac (596045046442504627861) (192589239018750000000) := by simp only [q11EdgeS005G009082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 192589239018750000000 ≤ (596045046442504627861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G009082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082F02AtanPositive.lo = N3.frac (276464549976051743573197949553498268124194120613155668040208039418567296777895087354644332251440152723969186464952355670447338734034560075870545062248207775778535183693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b50250d4832097d1
  have hBridge10 : q11EdgeS005G009082F02AtanPositive.hi = N3.frac (276464549976251596424998914328857074176047140118871108959180832946468503812037818904429475148922325456759780155284681794782283178739723545727189557069116460375863913139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9e795c8a283725ef
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1383485914316 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (276464549976051743573197949553498268124194120613155668040208039418567296777895087354644332251440152723969186464952355670447338734034560075870545062248207775778535183693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14677058347588644011517542352345402836506291947176325732583802561446816072419063207737429723631970806280599213095533289289557490823523874875602836917645503177601056768 rfl
  have hInt13 : (276464549976051743573197949553498268124194120613155668040208039418567296777895087354644332251440152723969186464952355670447338734034560075870545062248207775778535183693 : Int) * 1099511627776 < ((1383485914316 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 205040384541448652961270031422706435042314963265860589096245455635935793263731471727136302170891460195116907212472843786218964484916383643283523691082354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS005G009082F02AtanPositive.lo) = N3.frac (1383485914316) 1099511627776 := root129_rdn_cert (1383485914316 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1383485914318 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (276464549976251596424998914328857074176047140118871108959180832946468503812037818904429475148922325456759780155284681794782283178739723545727189557069116460375863913139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14700149857905820360728985106086902787548417011472944624368363389520181759522178544252531200896499203613864147531288050083746649335114226602985709981535917718963748863 rfl
  have hInt17 : (276464549976251596424998914328857074176047140118871108959180832946468503812037818904429475148922325456759780155284681794782283178739723545727189557069116460375863913139 : Int) * 1099511627776 ≤ (1383485914318 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 205017293031131476612058588668964935091272838201563970204460894807862427576628356390621200693626931797783642278037089025424775326404793291556140818018464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS005G009082F02AtanPositive.hi) = N3.frac (1383485914318) 1099511627776 := root129_rup_cert (1383485914318 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G009082F02AtanValue.lo = N3.frac (345871478579) (274877906944) := by simp only [q11EdgeS005G009082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G009082F02AtanValue.hi = N3.frac (691742957159) (549755813888) := by simp only [q11EdgeS005G009082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1383485914316 : Int) * 274877906944 = (345871478579 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G009082F02AtanPositive.lo) = q11EdgeS005G009082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1383485914318 : Int) * 549755813888 = (691742957159 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G009082F02AtanPositive.hi) = q11EdgeS005G009082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G009082F02 : EV := ⟨⟨((1396269213779 : Rat) / 549755813888), ((2792538427567 : Rat) / 1099511627776)⟩, ⟨((1442668900085 : Rat) / 1099511627776), ((2885337800173 : Rat) / 2199023255552)⟩, ⟨((345871478579 : Rat) / 274877906944), ((691742957159 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G009082F02AtU_exact : edge q11EdgeS005G009082F02U q11EdgeS005G009082Y = q11EdgeS005G009082F02 := by
  refine q11Edge082_exact q11EdgeS005G009082F02U q11EdgeS005G009082Y q11EdgeS005G009082F02LogArgument q11EdgeS005G009082F02AtanArgument q11EdgeS005G009082F02LogValue q11EdgeS005G009082F02AtanValue q11EdgeS005G009082F02
    q11EdgeS005G009082F02LogArgument_exact q11EdgeS005G009082F02AtanArgument_exact q11EdgeS005G009082F02LogValue_exact q11EdgeS005G009082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F02U = N3.frac (596045046442504627861) (168657192715339445000) := by simp only [q11EdgeS005G009082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 168657192715339445000 ≤ (596045046442504627861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G009082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33731438543067889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33731438543067889 ≤ (38517847803750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G009082F02LogValue.lo = N3.frac (1442668900085) (549755813888) := by simp only [q11EdgeS005G009082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G009082F02LogValue.hi = N3.frac (2885337800173) (1099511627776) := by simp only [q11EdgeS005G009082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1442668900085 : Int) * (1099511627776 : Int) = (1442668900085 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F02LogValue.lo) = N3.frac (1442668900085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2885337800173 : Int) * (2199023255552 : Int) = (2885337800173 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F02LogValue.hi) = N3.frac (2885337800173) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G009082F02AtanValue.lo = N3.frac (345871478579) (274877906944) := by simp only [q11EdgeS005G009082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G009082F02AtanValue.hi = N3.frac (691742957159) (549755813888) := by simp only [q11EdgeS005G009082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1442668900085 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (343157272309 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F02LogValue.lo) - (1 : Rat)) = N3.frac (343157272309) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (596045046442504627861 : Int) * (343157272309 : Int) * (185440544498573402576330424320000 : Int) = (204537192310501112294889885201049 : Int) * 168657192715339445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F02LogValue.lo) - (1 : Rat))) = N3.frac (204537192310501112294889885201049) (185440544498573402576330424320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (579501701558041883051032576 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38517847803750000 : Int) * (345871478579 : Int) * (579501701558041883051032576 : Int) = (832639060722743770054453125 : Int) * 33731438543067889 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G009082Y * q11EdgeS005G009082F02AtanValue.lo) = N3.frac (832639060722743770054453125) (579501701558041883051032576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (579501701558041883051032576 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((204537192310501112294889885201049 : Int) * 579501701558041883051032576 + (832639060722743770054453125 : Int) * 185440544498573402576330424320000) * (185440544498573402576330424320000 : Int) = (470981691741779118712314885201049 : Int) * 185440544498573402576330424320000 * 579501701558041883051032576 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F02AtanValue.lo)) = N3.frac (470981691741779118712314885201049) (185440544498573402576330424320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2885337800173 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (686314544621 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F02LogValue.hi) - (1 : Rat)) = N3.frac (686314544621) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (596045046442504627861 : Int) * (686314544621 : Int) * (370881088997146805152660848640000 : Int) = (409074384622790359729107284285681 : Int) * 168657192715339445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F02LogValue.hi) - (1 : Rat))) = N3.frac (409074384622790359729107284285681) (370881088997146805152660848640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1159003403116083766102065152 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (38517847803750000 : Int) * (691742957159 : Int) * (1159003403116083766102065152 : Int) = (1665278121447894905596640625 : Int) * 33731438543067889 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G009082Y * q11EdgeS005G009082F02AtanValue.hi) = N3.frac (1665278121447894905596640625) (1159003403116083766102065152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1159003403116083766102065152 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((409074384622790359729107284285681 : Int) * 1159003403116083766102065152 + (1665278121447894905596640625 : Int) * 370881088997146805152660848640000) * (370881088997146805152660848640000 : Int) = (941963383486116729520032284285681 : Int) * 370881088997146805152660848640000 * 1159003403116083766102065152 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F02AtanValue.hi)) = N3.frac (941963383486116729520032284285681) (370881088997146805152660848640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (185440544498573402576330424320000 : Nat) := by decide +kernel
  have hInt79 : (2792538427558 : Int) * 185440544498573402576330424320000 ≤ (470981691741779118712314885201049 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (470981691741779118712314885201049 : Int) * 1099511627776 < ((2792538427558 : Int)+1) * 185440544498573402576330424320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F02AtanValue.lo))) = N3.frac (2792538427558) 1099511627776 := root129_rdn_cert (2792538427558 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (370881088997146805152660848640000 : Nat) := by decide +kernel
  have hInt83 : ((2792538427567 : Int)-1) * 370881088997146805152660848640000 < (941963383486116729520032284285681 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (941963383486116729520032284285681 : Int) * 1099511627776 ≤ (2792538427567 : Int) * 370881088997146805152660848640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F02AtanValue.hi))) = N3.frac (2792538427567) 1099511627776 := root129_rup_cert (2792538427567 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G009082F02.g.lo = N3.frac (1396269213779) (549755813888) := by simp only [q11EdgeS005G009082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2792538427558 : Int) * 549755813888 = (1396269213779 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F02AtanValue.lo))) = q11EdgeS005G009082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G009082F02.g.hi = N3.frac (2792538427567) (1099511627776) := by simp only [q11EdgeS005G009082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2792538427567 : Int) * 1099511627776 = (2792538427567 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F02AtanValue.hi))) = q11EdgeS005G009082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G009082F02.l.lo = N3.frac (1442668900085) (1099511627776) := by simp only [q11EdgeS005G009082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1442668900085 : Int) * 1099511627776 = (1442668900085 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F02LogValue.lo) = q11EdgeS005G009082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G009082F02.l.hi = N3.frac (2885337800173) (2199023255552) := by simp only [q11EdgeS005G009082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2885337800173 : Int) * 2199023255552 = (2885337800173 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F02LogValue.hi) = q11EdgeS005G009082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G009082F02.a.lo = N3.frac (345871478579) (274877906944) := by simp only [q11EdgeS005G009082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (345871478579 : Int) * 274877906944 = (345871478579 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G009082F02AtanValue.lo = q11EdgeS005G009082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G009082F02.a.hi = N3.frac (691742957159) (549755813888) := by simp only [q11EdgeS005G009082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (691742957159 : Int) * 549755813888 = (691742957159 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G009082F02AtanValue.hi = q11EdgeS005G009082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G009082F02_exact : edge (q11EdgeS005G009082X + frequencyEdge 2) q11EdgeS005G009082Y = q11EdgeS005G009082F02 := by
  rw [q11EdgeS005G009082F02U_exact]
  exact q11EdgeS005G009082F02AtU_exact

end Li2Lean.P0.Q11Data
end
