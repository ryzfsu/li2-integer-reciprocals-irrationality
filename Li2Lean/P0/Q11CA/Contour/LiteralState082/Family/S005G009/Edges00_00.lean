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

def q11EdgeS005G009082P00U : Rat := ((132237766475321154111 : Rat) / 168657192715339445000)
def q11EdgeS005G009082P00LogArgument : Rat := ((54577441868202788793142474097413012200321 : Rat) / 28445248654619148752787401572908025000000)
def q11EdgeS005G009082P00AtanArgument : Rat := ((44079255491773718037 : Rat) / 64196413006250000000)
theorem q11EdgeS005G009082P00U_exact : q11EdgeS005G009082X - pinnedEdge 0 = q11EdgeS005G009082P00U := by
  have hBridge1 : q11EdgeS005G009082X = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((174402064654156015361 : Int) * 32 - (8 : Int) * 168657192715339445000) * (168657192715339445000 : Int) = (132237766475321154111 : Int) * 168657192715339445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082X - pinnedEdge 0) = N3.frac (132237766475321154111) (168657192715339445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G009082P00U = N3.frac (132237766475321154111) (168657192715339445000) := by simp only [q11EdgeS005G009082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (132237766475321154111 : Int) * 168657192715339445000 = (132237766475321154111 : Int) * 168657192715339445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G009082X - pinnedEdge 0) = q11EdgeS005G009082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G009082P00LogArgument_exact : q11EdgeS005G009082P00U ^ 2 + q11EdgeS005G009082Y ^ 2 = q11EdgeS005G009082P00LogArgument := by
  have hBridge1 : q11EdgeS005G009082P00U = N3.frac (132237766475321154111) (168657192715339445000) := by simp only [q11EdgeS005G009082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132237766475321154111 : Int) * (132237766475321154111 : Int) * (28445248654619148752787401572908025000000 : Int) = (17486826882381571330290911597413012200321 : Int) * 168657192715339445000 * 168657192715339445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P00U * q11EdgeS005G009082P00U) = N3.frac (17486826882381571330290911597413012200321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P00U ^ 2) = (q11EdgeS005G009082P00U * q11EdgeS005G009082P00U) := pow_two q11EdgeS005G009082P00U
  have hBridge8 : (q11EdgeS005G009082P00U ^ 2) = N3.frac (17486826882381571330290911597413012200321) (28445248654619148752787401572908025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((17486826882381571330290911597413012200321 : Int) * 1137809946184765950111496062916321 + (1483624599432848698514062500000000 : Int) * 28445248654619148752787401572908025000000) * (28445248654619148752787401572908025000000 : Int) = (54577441868202788793142474097413012200321 : Int) * 28445248654619148752787401572908025000000 * 1137809946184765950111496062916321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G009082P00U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = N3.frac (54577441868202788793142474097413012200321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082P00LogArgument = N3.frac (54577441868202788793142474097413012200321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54577441868202788793142474097413012200321 : Int) * 28445248654619148752787401572908025000000 = (54577441868202788793142474097413012200321 : Int) * 28445248654619148752787401572908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G009082P00U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = q11EdgeS005G009082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G009082P00AtanArgument_exact : q11EdgeS005G009082P00U / q11EdgeS005G009082Y = q11EdgeS005G009082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G009082P00U = N3.frac (132237766475321154111) (168657192715339445000) := by simp only [q11EdgeS005G009082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (38517847803750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (132237766475321154111 : Int) * 33731438543067889 * (64196413006250000000 : Int) = (44079255491773718037 : Int) * 168657192715339445000 * (38517847803750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P00U / q11EdgeS005G009082Y) = N3.frac (44079255491773718037) (64196413006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G009082P00AtanArgument = N3.frac (44079255491773718037) (64196413006250000000) := by simp only [q11EdgeS005G009082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (44079255491773718037 : Int) * 64196413006250000000 = (44079255491773718037 : Int) * 64196413006250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082P00U / q11EdgeS005G009082Y) = q11EdgeS005G009082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G009082P00LogK : Int := 1
def q11EdgeS005G009082P00LogDown : Rat := ((1054807653063 : Rat) / 1099511627776)
def q11EdgeS005G009082P00LogUp : Rat := ((131850956633 : Rat) / 137438953472)
def q11EdgeS005G009082P00LogY : Rat := ((-44703974713 : Rat) / 2154319280839)
theorem q11EdgeS005G009082P00LogK_exact : logRed q11EdgeS005G009082P00LogArgument = q11EdgeS005G009082P00LogK := by
  have hBridge1 : q11EdgeS005G009082P00LogArgument = N3.frac (54577441868202788793142474097413012200321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28445248654619148752787401572908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (2872764305950915018291983768390909694081 : Int) * 54577441868202788793142474097413012200321 + (-5511926747865625907121976930988282033072 : Int) * 28445248654619148752787401572908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G009082P00LogArgument.num = (54577441868202788793142474097413012200321 : Int) ∧ q11EdgeS005G009082P00LogArgument.den = (28445248654619148752787401572908025000000 : Nat) := N3.canonical hInt2 (2872764305950915018291983768390909694081) (-5511926747865625907121976930988282033072) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 54577441868202788793142474097413012200321 := by decide +kernel
  have hInt6 : (54577441868202788793142474097413012200321 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 54577441868202788793142474097413012200321 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28445248654619148752787401572908025000000 := by decide +kernel
  have hInt9 : (28445248654619148752787401572908025000000 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 28445248654619148752787401572908025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (56890497309238297505574803145816050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (54577441868202788793142474097413012200321 : Int) * 1 * (56890497309238297505574803145816050000000 : Int) = (54577441868202788793142474097413012200321 : Int) * 28445248654619148752787401572908025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P00LogArgument / pow2z (1 : Int)) = N3.frac (54577441868202788793142474097413012200321) (56890497309238297505574803145816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (56890497309238297505574803145816050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (54577441868202788793142474097413012200321 : Int) * 3 ≤ (4 : Int) * 56890497309238297505574803145816050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G009082P00LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (56890497309238297505574803145816050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 56890497309238297505574803145816050000000 ≤ (54577441868202788793142474097413012200321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G009082P00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G009082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G009082P00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54577441868202788793142474097413012200321 : Int) - (Nat.log2 28445248654619148752787401572908025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G009082P00LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G009082P00LogDown_exact : rdn (q11EdgeS005G009082P00LogArgument / pow2z q11EdgeS005G009082P00LogK) = q11EdgeS005G009082P00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G009082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G009082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P00LogArgument = N3.frac (54577441868202788793142474097413012200321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56890497309238297505574803145816050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (54577441868202788793142474097413012200321 : Int) * 1 * (56890497309238297505574803145816050000000 : Int) = (54577441868202788793142474097413012200321 : Int) * 28445248654619148752787401572908025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P00LogArgument / pow2z q11EdgeS005G009082P00LogK) = N3.frac (54577441868202788793142474097413012200321) (56890497309238297505574803145816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56890497309238297505574803145816050000000 : Nat) := by decide +kernel
  have hInt17 : (1054807653063 : Int) * 56890497309238297505574803145816050000000 ≤ (54577441868202788793142474097413012200321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (54577441868202788793142474097413012200321 : Int) * 1099511627776 < ((1054807653063 : Int)+1) * 56890497309238297505574803145816050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G009082P00LogArgument / pow2z q11EdgeS005G009082P00LogK)) = N3.frac (1054807653063) 1099511627776 := root129_rdn_cert (1054807653063 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082P00LogDown = N3.frac (1054807653063) (1099511627776) := by simp only [q11EdgeS005G009082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1054807653063 : Int) * 1099511627776 = (1054807653063 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G009082P00LogArgument / pow2z q11EdgeS005G009082P00LogK)) = q11EdgeS005G009082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082P00LogUp_exact : rup (q11EdgeS005G009082P00LogArgument / pow2z q11EdgeS005G009082P00LogK) = q11EdgeS005G009082P00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G009082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G009082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P00LogArgument = N3.frac (54577441868202788793142474097413012200321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56890497309238297505574803145816050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (54577441868202788793142474097413012200321 : Int) * 1 * (56890497309238297505574803145816050000000 : Int) = (54577441868202788793142474097413012200321 : Int) * 28445248654619148752787401572908025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P00LogArgument / pow2z q11EdgeS005G009082P00LogK) = N3.frac (54577441868202788793142474097413012200321) (56890497309238297505574803145816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56890497309238297505574803145816050000000 : Nat) := by decide +kernel
  have hInt17 : ((1054807653064 : Int)-1) * 56890497309238297505574803145816050000000 < (54577441868202788793142474097413012200321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (54577441868202788793142474097413012200321 : Int) * 1099511627776 ≤ (1054807653064 : Int) * 56890497309238297505574803145816050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G009082P00LogArgument / pow2z q11EdgeS005G009082P00LogK)) = N3.frac (1054807653064) 1099511627776 := root129_rup_cert (1054807653064 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082P00LogUp = N3.frac (131850956633) (137438953472) := by simp only [q11EdgeS005G009082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1054807653064 : Int) * 137438953472 = (131850956633 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G009082P00LogArgument / pow2z q11EdgeS005G009082P00LogK)) = q11EdgeS005G009082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082P00LogY_exact : logCoordinate q11EdgeS005G009082P00LogDown = q11EdgeS005G009082P00LogY := by
  have hBridge1 : q11EdgeS005G009082P00LogDown = N3.frac (1054807653063) (1099511627776) := by simp only [q11EdgeS005G009082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1054807653063 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-44703974713 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082P00LogDown - (1 : Rat)) = N3.frac (-44703974713) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1054807653063 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2154319280839 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082P00LogDown + (1 : Rat)) = N3.frac (2154319280839) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-44703974713 : Int) * 1099511627776 * (2154319280839 : Int) = (-44703974713 : Int) * 1099511627776 * (2154319280839 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G009082P00LogDown - (1 : Rat)) / (q11EdgeS005G009082P00LogDown + (1 : Rat))) = N3.frac (-44703974713) (2154319280839) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G009082P00LogDown = ((q11EdgeS005G009082P00LogDown - (1 : Rat)) / (q11EdgeS005G009082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G009082P00LogDown = N3.frac (-44703974713) (2154319280839) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G009082P00LogY = N3.frac (-44703974713) (2154319280839) := by simp only [q11EdgeS005G009082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-44703974713 : Int) * 2154319280839 = (-44703974713 : Int) * 2154319280839 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G009082P00LogDown = q11EdgeS005G009082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G009082P00LogH0 : Rat := ((7462189427547747260704770017969442092097019710250952403873889680899098849595033641924614107219328602197418450144003536998767788 : Rat) / 7461118236258720782664251827841447709039553184759752909275937704223005795320160210037403444531385147047301506540869503208377465)
def q11EdgeS005G009082P00LogH1 : Rat := ((536012298895780931793043061328783597423887967355461604196288608722512175066520342181896736503886546467 : Rat) / 1607621425628227462232702146410794665958214535687389825777525809176285839856552995219054607032748270665)
def q11EdgeS005G009082P00LogH2 : Rat := ((69299044220653637340853927790345117617028069476210822981514312173661357546848 : Rat) / 346388646621269887050767876620709236924030074054089878691697727986547157699865)
def q11EdgeS005G009082P00LogH3 : Rat := ((2133147783584098164553145508369586820926197368927375 : Rat) / 14927033516143531667053567703434670994050944999589013)
def q11EdgeS005G009082P00LogH4 : Rat := ((51069993209937592568874452 : Rat) / 459468064815671949101848179)
def q11EdgeS005G009082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082P00LogP1 : Rat := ((1998445355140543432369 : Rat) / 4641091563794666152543921)
def q11EdgeS005G009082P00LogP2 : Rat := ((3993783837482812764206921848372059676952161 : Rat) / 21539730903526019721578019774076004320419834054241)
def q11EdgeS005G009082P00LogP3 : Rat := ((7981358759452902149623704209653362437906193749619113027551899409 : Rat) / 99967863382761872164723773916510602286877366249376588367012331309248818961)
def q11EdgeS005G009082P00LogP4 : Rat := ((15950309340538942197206901368382122115553786765381663552346884726640802403226282569921 : Rat) / 463960007396313841914199753653908994504535219534600238319632268160544253926855121275340434930086081)
def q11EdgeS005G009082P00LogP5 : Rat := ((31875821614654873452688289826290344210038504748433493161602696232617733001006882080889810878723975577172849 : Rat) / 2153280876265143083019986097501139309968125017246681936298971920410679883209281445898240532332290085727936942724637663263601)
def q11EdgeS005G009082P00LogP6 : Rat := ((63702087647095569158943280652617845450342101935293635258226520646403040532109375267444086958053492441909667638715595043654549281 : Rat) / 9993573709314541942879890110501754816434747865680027369029188921984359524078899830266191601204046790073824294635211416097591043382048210773353119521)
theorem q11EdgeS005G009082P00LogH6_exact : hsum (q11EdgeS005G009082P00LogY ^ 2) 6 0 = q11EdgeS005G009082P00LogH6 := by
  have hBridge1 : q11EdgeS005G009082P00LogY = N3.frac (-44703974713) (2154319280839) := by simp only [q11EdgeS005G009082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44703974713 : Int) * (-44703974713 : Int) * (4641091563794666152543921 : Int) = (1998445355140543432369 : Int) * 2154319280839 * 2154319280839 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) = N3.frac (1998445355140543432369) (4641091563794666152543921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P00LogY ^ 2) = (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) := pow_two q11EdgeS005G009082P00LogY
  have hBridge8 : (q11EdgeS005G009082P00LogY ^ 2) = N3.frac (1998445355140543432369) (4641091563794666152543921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G009082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G009082P00LogH5_exact : hsum (q11EdgeS005G009082P00LogY ^ 2) 5 1 = q11EdgeS005G009082P00LogH5 := by
  have hBridge1 : q11EdgeS005G009082P00LogY = N3.frac (-44703974713) (2154319280839) := by simp only [q11EdgeS005G009082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44703974713 : Int) * (-44703974713 : Int) * (4641091563794666152543921 : Int) = (1998445355140543432369 : Int) * 2154319280839 * 2154319280839 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) = N3.frac (1998445355140543432369) (4641091563794666152543921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P00LogY ^ 2) = (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) := pow_two q11EdgeS005G009082P00LogY
  have hBridge8 : (q11EdgeS005G009082P00LogY ^ 2) = N3.frac (1998445355140543432369) (4641091563794666152543921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1998445355140543432369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4641091563794666152543921 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P00LogY ^ 2) * q11EdgeS005G009082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082P00LogY ^ 2) * q11EdgeS005G009082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082P00LogY ^ 2) * q11EdgeS005G009082P00LogH6)) = q11EdgeS005G009082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P00LogY ^ 2) 5 0 q11EdgeS005G009082P00LogH6 q11EdgeS005G009082P00LogH5 q11EdgeS005G009082P00LogH6_exact hBridge32
theorem q11EdgeS005G009082P00LogH4_exact : hsum (q11EdgeS005G009082P00LogY ^ 2) 4 2 = q11EdgeS005G009082P00LogH4 := by
  have hBridge1 : q11EdgeS005G009082P00LogY = N3.frac (-44703974713) (2154319280839) := by simp only [q11EdgeS005G009082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44703974713 : Int) * (-44703974713 : Int) * (4641091563794666152543921 : Int) = (1998445355140543432369 : Int) * 2154319280839 * 2154319280839 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) = N3.frac (1998445355140543432369) (4641091563794666152543921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P00LogY ^ 2) = (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) := pow_two q11EdgeS005G009082P00LogY
  have hBridge8 : (q11EdgeS005G009082P00LogY ^ 2) = N3.frac (1998445355140543432369) (4641091563794666152543921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P00LogH4 = N3.frac (51069993209937592568874452) (459468064815671949101848179) := by simp only [q11EdgeS005G009082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51052007201741327677983131 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1998445355140543432369 : Int) * (1 : Int) * (51052007201741327677983131 : Int) = (1998445355140543432369 : Int) * 4641091563794666152543921 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P00LogY ^ 2) * q11EdgeS005G009082P00LogH5) = N3.frac (1998445355140543432369) (51052007201741327677983131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51052007201741327677983131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (459468064815671949101848179 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51052007201741327677983131 + (1998445355140543432369 : Int) * 9) * (459468064815671949101848179 : Int) = (51069993209937592568874452 : Int) * 9 * 51052007201741327677983131 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082P00LogY ^ 2) * q11EdgeS005G009082P00LogH5)) = N3.frac (51069993209937592568874452) (459468064815671949101848179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (459468064815671949101848179 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (459468064815671949101848179 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51069993209937592568874452 : Int) * 459468064815671949101848179 = (51069993209937592568874452 : Int) * 459468064815671949101848179 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082P00LogY ^ 2) * q11EdgeS005G009082P00LogH5)) = q11EdgeS005G009082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P00LogY ^ 2) 4 1 q11EdgeS005G009082P00LogH5 q11EdgeS005G009082P00LogH4 q11EdgeS005G009082P00LogH5_exact hBridge32
theorem q11EdgeS005G009082P00LogH3_exact : hsum (q11EdgeS005G009082P00LogY ^ 2) 3 3 = q11EdgeS005G009082P00LogH3 := by
  have hBridge1 : q11EdgeS005G009082P00LogY = N3.frac (-44703974713) (2154319280839) := by simp only [q11EdgeS005G009082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44703974713 : Int) * (-44703974713 : Int) * (4641091563794666152543921 : Int) = (1998445355140543432369 : Int) * 2154319280839 * 2154319280839 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) = N3.frac (1998445355140543432369) (4641091563794666152543921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P00LogY ^ 2) = (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) := pow_two q11EdgeS005G009082P00LogY
  have hBridge8 : (q11EdgeS005G009082P00LogY ^ 2) = N3.frac (1998445355140543432369) (4641091563794666152543921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P00LogH3 = N3.frac (2133147783584098164553145508369586820926197368927375) (14927033516143531667053567703434670994050944999589013) := by simp only [q11EdgeS005G009082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P00LogH4 = N3.frac (51069993209937592568874452) (459468064815671949101848179) := by simp only [q11EdgeS005G009082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (459468064815671949101848179 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2132433359449075952436223957633524427721563571369859 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1998445355140543432369 : Int) * (51069993209937592568874452 : Int) * (2132433359449075952436223957633524427721563571369859 : Int) = (102060590717458873845935819437484743519113936788 : Int) * 4641091563794666152543921 * 459468064815671949101848179 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P00LogY ^ 2) * q11EdgeS005G009082P00LogH4) = N3.frac (102060590717458873845935819437484743519113936788) (2132433359449075952436223957633524427721563571369859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2132433359449075952436223957633524427721563571369859 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14927033516143531667053567703434670994050944999589013 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2132433359449075952436223957633524427721563571369859 + (102060590717458873845935819437484743519113936788 : Int) * 7) * (14927033516143531667053567703434670994050944999589013 : Int) = (2133147783584098164553145508369586820926197368927375 : Int) * 7 * 2132433359449075952436223957633524427721563571369859 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082P00LogY ^ 2) * q11EdgeS005G009082P00LogH4)) = N3.frac (2133147783584098164553145508369586820926197368927375) (14927033516143531667053567703434670994050944999589013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14927033516143531667053567703434670994050944999589013 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14927033516143531667053567703434670994050944999589013 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2133147783584098164553145508369586820926197368927375 : Int) * 14927033516143531667053567703434670994050944999589013 = (2133147783584098164553145508369586820926197368927375 : Int) * 14927033516143531667053567703434670994050944999589013 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082P00LogY ^ 2) * q11EdgeS005G009082P00LogH4)) = q11EdgeS005G009082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P00LogY ^ 2) 3 2 q11EdgeS005G009082P00LogH4 q11EdgeS005G009082P00LogH3 q11EdgeS005G009082P00LogH4_exact hBridge32
theorem q11EdgeS005G009082P00LogH2_exact : hsum (q11EdgeS005G009082P00LogY ^ 2) 2 4 = q11EdgeS005G009082P00LogH2 := by
  have hBridge1 : q11EdgeS005G009082P00LogY = N3.frac (-44703974713) (2154319280839) := by simp only [q11EdgeS005G009082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44703974713 : Int) * (-44703974713 : Int) * (4641091563794666152543921 : Int) = (1998445355140543432369 : Int) * 2154319280839 * 2154319280839 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) = N3.frac (1998445355140543432369) (4641091563794666152543921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P00LogY ^ 2) = (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) := pow_two q11EdgeS005G009082P00LogY
  have hBridge8 : (q11EdgeS005G009082P00LogY ^ 2) = N3.frac (1998445355140543432369) (4641091563794666152543921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P00LogH2 = N3.frac (69299044220653637340853927790345117617028069476210822981514312173661357546848) (346388646621269887050767876620709236924030074054089878691697727986547157699865) := by simp only [q11EdgeS005G009082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P00LogH3 = N3.frac (2133147783584098164553145508369586820926197368927375) (14927033516143531667053567703434670994050944999589013) := by simp only [q11EdgeS005G009082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14927033516143531667053567703434670994050944999589013 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (69277729324253977410153575324141847384806014810817975738339545597309431539973 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1998445355140543432369 : Int) * (2133147783584098164553145508369586820926197368927375 : Int) * (69277729324253977410153575324141847384806014810817975738339545597309431539973 : Int) = (4262979279931986140070493240654046444410933078569448634953315270385201375 : Int) * 4641091563794666152543921 * 14927033516143531667053567703434670994050944999589013 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P00LogY ^ 2) * q11EdgeS005G009082P00LogH3) = N3.frac (4262979279931986140070493240654046444410933078569448634953315270385201375) (69277729324253977410153575324141847384806014810817975738339545597309431539973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (69277729324253977410153575324141847384806014810817975738339545597309431539973 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (346388646621269887050767876620709236924030074054089878691697727986547157699865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 69277729324253977410153575324141847384806014810817975738339545597309431539973 + (4262979279931986140070493240654046444410933078569448634953315270385201375 : Int) * 5) * (346388646621269887050767876620709236924030074054089878691697727986547157699865 : Int) = (69299044220653637340853927790345117617028069476210822981514312173661357546848 : Int) * 5 * 69277729324253977410153575324141847384806014810817975738339545597309431539973 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082P00LogY ^ 2) * q11EdgeS005G009082P00LogH3)) = N3.frac (69299044220653637340853927790345117617028069476210822981514312173661357546848) (346388646621269887050767876620709236924030074054089878691697727986547157699865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (346388646621269887050767876620709236924030074054089878691697727986547157699865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (346388646621269887050767876620709236924030074054089878691697727986547157699865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (69299044220653637340853927790345117617028069476210822981514312173661357546848 : Int) * 346388646621269887050767876620709236924030074054089878691697727986547157699865 = (69299044220653637340853927790345117617028069476210822981514312173661357546848 : Int) * 346388646621269887050767876620709236924030074054089878691697727986547157699865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082P00LogY ^ 2) * q11EdgeS005G009082P00LogH3)) = q11EdgeS005G009082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P00LogY ^ 2) 2 3 q11EdgeS005G009082P00LogH3 q11EdgeS005G009082P00LogH2 q11EdgeS005G009082P00LogH3_exact hBridge32
theorem q11EdgeS005G009082P00LogH1_exact : hsum (q11EdgeS005G009082P00LogY ^ 2) 1 5 = q11EdgeS005G009082P00LogH1 := by
  have hBridge1 : q11EdgeS005G009082P00LogY = N3.frac (-44703974713) (2154319280839) := by simp only [q11EdgeS005G009082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44703974713 : Int) * (-44703974713 : Int) * (4641091563794666152543921 : Int) = (1998445355140543432369 : Int) * 2154319280839 * 2154319280839 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) = N3.frac (1998445355140543432369) (4641091563794666152543921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P00LogY ^ 2) = (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) := pow_two q11EdgeS005G009082P00LogY
  have hBridge8 : (q11EdgeS005G009082P00LogY ^ 2) = N3.frac (1998445355140543432369) (4641091563794666152543921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P00LogH1 = N3.frac (536012298895780931793043061328783597423887967355461604196288608722512175066520342181896736503886546467) (1607621425628227462232702146410794665958214535687389825777525809176285839856552995219054607032748270665) := by simp only [q11EdgeS005G009082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P00LogH2 = N3.frac (69299044220653637340853927790345117617028069476210822981514312173661357546848) (346388646621269887050767876620709236924030074054089878691697727986547157699865) := by simp only [q11EdgeS005G009082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (346388646621269887050767876620709236924030074054089878691697727986547157699865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1607621425628227462232702146410794665958214535687389825777525809176285839856552995219054607032748270665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1998445355140543432369 : Int) * (69299044220653637340853927790345117617028069476210822981514312173661357546848 : Int) * (1607621425628227462232702146410794665958214535687389825777525809176285839856552995219054607032748270665 : Int) = (138490353038444382142345858518708771149788792998328937113338997083561781002677108878534159637122912 : Int) * 4641091563794666152543921 * 346388646621269887050767876620709236924030074054089878691697727986547157699865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P00LogY ^ 2) * q11EdgeS005G009082P00LogH2) = N3.frac (138490353038444382142345858518708771149788792998328937113338997083561781002677108878534159637122912) (1607621425628227462232702146410794665958214535687389825777525809176285839856552995219054607032748270665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1607621425628227462232702146410794665958214535687389825777525809176285839856552995219054607032748270665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1607621425628227462232702146410794665958214535687389825777525809176285839856552995219054607032748270665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1607621425628227462232702146410794665958214535687389825777525809176285839856552995219054607032748270665 + (138490353038444382142345858518708771149788792998328937113338997083561781002677108878534159637122912 : Int) * 3) * (1607621425628227462232702146410794665958214535687389825777525809176285839856552995219054607032748270665 : Int) = (536012298895780931793043061328783597423887967355461604196288608722512175066520342181896736503886546467 : Int) * 3 * 1607621425628227462232702146410794665958214535687389825777525809176285839856552995219054607032748270665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082P00LogY ^ 2) * q11EdgeS005G009082P00LogH2)) = N3.frac (536012298895780931793043061328783597423887967355461604196288608722512175066520342181896736503886546467) (1607621425628227462232702146410794665958214535687389825777525809176285839856552995219054607032748270665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1607621425628227462232702146410794665958214535687389825777525809176285839856552995219054607032748270665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1607621425628227462232702146410794665958214535687389825777525809176285839856552995219054607032748270665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (536012298895780931793043061328783597423887967355461604196288608722512175066520342181896736503886546467 : Int) * 1607621425628227462232702146410794665958214535687389825777525809176285839856552995219054607032748270665 = (536012298895780931793043061328783597423887967355461604196288608722512175066520342181896736503886546467 : Int) * 1607621425628227462232702146410794665958214535687389825777525809176285839856552995219054607032748270665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082P00LogY ^ 2) * q11EdgeS005G009082P00LogH2)) = q11EdgeS005G009082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P00LogY ^ 2) 1 4 q11EdgeS005G009082P00LogH2 q11EdgeS005G009082P00LogH1 q11EdgeS005G009082P00LogH2_exact hBridge32
theorem q11EdgeS005G009082P00LogH0_exact : hsum (q11EdgeS005G009082P00LogY ^ 2) 0 6 = q11EdgeS005G009082P00LogH0 := by
  have hBridge1 : q11EdgeS005G009082P00LogY = N3.frac (-44703974713) (2154319280839) := by simp only [q11EdgeS005G009082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44703974713 : Int) * (-44703974713 : Int) * (4641091563794666152543921 : Int) = (1998445355140543432369 : Int) * 2154319280839 * 2154319280839 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) = N3.frac (1998445355140543432369) (4641091563794666152543921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P00LogY ^ 2) = (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) := pow_two q11EdgeS005G009082P00LogY
  have hBridge8 : (q11EdgeS005G009082P00LogY ^ 2) = N3.frac (1998445355140543432369) (4641091563794666152543921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P00LogH0 = N3.frac (7462189427547747260704770017969442092097019710250952403873889680899098849595033641924614107219328602197418450144003536998767788) (7461118236258720782664251827841447709039553184759752909275937704223005795320160210037403444531385147047301506540869503208377465) := by simp only [q11EdgeS005G009082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P00LogH1 = N3.frac (536012298895780931793043061328783597423887967355461604196288608722512175066520342181896736503886546467) (1607621425628227462232702146410794665958214535687389825777525809176285839856552995219054607032748270665) := by simp only [q11EdgeS005G009082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1607621425628227462232702146410794665958214535687389825777525809176285839856552995219054607032748270665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7461118236258720782664251827841447709039553184759752909275937704223005795320160210037403444531385147047301506540869503208377465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1998445355140543432369 : Int) * (536012298895780931793043061328783597423887967355461604196288608722512175066520342181896736503886546467 : Int) * (7461118236258720782664251827841447709039553184759752909275937704223005795320160210037403444531385147047301506540869503208377465 : Int) = (1071191289026478040518190127994383057466525491199494597951976676093054274873431887210662687943455150116943603134033790390323 : Int) * 4641091563794666152543921 * 1607621425628227462232702146410794665958214535687389825777525809176285839856552995219054607032748270665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P00LogY ^ 2) * q11EdgeS005G009082P00LogH1) = N3.frac (1071191289026478040518190127994383057466525491199494597951976676093054274873431887210662687943455150116943603134033790390323) (7461118236258720782664251827841447709039553184759752909275937704223005795320160210037403444531385147047301506540869503208377465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7461118236258720782664251827841447709039553184759752909275937704223005795320160210037403444531385147047301506540869503208377465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7461118236258720782664251827841447709039553184759752909275937704223005795320160210037403444531385147047301506540869503208377465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7461118236258720782664251827841447709039553184759752909275937704223005795320160210037403444531385147047301506540869503208377465 + (1071191289026478040518190127994383057466525491199494597951976676093054274873431887210662687943455150116943603134033790390323 : Int) * 1) * (7461118236258720782664251827841447709039553184759752909275937704223005795320160210037403444531385147047301506540869503208377465 : Int) = (7462189427547747260704770017969442092097019710250952403873889680899098849595033641924614107219328602197418450144003536998767788 : Int) * 1 * 7461118236258720782664251827841447709039553184759752909275937704223005795320160210037403444531385147047301506540869503208377465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082P00LogY ^ 2) * q11EdgeS005G009082P00LogH1)) = N3.frac (7462189427547747260704770017969442092097019710250952403873889680899098849595033641924614107219328602197418450144003536998767788) (7461118236258720782664251827841447709039553184759752909275937704223005795320160210037403444531385147047301506540869503208377465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7461118236258720782664251827841447709039553184759752909275937704223005795320160210037403444531385147047301506540869503208377465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7461118236258720782664251827841447709039553184759752909275937704223005795320160210037403444531385147047301506540869503208377465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7462189427547747260704770017969442092097019710250952403873889680899098849595033641924614107219328602197418450144003536998767788 : Int) * 7461118236258720782664251827841447709039553184759752909275937704223005795320160210037403444531385147047301506540869503208377465 = (7462189427547747260704770017969442092097019710250952403873889680899098849595033641924614107219328602197418450144003536998767788 : Int) * 7461118236258720782664251827841447709039553184759752909275937704223005795320160210037403444531385147047301506540869503208377465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082P00LogY ^ 2) * q11EdgeS005G009082P00LogH1)) = q11EdgeS005G009082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P00LogY ^ 2) 0 5 q11EdgeS005G009082P00LogH1 q11EdgeS005G009082P00LogH0 q11EdgeS005G009082P00LogH1_exact hBridge32
theorem q11EdgeS005G009082P00LogP0_exact : (q11EdgeS005G009082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G009082P00LogP0 := by
  have hBridge1 : q11EdgeS005G009082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G009082P00LogP1_exact : (q11EdgeS005G009082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G009082P00LogP1 := by
  have hBridge1 : q11EdgeS005G009082P00LogP1 = N3.frac (1998445355140543432369) (4641091563794666152543921) := by simp only [q11EdgeS005G009082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P00LogY = N3.frac (-44703974713) (2154319280839) := by simp only [q11EdgeS005G009082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44703974713 : Int) * (-44703974713 : Int) * (4641091563794666152543921 : Int) = (1998445355140543432369 : Int) * 2154319280839 * 2154319280839 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) = N3.frac (1998445355140543432369) (4641091563794666152543921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P00LogY ^ 2) = (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) := pow_two q11EdgeS005G009082P00LogY
  have hBridge10 : (q11EdgeS005G009082P00LogY ^ 2) = N3.frac (1998445355140543432369) (4641091563794666152543921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1998445355140543432369 : Int) * (4641091563794666152543921 : Int) = (1998445355140543432369 : Int) * 1 * 4641091563794666152543921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P00LogP0 * (q11EdgeS005G009082P00LogY ^ 2)) = N3.frac (1998445355140543432369) (4641091563794666152543921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1998445355140543432369 : Int) * 4641091563794666152543921 = (1998445355140543432369 : Int) * 4641091563794666152543921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P00LogP0 * (q11EdgeS005G009082P00LogY ^ 2)) = q11EdgeS005G009082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P00LogY ^ 2) 0 q11EdgeS005G009082P00LogP0 q11EdgeS005G009082P00LogP1 q11EdgeS005G009082P00LogP0_exact hBridge19
theorem q11EdgeS005G009082P00LogP2_exact : (q11EdgeS005G009082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G009082P00LogP2 := by
  have hBridge1 : q11EdgeS005G009082P00LogP2 = N3.frac (3993783837482812764206921848372059676952161) (21539730903526019721578019774076004320419834054241) := by simp only [q11EdgeS005G009082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P00LogP1 = N3.frac (1998445355140543432369) (4641091563794666152543921) := by simp only [q11EdgeS005G009082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P00LogY = N3.frac (-44703974713) (2154319280839) := by simp only [q11EdgeS005G009082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44703974713 : Int) * (-44703974713 : Int) * (4641091563794666152543921 : Int) = (1998445355140543432369 : Int) * 2154319280839 * 2154319280839 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) = N3.frac (1998445355140543432369) (4641091563794666152543921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P00LogY ^ 2) = (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) := pow_two q11EdgeS005G009082P00LogY
  have hBridge10 : (q11EdgeS005G009082P00LogY ^ 2) = N3.frac (1998445355140543432369) (4641091563794666152543921) := hBridge9.trans hBridge8
  have hInt11 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21539730903526019721578019774076004320419834054241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1998445355140543432369 : Int) * (1998445355140543432369 : Int) * (21539730903526019721578019774076004320419834054241 : Int) = (3993783837482812764206921848372059676952161 : Int) * 4641091563794666152543921 * 4641091563794666152543921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P00LogP1 * (q11EdgeS005G009082P00LogY ^ 2)) = N3.frac (3993783837482812764206921848372059676952161) (21539730903526019721578019774076004320419834054241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21539730903526019721578019774076004320419834054241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21539730903526019721578019774076004320419834054241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3993783837482812764206921848372059676952161 : Int) * 21539730903526019721578019774076004320419834054241 = (3993783837482812764206921848372059676952161 : Int) * 21539730903526019721578019774076004320419834054241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P00LogP1 * (q11EdgeS005G009082P00LogY ^ 2)) = q11EdgeS005G009082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P00LogY ^ 2) 1 q11EdgeS005G009082P00LogP1 q11EdgeS005G009082P00LogP2 q11EdgeS005G009082P00LogP1_exact hBridge19
theorem q11EdgeS005G009082P00LogP3_exact : (q11EdgeS005G009082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G009082P00LogP3 := by
  have hBridge1 : q11EdgeS005G009082P00LogP3 = N3.frac (7981358759452902149623704209653362437906193749619113027551899409) (99967863382761872164723773916510602286877366249376588367012331309248818961) := by simp only [q11EdgeS005G009082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P00LogP2 = N3.frac (3993783837482812764206921848372059676952161) (21539730903526019721578019774076004320419834054241) := by simp only [q11EdgeS005G009082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P00LogY = N3.frac (-44703974713) (2154319280839) := by simp only [q11EdgeS005G009082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44703974713 : Int) * (-44703974713 : Int) * (4641091563794666152543921 : Int) = (1998445355140543432369 : Int) * 2154319280839 * 2154319280839 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) = N3.frac (1998445355140543432369) (4641091563794666152543921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P00LogY ^ 2) = (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) := pow_two q11EdgeS005G009082P00LogY
  have hBridge10 : (q11EdgeS005G009082P00LogY ^ 2) = N3.frac (1998445355140543432369) (4641091563794666152543921) := hBridge9.trans hBridge8
  have hInt11 : (21539730903526019721578019774076004320419834054241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (99967863382761872164723773916510602286877366249376588367012331309248818961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3993783837482812764206921848372059676952161 : Int) * (1998445355140543432369 : Int) * (99967863382761872164723773916510602286877366249376588367012331309248818961 : Int) = (7981358759452902149623704209653362437906193749619113027551899409 : Int) * 21539730903526019721578019774076004320419834054241 * 4641091563794666152543921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P00LogP2 * (q11EdgeS005G009082P00LogY ^ 2)) = N3.frac (7981358759452902149623704209653362437906193749619113027551899409) (99967863382761872164723773916510602286877366249376588367012331309248818961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (99967863382761872164723773916510602286877366249376588367012331309248818961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (99967863382761872164723773916510602286877366249376588367012331309248818961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7981358759452902149623704209653362437906193749619113027551899409 : Int) * 99967863382761872164723773916510602286877366249376588367012331309248818961 = (7981358759452902149623704209653362437906193749619113027551899409 : Int) * 99967863382761872164723773916510602286877366249376588367012331309248818961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P00LogP2 * (q11EdgeS005G009082P00LogY ^ 2)) = q11EdgeS005G009082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P00LogY ^ 2) 2 q11EdgeS005G009082P00LogP2 q11EdgeS005G009082P00LogP3 q11EdgeS005G009082P00LogP2_exact hBridge19
theorem q11EdgeS005G009082P00LogP4_exact : (q11EdgeS005G009082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G009082P00LogP4 := by
  have hBridge1 : q11EdgeS005G009082P00LogP4 = N3.frac (15950309340538942197206901368382122115553786765381663552346884726640802403226282569921) (463960007396313841914199753653908994504535219534600238319632268160544253926855121275340434930086081) := by simp only [q11EdgeS005G009082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P00LogP3 = N3.frac (7981358759452902149623704209653362437906193749619113027551899409) (99967863382761872164723773916510602286877366249376588367012331309248818961) := by simp only [q11EdgeS005G009082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P00LogY = N3.frac (-44703974713) (2154319280839) := by simp only [q11EdgeS005G009082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44703974713 : Int) * (-44703974713 : Int) * (4641091563794666152543921 : Int) = (1998445355140543432369 : Int) * 2154319280839 * 2154319280839 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) = N3.frac (1998445355140543432369) (4641091563794666152543921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P00LogY ^ 2) = (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) := pow_two q11EdgeS005G009082P00LogY
  have hBridge10 : (q11EdgeS005G009082P00LogY ^ 2) = N3.frac (1998445355140543432369) (4641091563794666152543921) := hBridge9.trans hBridge8
  have hInt11 : (99967863382761872164723773916510602286877366249376588367012331309248818961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (463960007396313841914199753653908994504535219534600238319632268160544253926855121275340434930086081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7981358759452902149623704209653362437906193749619113027551899409 : Int) * (1998445355140543432369 : Int) * (463960007396313841914199753653908994504535219534600238319632268160544253926855121275340434930086081 : Int) = (15950309340538942197206901368382122115553786765381663552346884726640802403226282569921 : Int) * 99967863382761872164723773916510602286877366249376588367012331309248818961 * 4641091563794666152543921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P00LogP3 * (q11EdgeS005G009082P00LogY ^ 2)) = N3.frac (15950309340538942197206901368382122115553786765381663552346884726640802403226282569921) (463960007396313841914199753653908994504535219534600238319632268160544253926855121275340434930086081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (463960007396313841914199753653908994504535219534600238319632268160544253926855121275340434930086081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (463960007396313841914199753653908994504535219534600238319632268160544253926855121275340434930086081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15950309340538942197206901368382122115553786765381663552346884726640802403226282569921 : Int) * 463960007396313841914199753653908994504535219534600238319632268160544253926855121275340434930086081 = (15950309340538942197206901368382122115553786765381663552346884726640802403226282569921 : Int) * 463960007396313841914199753653908994504535219534600238319632268160544253926855121275340434930086081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P00LogP3 * (q11EdgeS005G009082P00LogY ^ 2)) = q11EdgeS005G009082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P00LogY ^ 2) 3 q11EdgeS005G009082P00LogP3 q11EdgeS005G009082P00LogP4 q11EdgeS005G009082P00LogP3_exact hBridge19
theorem q11EdgeS005G009082P00LogP5_exact : (q11EdgeS005G009082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G009082P00LogP5 := by
  have hBridge1 : q11EdgeS005G009082P00LogP5 = N3.frac (31875821614654873452688289826290344210038504748433493161602696232617733001006882080889810878723975577172849) (2153280876265143083019986097501139309968125017246681936298971920410679883209281445898240532332290085727936942724637663263601) := by simp only [q11EdgeS005G009082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P00LogP4 = N3.frac (15950309340538942197206901368382122115553786765381663552346884726640802403226282569921) (463960007396313841914199753653908994504535219534600238319632268160544253926855121275340434930086081) := by simp only [q11EdgeS005G009082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P00LogY = N3.frac (-44703974713) (2154319280839) := by simp only [q11EdgeS005G009082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44703974713 : Int) * (-44703974713 : Int) * (4641091563794666152543921 : Int) = (1998445355140543432369 : Int) * 2154319280839 * 2154319280839 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) = N3.frac (1998445355140543432369) (4641091563794666152543921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P00LogY ^ 2) = (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) := pow_two q11EdgeS005G009082P00LogY
  have hBridge10 : (q11EdgeS005G009082P00LogY ^ 2) = N3.frac (1998445355140543432369) (4641091563794666152543921) := hBridge9.trans hBridge8
  have hInt11 : (463960007396313841914199753653908994504535219534600238319632268160544253926855121275340434930086081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2153280876265143083019986097501139309968125017246681936298971920410679883209281445898240532332290085727936942724637663263601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15950309340538942197206901368382122115553786765381663552346884726640802403226282569921 : Int) * (1998445355140543432369 : Int) * (2153280876265143083019986097501139309968125017246681936298971920410679883209281445898240532332290085727936942724637663263601 : Int) = (31875821614654873452688289826290344210038504748433493161602696232617733001006882080889810878723975577172849 : Int) * 463960007396313841914199753653908994504535219534600238319632268160544253926855121275340434930086081 * 4641091563794666152543921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P00LogP4 * (q11EdgeS005G009082P00LogY ^ 2)) = N3.frac (31875821614654873452688289826290344210038504748433493161602696232617733001006882080889810878723975577172849) (2153280876265143083019986097501139309968125017246681936298971920410679883209281445898240532332290085727936942724637663263601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2153280876265143083019986097501139309968125017246681936298971920410679883209281445898240532332290085727936942724637663263601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2153280876265143083019986097501139309968125017246681936298971920410679883209281445898240532332290085727936942724637663263601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31875821614654873452688289826290344210038504748433493161602696232617733001006882080889810878723975577172849 : Int) * 2153280876265143083019986097501139309968125017246681936298971920410679883209281445898240532332290085727936942724637663263601 = (31875821614654873452688289826290344210038504748433493161602696232617733001006882080889810878723975577172849 : Int) * 2153280876265143083019986097501139309968125017246681936298971920410679883209281445898240532332290085727936942724637663263601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P00LogP4 * (q11EdgeS005G009082P00LogY ^ 2)) = q11EdgeS005G009082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P00LogY ^ 2) 4 q11EdgeS005G009082P00LogP4 q11EdgeS005G009082P00LogP5 q11EdgeS005G009082P00LogP4_exact hBridge19
theorem q11EdgeS005G009082P00LogP6_exact : (q11EdgeS005G009082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G009082P00LogP6 := by
  have hBridge1 : q11EdgeS005G009082P00LogP6 = N3.frac (63702087647095569158943280652617845450342101935293635258226520646403040532109375267444086958053492441909667638715595043654549281) (9993573709314541942879890110501754816434747865680027369029188921984359524078899830266191601204046790073824294635211416097591043382048210773353119521) := by simp only [q11EdgeS005G009082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P00LogP5 = N3.frac (31875821614654873452688289826290344210038504748433493161602696232617733001006882080889810878723975577172849) (2153280876265143083019986097501139309968125017246681936298971920410679883209281445898240532332290085727936942724637663263601) := by simp only [q11EdgeS005G009082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P00LogY = N3.frac (-44703974713) (2154319280839) := by simp only [q11EdgeS005G009082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44703974713 : Int) * (-44703974713 : Int) * (4641091563794666152543921 : Int) = (1998445355140543432369 : Int) * 2154319280839 * 2154319280839 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) = N3.frac (1998445355140543432369) (4641091563794666152543921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P00LogY ^ 2) = (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) := pow_two q11EdgeS005G009082P00LogY
  have hBridge10 : (q11EdgeS005G009082P00LogY ^ 2) = N3.frac (1998445355140543432369) (4641091563794666152543921) := hBridge9.trans hBridge8
  have hInt11 : (2153280876265143083019986097501139309968125017246681936298971920410679883209281445898240532332290085727936942724637663263601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9993573709314541942879890110501754816434747865680027369029188921984359524078899830266191601204046790073824294635211416097591043382048210773353119521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31875821614654873452688289826290344210038504748433493161602696232617733001006882080889810878723975577172849 : Int) * (1998445355140543432369 : Int) * (9993573709314541942879890110501754816434747865680027369029188921984359524078899830266191601204046790073824294635211416097591043382048210773353119521 : Int) = (63702087647095569158943280652617845450342101935293635258226520646403040532109375267444086958053492441909667638715595043654549281 : Int) * 2153280876265143083019986097501139309968125017246681936298971920410679883209281445898240532332290085727936942724637663263601 * 4641091563794666152543921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P00LogP5 * (q11EdgeS005G009082P00LogY ^ 2)) = N3.frac (63702087647095569158943280652617845450342101935293635258226520646403040532109375267444086958053492441909667638715595043654549281) (9993573709314541942879890110501754816434747865680027369029188921984359524078899830266191601204046790073824294635211416097591043382048210773353119521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9993573709314541942879890110501754816434747865680027369029188921984359524078899830266191601204046790073824294635211416097591043382048210773353119521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9993573709314541942879890110501754816434747865680027369029188921984359524078899830266191601204046790073824294635211416097591043382048210773353119521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (63702087647095569158943280652617845450342101935293635258226520646403040532109375267444086958053492441909667638715595043654549281 : Int) * 9993573709314541942879890110501754816434747865680027369029188921984359524078899830266191601204046790073824294635211416097591043382048210773353119521 = (63702087647095569158943280652617845450342101935293635258226520646403040532109375267444086958053492441909667638715595043654549281 : Int) * 9993573709314541942879890110501754816434747865680027369029188921984359524078899830266191601204046790073824294635211416097591043382048210773353119521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P00LogP5 * (q11EdgeS005G009082P00LogY ^ 2)) = q11EdgeS005G009082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P00LogY ^ 2) 5 q11EdgeS005G009082P00LogP5 q11EdgeS005G009082P00LogP6 q11EdgeS005G009082P00LogP5_exact hBridge19
def q11EdgeS005G009082P00LogPositive : QI := ⟨((716485212893 : Rat) / 1099511627776), ((716485212895 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G009082P00LogPositive_exact : logPos q11EdgeS005G009082P00LogArgument q11EdgeS005G009082P00LogK = q11EdgeS005G009082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G009082P00LogArgument q11EdgeS005G009082P00LogK q11EdgeS005G009082P00LogDown q11EdgeS005G009082P00LogUp q11EdgeS005G009082P00LogY q11EdgeS005G009082P00LogH0 q11EdgeS005G009082P00LogP6 q11EdgeS005G009082P00LogPositive
    q11EdgeS005G009082P00LogDown_exact q11EdgeS005G009082P00LogUp_exact q11EdgeS005G009082P00LogY_exact q11EdgeS005G009082P00LogH0_exact q11EdgeS005G009082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P00LogDown = N3.frac (1054807653063) (1099511627776) := by simp only [q11EdgeS005G009082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082P00LogUp = N3.frac (131850956633) (137438953472) := by simp only [q11EdgeS005G009082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082P00LogY = N3.frac (-44703974713) (2154319280839) := by simp only [q11EdgeS005G009082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G009082P00LogH0 = N3.frac (7462189427547747260704770017969442092097019710250952403873889680899098849595033641924614107219328602197418450144003536998767788) (7461118236258720782664251827841447709039553184759752909275937704223005795320160210037403444531385147047301506540869503208377465) := by simp only [q11EdgeS005G009082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082P00LogP6 = N3.frac (63702087647095569158943280652617845450342101935293635258226520646403040532109375267444086958053492441909667638715595043654549281) (9993573709314541942879890110501754816434747865680027369029188921984359524078899830266191601204046790073824294635211416097591043382048210773353119521) := by simp only [q11EdgeS005G009082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1054807653063 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G009082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2154319280839 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-44703974713 : Int) * 1 < (0 : Int) * 2154319280839 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G009082P00LogY) = N3.frac (44703974713) (2154319280839) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-44703974713) (2154319280839))
  have hInt18 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7461118236258720782664251827841447709039553184759752909275937704223005795320160210037403444531385147047301506540869503208377465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16073630872991635450451354216149378866254714336397522982502676127169070538253056775446042177913755077351468845886727242713618943558853893135 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-44703974713 : Int) * (7462189427547747260704770017969442092097019710250952403873889680899098849595033641924614107219328602197418450144003536998767788 : Int) * (16073630872991635450451354216149378866254714336397522982502676127169070538253056775446042177913755077351468845886727242713618943558853893135 : Int) = (-333589527472710439142661057441786494891822986269721163146944927535864954076783774218982245701415936577471030629117185326575475106910944844 : Int) * 2154319280839 * 7461118236258720782664251827841447709039553184759752909275937704223005795320160210037403444531385147047301506540869503208377465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogH0) = N3.frac (-333589527472710439142661057441786494891822986269721163146944927535864954076783774218982245701415936577471030629117185326575475106910944844) (16073630872991635450451354216149378866254714336397522982502676127169070538253056775446042177913755077351468845886727242713618943558853893135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (16073630872991635450451354216149378866254714336397522982502676127169070538253056775446042177913755077351468845886727242713618943558853893135 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16073630872991635450451354216149378866254714336397522982502676127169070538253056775446042177913755077351468845886727242713618943558853893135 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-333589527472710439142661057441786494891822986269721163146944927535864954076783774218982245701415936577471030629117185326575475106910944844 : Int) * (16073630872991635450451354216149378866254714336397522982502676127169070538253056775446042177913755077351468845886727242713618943558853893135 : Int) = (-667179054945420878285322114883572989783645972539442326293889855071729908153567548437964491402831873154942061258234370653150950213821889688 : Int) * 1 * 16073630872991635450451354216149378866254714336397522982502676127169070538253056775446042177913755077351468845886727242713618943558853893135 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogH0)) = N3.frac (-667179054945420878285322114883572989783645972539442326293889855071729908153567548437964491402831873154942061258234370653150950213821889688) (16073630872991635450451354216149378866254714336397522982502676127169070538253056775446042177913755077351468845886727242713618943558853893135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9993573709314541942879890110501754816434747865680027369029188921984359524078899830266191601204046790073824294635211416097591043382048210773353119521 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21529348526462041634029706679411488677589210479962086731332799540008811086719675786233381056241283967288347558136975103774085124419141751756076784471077932158119 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44703974713 : Int) * (63702087647095569158943280652617845450342101935293635258226520646403040532109375267444086958053492441909667638715595043654549281 : Int) * (21529348526462041634029706679411488677589210479962086731332799540008811086719675786233381056241283967288347558136975103774085124419141751756076784471077932158119 : Int) = (2847736515341069991575743096095890300264635422114635032813603604202773938353731576506048075514196417824466403551376380630281102165236331353 : Int) * 2154319280839 * 9993573709314541942879890110501754816434747865680027369029188921984359524078899830266191601204046790073824294635211416097591043382048210773353119521 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G009082P00LogY) * q11EdgeS005G009082P00LogP6) = N3.frac (2847736515341069991575743096095890300264635422114635032813603604202773938353731576506048075514196417824466403551376380630281102165236331353) (21529348526462041634029706679411488677589210479962086731332799540008811086719675786233381056241283967288347558136975103774085124419141751756076784471077932158119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2154319280839 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-44703974713 : Int) * (-44703974713 : Int) * (4641091563794666152543921 : Int) = (1998445355140543432369 : Int) * 2154319280839 * 2154319280839 := by decide +kernel
  have hBridge37 : (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) = N3.frac (1998445355140543432369) (4641091563794666152543921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G009082P00LogY ^ 2) = (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogY) := pow_two q11EdgeS005G009082P00LogY
  have hBridge39 : (q11EdgeS005G009082P00LogY ^ 2) = N3.frac (1998445355140543432369) (4641091563794666152543921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4641091563794666152543921 - (1998445355140543432369 : Int) * 1) * (4641091563794666152543921 : Int) = (4639093118439525609111552 : Int) * 1 * 4641091563794666152543921 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G009082P00LogY ^ 2)) = N3.frac (4639093118439525609111552) (4641091563794666152543921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (21529348526462041634029706679411488677589210479962086731332799540008811086719675786233381056241283967288347558136975103774085124419141751756076784471077932158119 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4641091563794666152543921 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (21520078029215757717125426618276609426526236813771980998409696186655910392246521538546205593050544213904918683124069442175315230881748888817003593086308532092928 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4639093118439525609111552 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2847736515341069991575743096095890300264635422114635032813603604202773938353731576506048075514196417824466403551376380630281102165236331353 : Int) * 4641091563794666152543921 * (21520078029215757717125426618276609426526236813771980998409696186655910392246521538546205593050544213904918683124069442175315230881748888817003593086308532092928 : Int) = (2847736515341069991575743096095890300264635422114635032813603604202773938353731576506048075514196417824466403551376380630281102165236331353 : Int) * 21529348526462041634029706679411488677589210479962086731332799540008811086719675786233381056241283967288347558136975103774085124419141751756076784471077932158119 * (4639093118439525609111552 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G009082P00LogY) * q11EdgeS005G009082P00LogP6) / ((1 : Rat) - (q11EdgeS005G009082P00LogY ^ 2))) = N3.frac (2847736515341069991575743096095890300264635422114635032813603604202773938353731576506048075514196417824466403551376380630281102165236331353) (21520078029215757717125426618276609426526236813771980998409696186655910392246521538546205593050544213904918683124069442175315230881748888817003593086308532092928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (21520078029215757717125426618276609426526236813771980998409696186655910392246521538546205593050544213904918683124069442175315230881748888817003593086308532092928 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (10760039014607878858562713309138304713263118406885990499204848093327955196123260769273102796525272106952459341562034721087657615440874444408501796543154266046464 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2847736515341069991575743096095890300264635422114635032813603604202773938353731576506048075514196417824466403551376380630281102165236331353 : Int) * (10760039014607878858562713309138304713263118406885990499204848093327955196123260769273102796525272106952459341562034721087657615440874444408501796543154266046464 : Int) = (2847736515341069991575743096095890300264635422114635032813603604202773938353731576506048075514196417824466403551376380630281102165236331353 : Int) * 1 * 21520078029215757717125426618276609426526236813771980998409696186655910392246521538546205593050544213904918683124069442175315230881748888817003593086308532092928 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G009082P00LogY) * q11EdgeS005G009082P00LogP6) / ((1 : Rat) - (q11EdgeS005G009082P00LogY ^ 2)))) = N3.frac (2847736515341069991575743096095890300264635422114635032813603604202773938353731576506048075514196417824466403551376380630281102165236331353) (10760039014607878858562713309138304713263118406885990499204848093327955196123260769273102796525272106952459341562034721087657615440874444408501796543154266046464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G009082P00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G009082P00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G009082P00LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G009082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((131850956633 : Int) * 1099511627776 - (1054807653063 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G009082P00LogUp - q11EdgeS005G009082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1054807653063 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1054807653063 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1054807653063 : Int) = (1 : Int) * 1099511627776 * (1054807653063 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082P00LogUp - q11EdgeS005G009082P00LogDown) / q11EdgeS005G009082P00LogDown) = N3.frac (1) (1054807653063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (16073630872991635450451354216149378866254714336397522982502676127169070538253056775446042177913755077351468845886727242713618943558853893135 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (10760039014607878858562713309138304713263118406885990499204848093327955196123260769273102796525272106952459341562034721087657615440874444408501796543154266046464 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (12427845061872100081639933872054741943818901759953319026581599547793788251522366188510433729986689283530090539504150102856244545834209983291819575007343177283665920 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-667179054945420878285322114883572989783645972539442326293889855071729908153567548437964491402831873154942061258234370653150950213821889688 : Int) * 10760039014607878858562713309138304713263118406885990499204848093327955196123260769273102796525272106952459341562034721087657615440874444408501796543154266046464 - (2847736515341069991575743096095890300264635422114635032813603604202773938353731576506048075514196417824466403551376380630281102165236331353 : Int) * 16073630872991635450451354216149378866254714336397522982502676127169070538253056775446042177913755077351468845886727242713618943558853893135) * (12427845061872100081639933872054741943818901759953319026581599547793788251522366188510433729986689283530090539504150102856244545834209983291819575007343177283665920 : Int) = (-515850960427381357099674001474640851886245145800364751287644956016992092659907566960248400392036496209480722592188038808673025862041542487313809383817727867792011 : Int) * 16073630872991635450451354216149378866254714336397522982502676127169070538253056775446042177913755077351468845886727242713618943558853893135 * 10760039014607878858562713309138304713263118406885990499204848093327955196123260769273102796525272106952459341562034721087657615440874444408501796543154266046464 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P00LogY) * q11EdgeS005G009082P00LogP6) / ((1 : Rat) - (q11EdgeS005G009082P00LogY ^ 2))))) = N3.frac (-515850960427381357099674001474640851886245145800364751287644956016992092659907566960248400392036496209480722592188038808673025862041542487313809383817727867792011) (12427845061872100081639933872054741943818901759953319026581599547793788251522366188510433729986689283530090539504150102856244545834209983291819575007343177283665920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G009082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12427845061872100081639933872054741943818901759953319026581599547793788251522366188510433729986689283530090539504150102856244545834209983291819575007343177283665920 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1185211664378366478122704875188326067335024047847110655458602862147692513611065501071017621039074829438218168211379061017631964286252020196134526730284040192000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-515850960427381357099674001474640851886245145800364751287644956016992092659907566960248400392036496209480722592188038808673025862041542487313809383817727867792011 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 12427845061872100081639933872054741943818901759953319026581599547793788251522366188510433729986689283530090539504150102856244545834209983291819575007343177283665920) * (1185211664378366478122704875188326067335024047847110655458602862147692513611065501071017621039074829438218168211379061017631964286252020196134526730284040192000000000000000000000 : Int) = (772330742325315845844585850412373358237329140386779617330353059028710790823758249830472745594651449534978117195843390698959218747403534187985743864003084839920549102908306041189 : Int) * 12427845061872100081639933872054741943818901759953319026581599547793788251522366188510433729986689283530090539504150102856244545834209983291819575007343177283665920 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P00LogY) * q11EdgeS005G009082P00LogP6) / ((1 : Rat) - (q11EdgeS005G009082P00LogY ^ 2))))) + ((q11EdgeS005G009082P00LogK : Rat) * L2.lo)) = N3.frac (772330742325315845844585850412373358237329140386779617330353059028710790823758249830472745594651449534978117195843390698959218747403534187985743864003084839920549102908306041189) (1185211664378366478122704875188326067335024047847110655458602862147692513611065501071017621039074829438218168211379061017631964286252020196134526730284040192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (16073630872991635450451354216149378866254714336397522982502676127169070538253056775446042177913755077351468845886727242713618943558853893135 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (10760039014607878858562713309138304713263118406885990499204848093327955196123260769273102796525272106952459341562034721087657615440874444408501796543154266046464 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (12427845061872100081639933872054741943818901759953319026581599547793788251522366188510433729986689283530090539504150102856244545834209983291819575007343177283665920 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-667179054945420878285322114883572989783645972539442326293889855071729908153567548437964491402831873154942061258234370653150950213821889688 : Int) * 10760039014607878858562713309138304713263118406885990499204848093327955196123260769273102796525272106952459341562034721087657615440874444408501796543154266046464 + (2847736515341069991575743096095890300264635422114635032813603604202773938353731576506048075514196417824466403551376380630281102165236331353 : Int) * 16073630872991635450451354216149378866254714336397522982502676127169070538253056775446042177913755077351468845886727242713618943558853893135) * (12427845061872100081639933872054741943818901759953319026581599547793788251522366188510433729986689283530090539504150102856244545834209983291819575007343177283665920 : Int) = (-515850960427381357093095730124202980205705179248383244694033648191907285734108142634539992594439376267751751537750245083498508469837863048057860037816031942366581 : Int) * 16073630872991635450451354216149378866254714336397522982502676127169070538253056775446042177913755077351468845886727242713618943558853893135 * 10760039014607878858562713309138304713263118406885990499204848093327955196123260769273102796525272106952459341562034721087657615440874444408501796543154266046464 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P00LogY) * q11EdgeS005G009082P00LogP6) / ((1 : Rat) - (q11EdgeS005G009082P00LogY ^ 2))))) = N3.frac (-515850960427381357093095730124202980205705179248383244694033648191907285734108142634539992594439376267751751537750245083498508469837863048057860037816031942366581) (12427845061872100081639933872054741943818901759953319026581599547793788251522366188510433729986689283530090539504150102856244545834209983291819575007343177283665920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12427845061872100081639933872054741943818901759953319026581599547793788251522366188510433729986689283530090539504150102856244545834209983291819575007343177283665920 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1054807653063 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (12427845061872100081639933872054741943818901759953319026581599547793788251522366188510433729986689283530090539504150102856244545834209983291819575007343177283665920 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-515850960427381357093095730124202980205705179248383244694033648191907285734108142634539992594439376267751751537750245083498508469837863048057860037816031942366581 : Int) * 1054807653063 + (1 : Int) * 12427845061872100081639933872054741943818901759953319026581599547793788251522366188510433729986689283530090539504150102856244545834209983291819575007343177283665920) * (12427845061872100081639933872054741943818901759953319026581599547793788251522366188510433729986689283530090539504150102856244545834209983291819575007343177283665920 : Int) = (-515850960415599261062806662784897543226970536512378541789602765433036693870868275750356270640720427238755281510524046215761530101338279448033736761484152874554741 : Int) * 12427845061872100081639933872054741943818901759953319026581599547793788251522366188510433729986689283530090539504150102856244545834209983291819575007343177283665920 * 1054807653063 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P00LogY) * q11EdgeS005G009082P00LogP6) / ((1 : Rat) - (q11EdgeS005G009082P00LogY ^ 2))))) + ((q11EdgeS005G009082P00LogUp - q11EdgeS005G009082P00LogDown) / q11EdgeS005G009082P00LogDown)) = N3.frac (-515850960415599261062806662784897543226970536512378541789602765433036693870868275750356270640720427238755281510524046215761530101338279448033736761484152874554741) (12427845061872100081639933872054741943818901759953319026581599547793788251522366188510433729986689283530090539504150102856244545834209983291819575007343177283665920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G009082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12427845061872100081639933872054741943818901759953319026581599547793788251522366188510433729986689283530090539504150102856244545834209983291819575007343177283665920 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1185211664378366478122704875188326067335024047847110655458602862147692513611065501071017621039074829438218168211379061017631964286252020196134526730284040192000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-515850960415599261062806662784897543226970536512378541789602765433036693870868275750356270640720427238755281510524046215761530101338279448033736761484152874554741 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 12427845061872100081639933872054741943818901759953319026581599547793788251522366188510433729986689283530090539504150102856244545834209983291819575007343177283665920) * (1185211664378366478122704875188326067335024047847110655458602862147692513611065501071017621039074829438218168211379061017631964286252020196134526730284040192000000000000000000000 : Int) = (772330742326439474084150286729017588959843726183139723936060331781845396023154468202597028241101343024742891023553607400127430331514501170077296328313519655950010923034586175131 : Int) * 12427845061872100081639933872054741943818901759953319026581599547793788251522366188510433729986689283530090539504150102856244545834209983291819575007343177283665920 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P00LogY) * q11EdgeS005G009082P00LogP6) / ((1 : Rat) - (q11EdgeS005G009082P00LogY ^ 2))))) + ((q11EdgeS005G009082P00LogUp - q11EdgeS005G009082P00LogDown) / q11EdgeS005G009082P00LogDown)) + ((q11EdgeS005G009082P00LogK : Rat) * L2.hi)) = N3.frac (772330742326439474084150286729017588959843726183139723936060331781845396023154468202597028241101343024742891023553607400127430331514501170077296328313519655950010923034586175131) (1185211664378366478122704875188326067335024047847110655458602862147692513611065501071017621039074829438218168211379061017631964286252020196134526730284040192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1185211664378366478122704875188326067335024047847110655458602862147692513611065501071017621039074829438218168211379061017631964286252020196134526730284040192000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (716485212893 : Int) * 1185211664378366478122704875188326067335024047847110655458602862147692513611065501071017621039074829438218168211379061017631964286252020196134526730284040192000000000000000000000 ≤ (772330742325315845844585850412373358237329140386779617330353059028710790823758249830472745594651449534978117195843390698959218747403534187985743864003084839920549102908306041189 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (772330742325315845844585850412373358237329140386779617330353059028710790823758249830472745594651449534978117195843390698959218747403534187985743864003084839920549102908306041189 : Int) * 1099511627776 < ((716485212893 : Int)+1) * 1185211664378366478122704875188326067335024047847110655458602862147692513611065501071017621039074829438218168211379061017631964286252020196134526730284040192000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P00LogY) * q11EdgeS005G009082P00LogP6) / ((1 : Rat) - (q11EdgeS005G009082P00LogY ^ 2))))) + ((q11EdgeS005G009082P00LogK : Rat) * L2.lo))) = N3.frac (716485212893) 1099511627776 := root129_rdn_cert (716485212893 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1185211664378366478122704875188326067335024047847110655458602862147692513611065501071017621039074829438218168211379061017631964286252020196134526730284040192000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((716485212895 : Int)-1) * 1185211664378366478122704875188326067335024047847110655458602862147692513611065501071017621039074829438218168211379061017631964286252020196134526730284040192000000000000000000000 < (772330742326439474084150286729017588959843726183139723936060331781845396023154468202597028241101343024742891023553607400127430331514501170077296328313519655950010923034586175131 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (772330742326439474084150286729017588959843726183139723936060331781845396023154468202597028241101343024742891023553607400127430331514501170077296328313519655950010923034586175131 : Int) * 1099511627776 ≤ (716485212895 : Int) * 1185211664378366478122704875188326067335024047847110655458602862147692513611065501071017621039074829438218168211379061017631964286252020196134526730284040192000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P00LogY) * q11EdgeS005G009082P00LogP6) / ((1 : Rat) - (q11EdgeS005G009082P00LogY ^ 2))))) + ((q11EdgeS005G009082P00LogUp - q11EdgeS005G009082P00LogDown) / q11EdgeS005G009082P00LogDown)) + ((q11EdgeS005G009082P00LogK : Rat) * L2.hi))) = N3.frac (716485212895) 1099511627776 := root129_rup_cert (716485212895 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G009082P00LogPositive.lo = N3.frac (716485212893) (1099511627776) := by simp only [q11EdgeS005G009082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G009082P00LogPositive.hi = N3.frac (716485212895) (1099511627776) := by simp only [q11EdgeS005G009082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (716485212893 : Int) * 1099511627776 = (716485212893 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P00LogY) * q11EdgeS005G009082P00LogP6) / ((1 : Rat) - (q11EdgeS005G009082P00LogY ^ 2))))) + ((q11EdgeS005G009082P00LogK : Rat) * L2.lo))) = q11EdgeS005G009082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (716485212895 : Int) * 1099511627776 = (716485212895 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G009082P00LogY * q11EdgeS005G009082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P00LogY) * q11EdgeS005G009082P00LogP6) / ((1 : Rat) - (q11EdgeS005G009082P00LogY ^ 2))))) + ((q11EdgeS005G009082P00LogUp - q11EdgeS005G009082P00LogDown) / q11EdgeS005G009082P00LogDown)) + ((q11EdgeS005G009082P00LogK : Rat) * L2.hi))) = q11EdgeS005G009082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G009082P00LogValue : QI := ⟨((716485212893 : Rat) / 1099511627776), ((716485212895 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G009082P00LogValue_exact : logI q11EdgeS005G009082P00LogArgument = q11EdgeS005G009082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G009082P00LogArgument q11EdgeS005G009082P00LogK q11EdgeS005G009082P00LogPositive q11EdgeS005G009082P00LogValue q11EdgeS005G009082P00LogK_exact q11EdgeS005G009082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P00LogArgument = N3.frac (54577441868202788793142474097413012200321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28445248654619148752787401572908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28445248654619148752787401572908025000000 < (54577441868202788793142474097413012200321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G009082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P00LogPositive.lo = N3.frac (716485212893) (1099511627776) := by simp only [q11EdgeS005G009082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G009082P00LogPositive.hi = N3.frac (716485212895) (1099511627776) := by simp only [q11EdgeS005G009082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G009082P00LogValue.lo = N3.frac (716485212893) (1099511627776) := by simp only [q11EdgeS005G009082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G009082P00LogValue.hi = N3.frac (716485212895) (1099511627776) := by simp only [q11EdgeS005G009082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (716485212893 : Int) * 1099511627776 = (716485212893 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082P00LogPositive.lo = q11EdgeS005G009082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (716485212895 : Int) * 1099511627776 = (716485212895 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G009082P00LogPositive.hi = q11EdgeS005G009082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G009082P00AtanMagnitude : Rat := ((44079255491773718037 : Rat) / 64196413006250000000)
def q11EdgeS005G009082P00AtanReduced : Rat := ((44079255491773718037 : Rat) / 64196413006250000000)
def q11EdgeS005G009082P00AtanRatio : Rat := ((-16272217051655127852 : Rat) / 389023418500321154111)
def q11EdgeS005G009082P00AtanDown : Rat := ((-45990783607 : Rat) / 1099511627776)
def q11EdgeS005G009082P00AtanUp : Rat := ((-22995391803 : Rat) / 549755813888)
def q11EdgeS005G009082P00AtanIndex : Nat := 3
theorem q11EdgeS005G009082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G009082P00AtanArgument = q11EdgeS005G009082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G009082P00AtanArgument = N3.frac (44079255491773718037) (64196413006250000000) := by simp only [q11EdgeS005G009082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (64196413006250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 64196413006250000000 ≤ (44079255491773718037 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G009082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082P00AtanMagnitude = N3.frac (44079255491773718037) (64196413006250000000) := by simp only [q11EdgeS005G009082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (44079255491773718037 : Int) * 64196413006250000000 = (44079255491773718037 : Int) * 64196413006250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P00AtanArgument = q11EdgeS005G009082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G009082P00AtanMagnitude = q11EdgeS005G009082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G009082P00AtanMagnitude = N3.frac (44079255491773718037) (64196413006250000000) := by simp only [q11EdgeS005G009082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (64196413006250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (44079255491773718037 : Int) * 1 ≤ (1 : Int) * 64196413006250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G009082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082P00AtanReduced = N3.frac (44079255491773718037) (64196413006250000000) := by simp only [q11EdgeS005G009082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (44079255491773718037 : Int) * 64196413006250000000 = (44079255491773718037 : Int) * 64196413006250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P00AtanMagnitude = q11EdgeS005G009082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082P00AtanIndex_exact : atIdx q11EdgeS005G009082P00AtanReduced = q11EdgeS005G009082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G009082P00AtanReduced = N3.frac (44079255491773718037) (64196413006250000000) := by simp only [q11EdgeS005G009082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (64196413006250000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 64196413006250000000 ≤ (44079255491773718037 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (64196413006250000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 64196413006250000000 ≤ (44079255491773718037 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (64196413006250000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 64196413006250000000 ≤ (44079255491773718037 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G009082P00AtanIndex]
theorem q11EdgeS005G009082P00AtanRatio_exact : (q11EdgeS005G009082P00AtanReduced - (q11EdgeS005G009082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G009082P00AtanReduced * ((q11EdgeS005G009082P00AtanIndex : Rat) / 4)) = q11EdgeS005G009082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G009082P00AtanReduced = N3.frac (44079255491773718037) (64196413006250000000) := by simp only [q11EdgeS005G009082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G009082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G009082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G009082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G009082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((44079255491773718037 : Int) * 4 - (3 : Int) * 64196413006250000000) * (64196413006250000000 : Int) = (-4068054262913781963 : Int) * 64196413006250000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G009082P00AtanReduced - ((q11EdgeS005G009082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4068054262913781963) (64196413006250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (256785652025000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44079255491773718037 : Int) * (3 : Int) * (256785652025000000000 : Int) = (132237766475321154111 : Int) * 64196413006250000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P00AtanReduced * ((q11EdgeS005G009082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (132237766475321154111) (256785652025000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (256785652025000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (256785652025000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 256785652025000000000 + (132237766475321154111 : Int) * 1) * (256785652025000000000 : Int) = (389023418500321154111 : Int) * 1 * 256785652025000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G009082P00AtanReduced * ((q11EdgeS005G009082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (389023418500321154111) (256785652025000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (64196413006250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (256785652025000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (389023418500321154111 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (389023418500321154111 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-4068054262913781963 : Int) * 256785652025000000000 * (389023418500321154111 : Int) = (-16272217051655127852 : Int) * 64196413006250000000 * (389023418500321154111 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G009082P00AtanReduced - ((q11EdgeS005G009082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082P00AtanReduced * ((q11EdgeS005G009082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-16272217051655127852) (389023418500321154111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G009082P00AtanRatio = N3.frac (-16272217051655127852) (389023418500321154111) := by simp only [q11EdgeS005G009082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (389023418500321154111 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (389023418500321154111 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-16272217051655127852 : Int) * 389023418500321154111 = (-16272217051655127852 : Int) * 389023418500321154111 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G009082P00AtanReduced - ((q11EdgeS005G009082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082P00AtanReduced * ((q11EdgeS005G009082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G009082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G009082P00AtanDown_exact : rdn q11EdgeS005G009082P00AtanRatio = q11EdgeS005G009082P00AtanDown := by
  have hBridge1 : q11EdgeS005G009082P00AtanRatio = N3.frac (-16272217051655127852) (389023418500321154111) := by simp only [q11EdgeS005G009082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (389023418500321154111 : Nat) := by decide +kernel
  have hInt3 : (-45990783607 : Int) * 389023418500321154111 ≤ (-16272217051655127852 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-16272217051655127852 : Int) * 1099511627776 < ((-45990783607 : Int)+1) * 389023418500321154111 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G009082P00AtanRatio) = N3.frac (-45990783607) 1099511627776 := root129_rdn_cert (-45990783607 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082P00AtanDown = N3.frac (-45990783607) (1099511627776) := by simp only [q11EdgeS005G009082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-45990783607 : Int) * 1099511627776 = (-45990783607 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G009082P00AtanRatio) = q11EdgeS005G009082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G009082P00AtanUp_exact : rup q11EdgeS005G009082P00AtanRatio = q11EdgeS005G009082P00AtanUp := by
  have hBridge1 : q11EdgeS005G009082P00AtanRatio = N3.frac (-16272217051655127852) (389023418500321154111) := by simp only [q11EdgeS005G009082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (389023418500321154111 : Nat) := by decide +kernel
  have hInt3 : ((-45990783606 : Int)-1) * 389023418500321154111 < (-16272217051655127852 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-16272217051655127852 : Int) * 1099511627776 ≤ (-45990783606 : Int) * 389023418500321154111 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G009082P00AtanRatio) = N3.frac (-45990783606) 1099511627776 := root129_rup_cert (-45990783606 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082P00AtanUp = N3.frac (-22995391803) (549755813888) := by simp only [q11EdgeS005G009082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-45990783606 : Int) * 549755813888 = (-22995391803 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G009082P00AtanRatio) = q11EdgeS005G009082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G009082P00AtanH0 : Rat := ((8942283080690301799909531128872838651151850902746107705449434793776106542854863067142403461187490277950194977968883784458133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G009082P00AtanH1 : Rat := ((2464478413443302925032968636016118534112792579870424881598942905258264095858264384283338713127739643 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G009082P00AtanH2 : Rat := ((1222896902519199896398044259794103468770624212686399391059981639598782180213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G009082P00AtanH3 : Rat := ((144492050169411786311874093080889438372641046292639 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G009082P00AtanH4 : Rat := ((13279147646169847822393895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G009082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082P00AtanP1 : Rat := ((2115152176785899930449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G009082P00AtanP2 : Rat := ((4473868730962130872632540714727743037341601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G009082P00AtanP3 : Rat := ((9462913184948922813346591886819730358240630613491284235754308849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G009082P00AtanP4 : Rat := ((20015501421880707351402369184217254359748743142080550261438923845285406867481165243201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G009082P00AtanP5 : Rat := ((42335831401952253342095826345794515360258201940069032313236178838074214693469339196880279079825142070127249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G009082P00AtanP6 : Rat := ((89546725945880166258932125560197335342168651200657018370937866632508873389335896752261262236521627795753084191238372869679704801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G009082P00AtanH6_exact : hsum (-q11EdgeS005G009082P00AtanDown ^ 2) 6 0 = q11EdgeS005G009082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G009082P00AtanDown = N3.frac (-45990783607) (1099511627776) := by simp only [q11EdgeS005G009082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45990783607 : Int) * (-45990783607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2115152176785899930449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P00AtanDown ^ 2) = (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) := pow_two q11EdgeS005G009082P00AtanDown
  have hBridge8 : (q11EdgeS005G009082P00AtanDown ^ 2) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P00AtanDown ^ 2)) = N3.frac (-2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G009082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G009082P00AtanH5_exact : hsum (-q11EdgeS005G009082P00AtanDown ^ 2) 5 1 = q11EdgeS005G009082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G009082P00AtanDown = N3.frac (-45990783607) (1099511627776) := by simp only [q11EdgeS005G009082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45990783607 : Int) * (-45990783607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2115152176785899930449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P00AtanDown ^ 2) = (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) := pow_two q11EdgeS005G009082P00AtanDown
  have hBridge8 : (q11EdgeS005G009082P00AtanDown ^ 2) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P00AtanDown ^ 2)) = N3.frac (-2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2115152176785899930449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P00AtanDown ^ 2)) * q11EdgeS005G009082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082P00AtanDown ^ 2)) * q11EdgeS005G009082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082P00AtanDown ^ 2)) * q11EdgeS005G009082P00AtanH6)) = q11EdgeS005G009082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P00AtanDown ^ 2) 5 0 q11EdgeS005G009082P00AtanH6 q11EdgeS005G009082P00AtanH5 q11EdgeS005G009082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_62e9167c2b3f3745 : q11EdgeS005G009082P00AtanH4 = N3.frac (13279147646169847822393895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G009082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P00AtanH4_exact : hsum (-q11EdgeS005G009082P00AtanDown ^ 2) 4 2 = q11EdgeS005G009082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G009082P00AtanDown = N3.frac (-45990783607) (1099511627776) := by simp only [q11EdgeS005G009082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45990783607 : Int) * (-45990783607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2115152176785899930449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P00AtanDown ^ 2) = (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) := pow_two q11EdgeS005G009082P00AtanDown
  have hBridge8 : (q11EdgeS005G009082P00AtanDown ^ 2) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P00AtanDown ^ 2)) = N3.frac (-2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P00AtanH4 = N3.frac (13279147646169847822393895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62e9167c2b3f3745
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2115152176785899930449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2115152176785899930449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P00AtanDown ^ 2)) * q11EdgeS005G009082P00AtanH5) = N3.frac (-2115152176785899930449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2115152176785899930449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13279147646169847822393895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082P00AtanDown ^ 2)) * q11EdgeS005G009082P00AtanH5)) = N3.frac (13279147646169847822393895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13279147646169847822393895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13279147646169847822393895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082P00AtanDown ^ 2)) * q11EdgeS005G009082P00AtanH5)) = q11EdgeS005G009082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P00AtanDown ^ 2) 4 1 q11EdgeS005G009082P00AtanH5 q11EdgeS005G009082P00AtanH4 q11EdgeS005G009082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a9e6db345f78ec93 : q11EdgeS005G009082P00AtanH3 = N3.frac (144492050169411786311874093080889438372641046292639) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G009082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P00AtanH3_exact : hsum (-q11EdgeS005G009082P00AtanDown ^ 2) 3 3 = q11EdgeS005G009082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G009082P00AtanDown = N3.frac (-45990783607) (1099511627776) := by simp only [q11EdgeS005G009082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45990783607 : Int) * (-45990783607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2115152176785899930449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P00AtanDown ^ 2) = (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) := pow_two q11EdgeS005G009082P00AtanDown
  have hBridge8 : (q11EdgeS005G009082P00AtanDown ^ 2) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P00AtanDown ^ 2)) = N3.frac (-2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P00AtanH3 = N3.frac (144492050169411786311874093080889438372641046292639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9e6db345f78ec93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P00AtanH4 = N3.frac (13279147646169847822393895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62e9167c2b3f3745
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2115152176785899930449 : Int) * (13279147646169847822393895 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-28087418049657512898672194003225796185182208855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P00AtanDown ^ 2)) * q11EdgeS005G009082P00AtanH4) = N3.frac (-28087418049657512898672194003225796185182208855) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-28087418049657512898672194003225796185182208855 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144492050169411786311874093080889438372641046292639 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082P00AtanDown ^ 2)) * q11EdgeS005G009082P00AtanH4)) = N3.frac (144492050169411786311874093080889438372641046292639) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144492050169411786311874093080889438372641046292639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144492050169411786311874093080889438372641046292639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082P00AtanDown ^ 2)) * q11EdgeS005G009082P00AtanH4)) = q11EdgeS005G009082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P00AtanDown ^ 2) 3 2 q11EdgeS005G009082P00AtanH4 q11EdgeS005G009082P00AtanH3 q11EdgeS005G009082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_318286bcfbd0adfb : q11EdgeS005G009082P00AtanH2 = N3.frac (1222896902519199896398044259794103468770624212686399391059981639598782180213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G009082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P00AtanH2_exact : hsum (-q11EdgeS005G009082P00AtanDown ^ 2) 2 4 = q11EdgeS005G009082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G009082P00AtanDown = N3.frac (-45990783607) (1099511627776) := by simp only [q11EdgeS005G009082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45990783607 : Int) * (-45990783607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2115152176785899930449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P00AtanDown ^ 2) = (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) := pow_two q11EdgeS005G009082P00AtanDown
  have hBridge8 : (q11EdgeS005G009082P00AtanDown ^ 2) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P00AtanDown ^ 2)) = N3.frac (-2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P00AtanH2 = N3.frac (1222896902519199896398044259794103468770624212686399391059981639598782180213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_318286bcfbd0adfb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P00AtanH3 = N3.frac (144492050169411786311874093080889438372641046292639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9e6db345f78ec93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2115152176785899930449 : Int) * (144492050169411786311874093080889438372641046292639 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-305622674444088800636181644147812539564425569680909383658291579400664911 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P00AtanDown ^ 2)) * q11EdgeS005G009082P00AtanH3) = N3.frac (-305622674444088800636181644147812539564425569680909383658291579400664911) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-305622674444088800636181644147812539564425569680909383658291579400664911 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222896902519199896398044259794103468770624212686399391059981639598782180213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082P00AtanDown ^ 2)) * q11EdgeS005G009082P00AtanH3)) = N3.frac (1222896902519199896398044259794103468770624212686399391059981639598782180213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222896902519199896398044259794103468770624212686399391059981639598782180213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222896902519199896398044259794103468770624212686399391059981639598782180213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082P00AtanDown ^ 2)) * q11EdgeS005G009082P00AtanH3)) = q11EdgeS005G009082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P00AtanDown ^ 2) 2 3 q11EdgeS005G009082P00AtanH3 q11EdgeS005G009082P00AtanH2 q11EdgeS005G009082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_51db285e0cfe9791 : q11EdgeS005G009082P00AtanH1 = N3.frac (2464478413443302925032968636016118534112792579870424881598942905258264095858264384283338713127739643) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G009082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P00AtanH1_exact : hsum (-q11EdgeS005G009082P00AtanDown ^ 2) 1 5 = q11EdgeS005G009082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G009082P00AtanDown = N3.frac (-45990783607) (1099511627776) := by simp only [q11EdgeS005G009082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45990783607 : Int) * (-45990783607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2115152176785899930449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P00AtanDown ^ 2) = (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) := pow_two q11EdgeS005G009082P00AtanDown
  have hBridge8 : (q11EdgeS005G009082P00AtanDown ^ 2) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P00AtanDown ^ 2)) = N3.frac (-2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P00AtanH1 = N3.frac (2464478413443302925032968636016118534112792579870424881598942905258264095858264384283338713127739643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51db285e0cfe9791
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P00AtanH2 = N3.frac (1222896902519199896398044259794103468770624212686399391059981639598782180213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_318286bcfbd0adfb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2115152176785899930449 : Int) * (1222896902519199896398044259794103468770624212686399391059981639598782180213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2586613045348220133281434609714158253331143451509067689890151776399687418375450993182497284005637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P00AtanDown ^ 2)) * q11EdgeS005G009082P00AtanH2) = N3.frac (-2586613045348220133281434609714158253331143451509067689890151776399687418375450993182497284005637) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2586613045348220133281434609714158253331143451509067689890151776399687418375450993182497284005637 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464478413443302925032968636016118534112792579870424881598942905258264095858264384283338713127739643 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082P00AtanDown ^ 2)) * q11EdgeS005G009082P00AtanH2)) = N3.frac (2464478413443302925032968636016118534112792579870424881598942905258264095858264384283338713127739643) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464478413443302925032968636016118534112792579870424881598942905258264095858264384283338713127739643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464478413443302925032968636016118534112792579870424881598942905258264095858264384283338713127739643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082P00AtanDown ^ 2)) * q11EdgeS005G009082P00AtanH2)) = q11EdgeS005G009082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P00AtanDown ^ 2) 1 4 q11EdgeS005G009082P00AtanH2 q11EdgeS005G009082P00AtanH1 q11EdgeS005G009082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2a89d796af1263c4 : q11EdgeS005G009082P00AtanH0 = N3.frac (8942283080690301799909531128872838651151850902746107705449434793776106542854863067142403461187490277950194977968883784458133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G009082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P00AtanH0_exact : hsum (-q11EdgeS005G009082P00AtanDown ^ 2) 0 6 = q11EdgeS005G009082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G009082P00AtanDown = N3.frac (-45990783607) (1099511627776) := by simp only [q11EdgeS005G009082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45990783607 : Int) * (-45990783607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2115152176785899930449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P00AtanDown ^ 2) = (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) := pow_two q11EdgeS005G009082P00AtanDown
  have hBridge8 : (q11EdgeS005G009082P00AtanDown ^ 2) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P00AtanDown ^ 2)) = N3.frac (-2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P00AtanH0 = N3.frac (8942283080690301799909531128872838651151850902746107705449434793776106542854863067142403461187490277950194977968883784458133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2a89d796af1263c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P00AtanH1 = N3.frac (2464478413443302925032968636016118534112792579870424881598942905258264095858264384283338713127739643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51db285e0cfe9791
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2115152176785899930449 : Int) * (2464478413443302925032968636016118534112792579870424881598942905258264095858264384283338713127739643 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5212746880836463248228802117597493400579669407151766508799876637237467433491672249317687928187307975209512916686280089707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P00AtanDown ^ 2)) * q11EdgeS005G009082P00AtanH1) = N3.frac (-5212746880836463248228802117597493400579669407151766508799876637237467433491672249317687928187307975209512916686280089707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5212746880836463248228802117597493400579669407151766508799876637237467433491672249317687928187307975209512916686280089707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942283080690301799909531128872838651151850902746107705449434793776106542854863067142403461187490277950194977968883784458133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082P00AtanDown ^ 2)) * q11EdgeS005G009082P00AtanH1)) = N3.frac (8942283080690301799909531128872838651151850902746107705449434793776106542854863067142403461187490277950194977968883784458133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942283080690301799909531128872838651151850902746107705449434793776106542854863067142403461187490277950194977968883784458133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942283080690301799909531128872838651151850902746107705449434793776106542854863067142403461187490277950194977968883784458133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082P00AtanDown ^ 2)) * q11EdgeS005G009082P00AtanH1)) = q11EdgeS005G009082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P00AtanDown ^ 2) 0 5 q11EdgeS005G009082P00AtanH1 q11EdgeS005G009082P00AtanH0 q11EdgeS005G009082P00AtanH1_exact hBridge33
theorem q11EdgeS005G009082P00AtanP0_exact : (q11EdgeS005G009082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G009082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G009082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_61eae4dffdba8bd0 : q11EdgeS005G009082P00AtanP1 = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G009082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P00AtanP1_exact : (q11EdgeS005G009082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G009082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G009082P00AtanP1 = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_61eae4dffdba8bd0
  have hBridge2 : q11EdgeS005G009082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P00AtanDown = N3.frac (-45990783607) (1099511627776) := by simp only [q11EdgeS005G009082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45990783607 : Int) * (-45990783607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2115152176785899930449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P00AtanDown ^ 2) = (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) := pow_two q11EdgeS005G009082P00AtanDown
  have hBridge10 : (q11EdgeS005G009082P00AtanDown ^ 2) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2115152176785899930449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2115152176785899930449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P00AtanP0 * (q11EdgeS005G009082P00AtanDown ^ 2)) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2115152176785899930449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2115152176785899930449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P00AtanP0 * (q11EdgeS005G009082P00AtanDown ^ 2)) = q11EdgeS005G009082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P00AtanDown ^ 2) 0 q11EdgeS005G009082P00AtanP0 q11EdgeS005G009082P00AtanP1 q11EdgeS005G009082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ab4496993b178cde : q11EdgeS005G009082P00AtanP2 = N3.frac (4473868730962130872632540714727743037341601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G009082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P00AtanP2_exact : (q11EdgeS005G009082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G009082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G009082P00AtanP2 = N3.frac (4473868730962130872632540714727743037341601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab4496993b178cde
  have hBridge2 : q11EdgeS005G009082P00AtanP1 = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_61eae4dffdba8bd0
  have hBridge3 : q11EdgeS005G009082P00AtanDown = N3.frac (-45990783607) (1099511627776) := by simp only [q11EdgeS005G009082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45990783607 : Int) * (-45990783607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2115152176785899930449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P00AtanDown ^ 2) = (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) := pow_two q11EdgeS005G009082P00AtanDown
  have hBridge10 : (q11EdgeS005G009082P00AtanDown ^ 2) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2115152176785899930449 : Int) * (2115152176785899930449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4473868730962130872632540714727743037341601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P00AtanP1 * (q11EdgeS005G009082P00AtanDown ^ 2)) = N3.frac (4473868730962130872632540714727743037341601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4473868730962130872632540714727743037341601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4473868730962130872632540714727743037341601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P00AtanP1 * (q11EdgeS005G009082P00AtanDown ^ 2)) = q11EdgeS005G009082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P00AtanDown ^ 2) 1 q11EdgeS005G009082P00AtanP1 q11EdgeS005G009082P00AtanP2 q11EdgeS005G009082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a50f58281e6f8486 : q11EdgeS005G009082P00AtanP3 = N3.frac (9462913184948922813346591886819730358240630613491284235754308849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G009082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P00AtanP3_exact : (q11EdgeS005G009082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G009082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G009082P00AtanP3 = N3.frac (9462913184948922813346591886819730358240630613491284235754308849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a50f58281e6f8486
  have hBridge2 : q11EdgeS005G009082P00AtanP2 = N3.frac (4473868730962130872632540714727743037341601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab4496993b178cde
  have hBridge3 : q11EdgeS005G009082P00AtanDown = N3.frac (-45990783607) (1099511627776) := by simp only [q11EdgeS005G009082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45990783607 : Int) * (-45990783607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2115152176785899930449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P00AtanDown ^ 2) = (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) := pow_two q11EdgeS005G009082P00AtanDown
  have hBridge10 : (q11EdgeS005G009082P00AtanDown ^ 2) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4473868730962130872632540714727743037341601 : Int) * (2115152176785899930449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9462913184948922813346591886819730358240630613491284235754308849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P00AtanP2 * (q11EdgeS005G009082P00AtanDown ^ 2)) = N3.frac (9462913184948922813346591886819730358240630613491284235754308849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9462913184948922813346591886819730358240630613491284235754308849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9462913184948922813346591886819730358240630613491284235754308849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P00AtanP2 * (q11EdgeS005G009082P00AtanDown ^ 2)) = q11EdgeS005G009082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P00AtanDown ^ 2) 2 q11EdgeS005G009082P00AtanP2 q11EdgeS005G009082P00AtanP3 q11EdgeS005G009082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ef9b4e1e78a677d1 : q11EdgeS005G009082P00AtanP4 = N3.frac (20015501421880707351402369184217254359748743142080550261438923845285406867481165243201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G009082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P00AtanP4_exact : (q11EdgeS005G009082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G009082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G009082P00AtanP4 = N3.frac (20015501421880707351402369184217254359748743142080550261438923845285406867481165243201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ef9b4e1e78a677d1
  have hBridge2 : q11EdgeS005G009082P00AtanP3 = N3.frac (9462913184948922813346591886819730358240630613491284235754308849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a50f58281e6f8486
  have hBridge3 : q11EdgeS005G009082P00AtanDown = N3.frac (-45990783607) (1099511627776) := by simp only [q11EdgeS005G009082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45990783607 : Int) * (-45990783607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2115152176785899930449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P00AtanDown ^ 2) = (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) := pow_two q11EdgeS005G009082P00AtanDown
  have hBridge10 : (q11EdgeS005G009082P00AtanDown ^ 2) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9462913184948922813346591886819730358240630613491284235754308849 : Int) * (2115152176785899930449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20015501421880707351402369184217254359748743142080550261438923845285406867481165243201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P00AtanP3 * (q11EdgeS005G009082P00AtanDown ^ 2)) = N3.frac (20015501421880707351402369184217254359748743142080550261438923845285406867481165243201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20015501421880707351402369184217254359748743142080550261438923845285406867481165243201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20015501421880707351402369184217254359748743142080550261438923845285406867481165243201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P00AtanP3 * (q11EdgeS005G009082P00AtanDown ^ 2)) = q11EdgeS005G009082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P00AtanDown ^ 2) 3 q11EdgeS005G009082P00AtanP3 q11EdgeS005G009082P00AtanP4 q11EdgeS005G009082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_de9d46bd15e4b45e : q11EdgeS005G009082P00AtanP5 = N3.frac (42335831401952253342095826345794515360258201940069032313236178838074214693469339196880279079825142070127249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G009082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P00AtanP5_exact : (q11EdgeS005G009082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G009082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G009082P00AtanP5 = N3.frac (42335831401952253342095826345794515360258201940069032313236178838074214693469339196880279079825142070127249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de9d46bd15e4b45e
  have hBridge2 : q11EdgeS005G009082P00AtanP4 = N3.frac (20015501421880707351402369184217254359748743142080550261438923845285406867481165243201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ef9b4e1e78a677d1
  have hBridge3 : q11EdgeS005G009082P00AtanDown = N3.frac (-45990783607) (1099511627776) := by simp only [q11EdgeS005G009082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45990783607 : Int) * (-45990783607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2115152176785899930449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P00AtanDown ^ 2) = (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) := pow_two q11EdgeS005G009082P00AtanDown
  have hBridge10 : (q11EdgeS005G009082P00AtanDown ^ 2) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20015501421880707351402369184217254359748743142080550261438923845285406867481165243201 : Int) * (2115152176785899930449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (42335831401952253342095826345794515360258201940069032313236178838074214693469339196880279079825142070127249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P00AtanP4 * (q11EdgeS005G009082P00AtanDown ^ 2)) = N3.frac (42335831401952253342095826345794515360258201940069032313236178838074214693469339196880279079825142070127249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42335831401952253342095826345794515360258201940069032313236178838074214693469339196880279079825142070127249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (42335831401952253342095826345794515360258201940069032313236178838074214693469339196880279079825142070127249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P00AtanP4 * (q11EdgeS005G009082P00AtanDown ^ 2)) = q11EdgeS005G009082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P00AtanDown ^ 2) 4 q11EdgeS005G009082P00AtanP4 q11EdgeS005G009082P00AtanP5 q11EdgeS005G009082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_187a207bc9810568 : q11EdgeS005G009082P00AtanP6 = N3.frac (89546725945880166258932125560197335342168651200657018370937866632508873389335896752261262236521627795753084191238372869679704801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G009082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P00AtanP6_exact : (q11EdgeS005G009082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G009082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G009082P00AtanP6 = N3.frac (89546725945880166258932125560197335342168651200657018370937866632508873389335896752261262236521627795753084191238372869679704801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_187a207bc9810568
  have hBridge2 : q11EdgeS005G009082P00AtanP5 = N3.frac (42335831401952253342095826345794515360258201940069032313236178838074214693469339196880279079825142070127249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de9d46bd15e4b45e
  have hBridge3 : q11EdgeS005G009082P00AtanDown = N3.frac (-45990783607) (1099511627776) := by simp only [q11EdgeS005G009082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45990783607 : Int) * (-45990783607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2115152176785899930449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P00AtanDown ^ 2) = (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanDown) := pow_two q11EdgeS005G009082P00AtanDown
  have hBridge10 : (q11EdgeS005G009082P00AtanDown ^ 2) = N3.frac (2115152176785899930449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42335831401952253342095826345794515360258201940069032313236178838074214693469339196880279079825142070127249 : Int) * (2115152176785899930449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (89546725945880166258932125560197335342168651200657018370937866632508873389335896752261262236521627795753084191238372869679704801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P00AtanP5 * (q11EdgeS005G009082P00AtanDown ^ 2)) = N3.frac (89546725945880166258932125560197335342168651200657018370937866632508873389335896752261262236521627795753084191238372869679704801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89546725945880166258932125560197335342168651200657018370937866632508873389335896752261262236521627795753084191238372869679704801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (89546725945880166258932125560197335342168651200657018370937866632508873389335896752261262236521627795753084191238372869679704801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P00AtanP5 * (q11EdgeS005G009082P00AtanDown ^ 2)) = q11EdgeS005G009082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P00AtanDown ^ 2) 5 q11EdgeS005G009082P00AtanP5 q11EdgeS005G009082P00AtanP6 q11EdgeS005G009082P00AtanP5_exact hBridge19
def q11EdgeS005G009082P00AtanSeries : QI := ⟨((-6463417781292117588842213775594073086838510526870756183430123069971423257711089441445299246979239477515370770241862022820737157647610770553283268272374289912783 : Rat) / (45045 * 2 ^ 520)), ((-6463417781151498396853243922383800701018107636078956717651715689964422292368028893640229088855706618537021104222536656942329330029555795299572647186912568290353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G009082P00AtanShifted : QI := ⟨((8872016569389557241548846563918936586821461329137356492031586312895155534021133623660683575094304014828647491128623022094997184165063917509284732800393123548728247655664544609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8872016569402967732742959557017249350333699140372699485244701836858557191261633821172793002972837050813857911310481368661472478639796278623677175604747346774579182499890107551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G009082P00AtanPositive : QI := ⟨((8872016569389557241548846563918936586821461329137356492031586312895155534021133623660683575094304014828647491128623022094997184165063917509284732800393123548728247655664544609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8872016569402967732742959557017249350333699140372699485244701836858557191261633821172793002972837050813857911310481368661472478639796278623677175604747346774579182499890107551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G009082P00AtanValue : QI := ⟨((330786480949 : Rat) / 549755813888), ((165393240475 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c73d2fee5f1c3da1 : q11EdgeS005G009082P00AtanSeries.lo = N3.frac (-6463417781292117588842213775594073086838510526870756183430123069971423257711089441445299246979239477515370770241862022820737157647610770553283268272374289912783) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b649886cdb009a7 : q11EdgeS005G009082P00AtanSeries.hi = N3.frac (-6463417781151498396853243922383800701018107636078956717651715689964422292368028893640229088855706618537021104222536656942329330029555795299572647186912568290353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P00AtanSeries_exact : atser q11EdgeS005G009082P00AtanRatio = q11EdgeS005G009082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G009082P00AtanRatio q11EdgeS005G009082P00AtanDown q11EdgeS005G009082P00AtanUp q11EdgeS005G009082P00AtanH0 q11EdgeS005G009082P00AtanP6 q11EdgeS005G009082P00AtanSeries
    q11EdgeS005G009082P00AtanDown_exact q11EdgeS005G009082P00AtanUp_exact q11EdgeS005G009082P00AtanH0_exact q11EdgeS005G009082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P00AtanDown = N3.frac (-45990783607) (1099511627776) := by simp only [q11EdgeS005G009082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082P00AtanUp = N3.frac (-22995391803) (549755813888) := by simp only [q11EdgeS005G009082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082P00AtanH0 = N3.frac (8942283080690301799909531128872838651151850902746107705449434793776106542854863067142403461187490277950194977968883784458133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2a89d796af1263c4
  have hBridge7 : q11EdgeS005G009082P00AtanP6 = N3.frac (89546725945880166258932125560197335342168651200657018370937866632508873389335896752261262236521627795753084191238372869679704801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_187a207bc9810568
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-45990783607 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-45990783607 : Int) * (8942283080690301799909531128872838651151850902746107705449434793776106542854863067142403461187490277950194977968883784458133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-411262606116564990263161858324821152224950536165723841542840250281013586419414879328562589437361688628623700755225066510345224554225731 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanH0) = N3.frac (-411262606116564990263161858324821152224950536165723841542840250281013586419414879328562589437361688628623700755225066510345224554225731) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G009082P00AtanDown) = N3.frac (45990783607) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-45990783607) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (45990783607 : Int) * (89546725945880166258932125560197335342168651200657018370937866632508873389335896752261262236521627795753084191238372869679704801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4118324095692307119567730117539589301939691739468477668123627081937941387556307888970541799448547036329876488642096612004218914902429997207 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G009082P00AtanDown) * q11EdgeS005G009082P00AtanP6) = N3.frac (4118324095692307119567730117539589301939691739468477668123627081937941387556307888970541799448547036329876488642096612004218914902429997207) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4118324095692307119567730117539589301939691739468477668123627081937941387556307888970541799448547036329876488642096612004218914902429997207 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4118324095692307119567730117539589301939691739468477668123627081937941387556307888970541799448547036329876488642096612004218914902429997207 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G009082P00AtanDown) * q11EdgeS005G009082P00AtanP6) / (13 : Rat)) = N3.frac (4118324095692307119567730117539589301939691739468477668123627081937941387556307888970541799448547036329876488642096612004218914902429997207) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-411262606116564990263161858324821152224950536165723841542840250281013586419414879328562589437361688628623700755225066510345224554225731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4118324095692307119567730117539589301939691739468477668123627081937941387556307888970541799448547036329876488642096612004218914902429997207 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6463417781292117588842213775594073086838510526870756183430123069971423257711089441445299246979239477515370770241862022820737157647610770553283268272374289912783 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanH0) - (((-q11EdgeS005G009082P00AtanDown) * q11EdgeS005G009082P00AtanP6) / (13 : Rat))) = N3.frac (-6463417781292117588842213775594073086838510526870756183430123069971423257711089441445299246979239477515370770241862022820737157647610770553283268272374289912783) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-411262606116564990263161858324821152224950536165723841542840250281013586419414879328562589437361688628623700755225066510345224554225731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4118324095692307119567730117539589301939691739468477668123627081937941387556307888970541799448547036329876488642096612004218914902429997207 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6463417781292117560302227792446384748234140812321402320988059315454873017614353763615365431214025806949516100063431061054693091357881249364046187998534409268273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanH0) + (((-q11EdgeS005G009082P00AtanDown) * q11EdgeS005G009082P00AtanP6) / (13 : Rat))) = N3.frac (-6463417781292117560302227792446384748234140812321402320988059315454873017614353763615365431214025806949516100063431061054693091357881249364046187998534409268273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-22995391803 : Int) * 1099511627776 - (-45990783607 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G009082P00AtanUp - q11EdgeS005G009082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-6463417781292117560302227792446384748234140812321402320988059315454873017614353763615365431214025806949516100063431061054693091357881249364046187998534409268273 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6463417781151498396853243922383800701018107636078956717651715689964422292368028893640229088855706618537021104222536656942329330029555795299572647186912568290353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanH0) + (((-q11EdgeS005G009082P00AtanDown) * q11EdgeS005G009082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G009082P00AtanUp - q11EdgeS005G009082P00AtanDown)) = N3.frac (-6463417781151498396853243922383800701018107636078956717651715689964422292368028893640229088855706618537021104222536656942329330029555795299572647186912568290353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G009082P00AtanSeries.lo = N3.frac (-6463417781292117588842213775594073086838510526870756183430123069971423257711089441445299246979239477515370770241862022820737157647610770553283268272374289912783) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c73d2fee5f1c3da1
  have hBridge53 : q11EdgeS005G009082P00AtanSeries.hi = N3.frac (-6463417781151498396853243922383800701018107636078956717651715689964422292368028893640229088855706618537021104222536656942329330029555795299572647186912568290353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b649886cdb009a7
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-6463417781292117588842213775594073086838510526870756183430123069971423257711089441445299246979239477515370770241862022820737157647610770553283268272374289912783 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6463417781292117588842213775594073086838510526870756183430123069971423257711089441445299246979239477515370770241862022820737157647610770553283268272374289912783 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanH0) - (((-q11EdgeS005G009082P00AtanDown) * q11EdgeS005G009082P00AtanP6) / (13 : Rat))) = q11EdgeS005G009082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-6463417781151498396853243922383800701018107636078956717651715689964422292368028893640229088855706618537021104222536656942329330029555795299572647186912568290353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6463417781151498396853243922383800701018107636078956717651715689964422292368028893640229088855706618537021104222536656942329330029555795299572647186912568290353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G009082P00AtanDown * q11EdgeS005G009082P00AtanH0) + (((-q11EdgeS005G009082P00AtanDown) * q11EdgeS005G009082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G009082P00AtanUp - q11EdgeS005G009082P00AtanDown)) = q11EdgeS005G009082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c50ce5ad62f70095 : q11EdgeS005G009082P00AtanShifted.lo = N3.frac (8872016569389557241548846563918936586821461329137356492031586312895155534021133623660683575094304014828647491128623022094997184165063917509284732800393123548728247655664544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0bcb7ae2157543de : q11EdgeS005G009082P00AtanShifted.hi = N3.frac (8872016569402967732742959557017249350333699140372699485244701836858557191261633821172793002972837050813857911310481368661472478639796278623677175604747346774579182499890107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P00AtanShifted_exact : atanS q11EdgeS005G009082P00AtanReduced = q11EdgeS005G009082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G009082P00AtanReduced q11EdgeS005G009082P00AtanRatio q11EdgeS005G009082P00AtanIndex q11EdgeS005G009082P00AtanSeries q11EdgeS005G009082P00AtanShifted
    q11EdgeS005G009082P00AtanIndex_exact q11EdgeS005G009082P00AtanRatio_exact q11EdgeS005G009082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082P00AtanSeries.lo = N3.frac (-6463417781292117588842213775594073086838510526870756183430123069971423257711089441445299246979239477515370770241862022820737157647610770553283268272374289912783) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c73d2fee5f1c3da1
  have hBridge9 : q11EdgeS005G009082P00AtanSeries.hi = N3.frac (-6463417781151498396853243922383800701018107636078956717651715689964422292368028893640229088855706618537021104222536656942329330029555795299572647186912568290353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b649886cdb009a7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6463417781292117588842213775594073086838510526870756183430123069971423257711089441445299246979239477515370770241862022820737157647610770553283268272374289912783 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8872016569389557241548846563918936586821461329137356492031586312895155534021133623660683575094304014828647491128623022094997184165063917509284732800393123548728247655664544609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G009082P00AtanSeries.lo) = N3.frac (8872016569389557241548846563918936586821461329137356492031586312895155534021133623660683575094304014828647491128623022094997184165063917509284732800393123548728247655664544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6463417781151498396853243922383800701018107636078956717651715689964422292368028893640229088855706618537021104222536656942329330029555795299572647186912568290353 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8872016569402967732742959557017249350333699140372699485244701836858557191261633821172793002972837050813857911310481368661472478639796278623677175604747346774579182499890107551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G009082P00AtanSeries.hi) = N3.frac (8872016569402967732742959557017249350333699140372699485244701836858557191261633821172793002972837050813857911310481368661472478639796278623677175604747346774579182499890107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G009082P00AtanShifted.lo = N3.frac (8872016569389557241548846563918936586821461329137356492031586312895155534021133623660683575094304014828647491128623022094997184165063917509284732800393123548728247655664544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c50ce5ad62f70095
  have hBridge21 : q11EdgeS005G009082P00AtanShifted.hi = N3.frac (8872016569402967732742959557017249350333699140372699485244701836858557191261633821172793002972837050813857911310481368661472478639796278623677175604747346774579182499890107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bcb7ae2157543de
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8872016569389557241548846563918936586821461329137356492031586312895155534021133623660683575094304014828647491128623022094997184165063917509284732800393123548728247655664544609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8872016569389557241548846563918936586821461329137356492031586312895155534021133623660683575094304014828647491128623022094997184165063917509284732800393123548728247655664544609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G009082P00AtanSeries.lo) = q11EdgeS005G009082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8872016569402967732742959557017249350333699140372699485244701836858557191261633821172793002972837050813857911310481368661472478639796278623677175604747346774579182499890107551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8872016569402967732742959557017249350333699140372699485244701836858557191261633821172793002972837050813857911310481368661472478639796278623677175604747346774579182499890107551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G009082P00AtanSeries.hi) = q11EdgeS005G009082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G009082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e7b52d4fb9103c9f : q11EdgeS005G009082P00AtanPositive.lo = N3.frac (8872016569389557241548846563918936586821461329137356492031586312895155534021133623660683575094304014828647491128623022094997184165063917509284732800393123548728247655664544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_458616b1d9496ae6 : q11EdgeS005G009082P00AtanPositive.hi = N3.frac (8872016569402967732742959557017249350333699140372699485244701836858557191261633821172793002972837050813857911310481368661472478639796278623677175604747346774579182499890107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P00AtanPositive_exact : atanP q11EdgeS005G009082P00AtanMagnitude = q11EdgeS005G009082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G009082P00AtanMagnitude q11EdgeS005G009082P00AtanReduced q11EdgeS005G009082P00AtanShifted q11EdgeS005G009082P00AtanPositive
    q11EdgeS005G009082P00AtanReduced_exact q11EdgeS005G009082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P00AtanMagnitude = N3.frac (44079255491773718037) (64196413006250000000) := by simp only [q11EdgeS005G009082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (64196413006250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (44079255491773718037 : Int) * 1 ≤ (1 : Int) * 64196413006250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G009082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P00AtanShifted.lo = N3.frac (8872016569389557241548846563918936586821461329137356492031586312895155534021133623660683575094304014828647491128623022094997184165063917509284732800393123548728247655664544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c50ce5ad62f70095
  have hBridge10 : q11EdgeS005G009082P00AtanShifted.hi = N3.frac (8872016569402967732742959557017249350333699140372699485244701836858557191261633821172793002972837050813857911310481368661472478639796278623677175604747346774579182499890107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bcb7ae2157543de
  have hBridge11 : q11EdgeS005G009082P00AtanPositive.lo = N3.frac (8872016569389557241548846563918936586821461329137356492031586312895155534021133623660683575094304014828647491128623022094997184165063917509284732800393123548728247655664544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7b52d4fb9103c9f
  have hBridge12 : q11EdgeS005G009082P00AtanPositive.hi = N3.frac (8872016569402967732742959557017249350333699140372699485244701836858557191261633821172793002972837050813857911310481368661472478639796278623677175604747346774579182499890107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_458616b1d9496ae6
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (8872016569389557241548846563918936586821461329137356492031586312895155534021133623660683575094304014828647491128623022094997184165063917509284732800393123548728247655664544609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8872016569389557241548846563918936586821461329137356492031586312895155534021133623660683575094304014828647491128623022094997184165063917509284732800393123548728247655664544609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G009082P00AtanShifted.lo = q11EdgeS005G009082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (8872016569402967732742959557017249350333699140372699485244701836858557191261633821172793002972837050813857911310481368661472478639796278623677175604747346774579182499890107551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8872016569402967732742959557017249350333699140372699485244701836858557191261633821172793002972837050813857911310481368661472478639796278623677175604747346774579182499890107551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G009082P00AtanShifted.hi = q11EdgeS005G009082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G009082P00AtanValue_exact : atanI q11EdgeS005G009082P00AtanArgument = q11EdgeS005G009082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G009082P00AtanArgument q11EdgeS005G009082P00AtanMagnitude q11EdgeS005G009082P00AtanPositive q11EdgeS005G009082P00AtanValue
    q11EdgeS005G009082P00AtanMagnitude_exact q11EdgeS005G009082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P00AtanArgument = N3.frac (44079255491773718037) (64196413006250000000) := by simp only [q11EdgeS005G009082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64196413006250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 64196413006250000000 ≤ (44079255491773718037 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G009082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P00AtanPositive.lo = N3.frac (8872016569389557241548846563918936586821461329137356492031586312895155534021133623660683575094304014828647491128623022094997184165063917509284732800393123548728247655664544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7b52d4fb9103c9f
  have hBridge10 : q11EdgeS005G009082P00AtanPositive.hi = N3.frac (8872016569402967732742959557017249350333699140372699485244701836858557191261633821172793002972837050813857911310481368661472478639796278623677175604747346774579182499890107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_458616b1d9496ae6
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (661572961898 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (8872016569389557241548846563918936586821461329137356492031586312895155534021133623660683575094304014828647491128623022094997184165063917509284732800393123548728247655664544609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8284128454926359782047510553598088995704058376983651818684413255537128925913730823121983343525797246441877005414294763985444312544788657101023990529676818551779390051355459584 rfl
  have hInt13 : (8872016569389557241548846563918936586821461329137356492031586312895155534021133623660683575094304014828647491128623022094997184165063917509284732800393123548728247655664544609 : Int) * 1099511627776 < ((661572961898 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6460859538341811271426902435761831385455805719417333525543072712051905759991125709349706787356238029444292063238299575875574819566152095907694361996667373448220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS005G009082P00AtanPositive.lo) = N3.frac (661572961898) 1099511627776 := root129_rdn_cert (661572961898 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((661572961900 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (8872016569402967732742959557017249350333699140372699485244701836858557191261633821172793002972837050813857911310481368661472478639796278623677175604747346774579182499890107551 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8284131463773079758570417772735703342331590170011436699791818490546482718997816808812226015733654926587700514718892042926342451263328033180795917558759679857545094519718936575 rfl
  have hInt17 : (8872016569402967732742959557017249350333699140372699485244701836858557191261633821172793002972837050813857911310481368661472478639796278623677175604747346774579182499890107551 : Int) * 1099511627776 ≤ (661572961900 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6460856529495091294903995216624217038828273926389548644435667477042551966907039723659464115148380349298468553933702296934676680847612719827922434967584512142454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS005G009082P00AtanPositive.hi) = N3.frac (661572961900) 1099511627776 := root129_rup_cert (661572961900 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G009082P00AtanValue.lo = N3.frac (330786480949) (549755813888) := by simp only [q11EdgeS005G009082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G009082P00AtanValue.hi = N3.frac (165393240475) (274877906944) := by simp only [q11EdgeS005G009082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (661572961898 : Int) * 549755813888 = (330786480949 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G009082P00AtanPositive.lo) = q11EdgeS005G009082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (661572961900 : Int) * 274877906944 = (165393240475 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G009082P00AtanPositive.hi) = q11EdgeS005G009082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G009082P00 : EV := ⟨⟨((174247377631 : Rat) / 1099511627776), ((174247377635 : Rat) / 1099511627776)⟩, ⟨((716485212893 : Rat) / 2199023255552), ((716485212895 : Rat) / 2199023255552)⟩, ⟨((330786480949 : Rat) / 549755813888), ((165393240475 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G009082P00AtU_exact : edge q11EdgeS005G009082P00U q11EdgeS005G009082Y = q11EdgeS005G009082P00 := by
  refine q11Edge082_exact q11EdgeS005G009082P00U q11EdgeS005G009082Y q11EdgeS005G009082P00LogArgument q11EdgeS005G009082P00AtanArgument q11EdgeS005G009082P00LogValue q11EdgeS005G009082P00AtanValue q11EdgeS005G009082P00
    q11EdgeS005G009082P00LogArgument_exact q11EdgeS005G009082P00AtanArgument_exact q11EdgeS005G009082P00LogValue_exact q11EdgeS005G009082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P00U = N3.frac (132237766475321154111) (168657192715339445000) := by simp only [q11EdgeS005G009082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 168657192715339445000 ≤ (132237766475321154111 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G009082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33731438543067889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33731438543067889 ≤ (38517847803750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G009082P00LogValue.lo = N3.frac (716485212893) (1099511627776) := by simp only [q11EdgeS005G009082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G009082P00LogValue.hi = N3.frac (716485212895) (1099511627776) := by simp only [q11EdgeS005G009082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (716485212893 : Int) * (2199023255552 : Int) = (716485212893 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P00LogValue.lo) = N3.frac (716485212893) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (716485212895 : Int) * (2199023255552 : Int) = (716485212895 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P00LogValue.hi) = N3.frac (716485212895) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G009082P00AtanValue.lo = N3.frac (330786480949) (549755813888) := by simp only [q11EdgeS005G009082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G009082P00AtanValue.hi = N3.frac (165393240475) (274877906944) := by simp only [q11EdgeS005G009082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((716485212893 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1482538042659 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P00LogValue.lo) - (1 : Rat)) = N3.frac (-1482538042659) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (132237766475321154111 : Int) * (-1482538042659 : Int) * (370881088997146805152660848640000 : Int) = (-196047519475920553244138831221149 : Int) * 168657192715339445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P00LogValue.lo) - (1 : Rat))) = N3.frac (-196047519475920553244138831221149) (370881088997146805152660848640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1159003403116083766102065152 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38517847803750000 : Int) * (330786480949 : Int) * (1159003403116083766102065152 : Int) = (796323958045726929109921875 : Int) * 33731438543067889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G009082Y * q11EdgeS005G009082P00AtanValue.lo) = N3.frac (796323958045726929109921875) (1159003403116083766102065152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1159003403116083766102065152 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-196047519475920553244138831221149 : Int) * 1159003403116083766102065152 + (796323958045726929109921875 : Int) * 370881088997146805152660848640000) * (370881088997146805152660848640000 : Int) = (58776147098712064071036168778851 : Int) * 370881088997146805152660848640000 * 1159003403116083766102065152 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P00AtanValue.lo)) = N3.frac (58776147098712064071036168778851) (370881088997146805152660848640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((716485212895 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1482538042657 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P00LogValue.hi) - (1 : Rat)) = N3.frac (-1482538042657) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (132237766475321154111 : Int) * (-1482538042657 : Int) * (370881088997146805152660848640000 : Int) = (-196047519475656077711188188912927 : Int) * 168657192715339445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P00LogValue.hi) - (1 : Rat))) = N3.frac (-196047519475656077711188188912927) (370881088997146805152660848640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (579501701558041883051032576 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (38517847803750000 : Int) * (165393240475 : Int) * (579501701558041883051032576 : Int) = (398161979024067147298828125 : Int) * 33731438543067889 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G009082Y * q11EdgeS005G009082P00AtanValue.hi) = N3.frac (398161979024067147298828125) (579501701558041883051032576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (579501701558041883051032576 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-196047519475656077711188188912927 : Int) * 579501701558041883051032576 + (398161979024067147298828125 : Int) * 370881088997146805152660848640000) * (370881088997146805152660848640000 : Int) = (58776147099746896560061811087073 : Int) * 370881088997146805152660848640000 * 579501701558041883051032576 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P00AtanValue.hi)) = N3.frac (58776147099746896560061811087073) (370881088997146805152660848640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (370881088997146805152660848640000 : Nat) := by decide +kernel
  have hInt79 : (174247377631 : Int) * 370881088997146805152660848640000 ≤ (58776147098712064071036168778851 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (58776147098712064071036168778851 : Int) * 1099511627776 < ((174247377631 : Int)+1) * 370881088997146805152660848640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P00AtanValue.lo))) = N3.frac (174247377631) 1099511627776 := root129_rdn_cert (174247377631 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (370881088997146805152660848640000 : Nat) := by decide +kernel
  have hInt83 : ((174247377635 : Int)-1) * 370881088997146805152660848640000 < (58776147099746896560061811087073 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (58776147099746896560061811087073 : Int) * 1099511627776 ≤ (174247377635 : Int) * 370881088997146805152660848640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P00AtanValue.hi))) = N3.frac (174247377635) 1099511627776 := root129_rup_cert (174247377635 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G009082P00.g.lo = N3.frac (174247377631) (1099511627776) := by simp only [q11EdgeS005G009082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (174247377631 : Int) * 1099511627776 = (174247377631 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P00AtanValue.lo))) = q11EdgeS005G009082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G009082P00.g.hi = N3.frac (174247377635) (1099511627776) := by simp only [q11EdgeS005G009082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (174247377635 : Int) * 1099511627776 = (174247377635 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P00AtanValue.hi))) = q11EdgeS005G009082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G009082P00.l.lo = N3.frac (716485212893) (2199023255552) := by simp only [q11EdgeS005G009082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (716485212893 : Int) * 2199023255552 = (716485212893 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P00LogValue.lo) = q11EdgeS005G009082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G009082P00.l.hi = N3.frac (716485212895) (2199023255552) := by simp only [q11EdgeS005G009082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (716485212895 : Int) * 2199023255552 = (716485212895 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P00LogValue.hi) = q11EdgeS005G009082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G009082P00.a.lo = N3.frac (330786480949) (549755813888) := by simp only [q11EdgeS005G009082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (330786480949 : Int) * 549755813888 = (330786480949 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G009082P00AtanValue.lo = q11EdgeS005G009082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G009082P00.a.hi = N3.frac (165393240475) (274877906944) := by simp only [q11EdgeS005G009082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (165393240475 : Int) * 274877906944 = (165393240475 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G009082P00AtanValue.hi = q11EdgeS005G009082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G009082P00_exact : edge (q11EdgeS005G009082X - pinnedEdge 0) q11EdgeS005G009082Y = q11EdgeS005G009082P00 := by
  rw [q11EdgeS005G009082P00U_exact]
  exact q11EdgeS005G009082P00AtU_exact

end Li2Lean.P0.Q11Data
end
