/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G023.Coordinates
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

def q11EdgeS005G023082P07U : Rat := ((-3536450828578846825973 : Rat) / 4026290643490312755625)
def q11EdgeS005G023082P07LogArgument : Rat := ((23654427127660730459438003221727016547396729 : Rat) / 16211016345857636769473372832078580969140625)
def q11EdgeS005G023082P07AtanArgument : Rat := ((-3536450828578846825973 : Rat) / 3338853495543750000000)
theorem q11EdgeS005G023082P07U_exact : q11EdgeS005G023082X - pinnedEdge 7 = q11EdgeS005G023082P07U := by
  have hBridge1 : q11EdgeS005G023082X = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4026290643490312755625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7945009162782040192841 : Int) * 32 - (36 : Int) * 32210325147922502045000) * (4026290643490312755625 : Int) = (-3536450828578846825973 : Int) * 32210325147922502045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082X - pinnedEdge 7) = N3.frac (-3536450828578846825973) (4026290643490312755625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G023082P07U = N3.frac (-3536450828578846825973) (4026290643490312755625) := by simp only [q11EdgeS005G023082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4026290643490312755625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4026290643490312755625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-3536450828578846825973 : Int) * 4026290643490312755625 = (-3536450828578846825973 : Int) * 4026290643490312755625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G023082X - pinnedEdge 7) = q11EdgeS005G023082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G023082P07LogArgument_exact : q11EdgeS005G023082P07U ^ 2 + q11EdgeS005G023082Y ^ 2 = q11EdgeS005G023082P07LogArgument := by
  have hBridge1 : q11EdgeS005G023082P07U = N3.frac (-3536450828578846825973) (4026290643490312755625) := by simp only [q11EdgeS005G023082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4026290643490312755625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4026290643490312755625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (16211016345857636769473372832078580969140625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3536450828578846825973 : Int) * (-3536450828578846825973 : Int) * (16211016345857636769473372832078580969140625 : Int) = (12506484462956012258329839159227016547396729 : Int) * 4026290643490312755625 * 4026290643490312755625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P07U * q11EdgeS005G023082P07U) = N3.frac (12506484462956012258329839159227016547396729) (16211016345857636769473372832078580969140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P07U ^ 2) = (q11EdgeS005G023082P07U * q11EdgeS005G023082P07U) := pow_two q11EdgeS005G023082P07U
  have hBridge8 : (q11EdgeS005G023082P07U ^ 2) = N3.frac (12506484462956012258329839159227016547396729) (16211016345857636769473372832078580969140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (41500201845395550129851834450121167281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5342165592870000000 : Int) * (5342165592870000000 : Int) * (41500201845395550129851834450121167281 : Int) = (28538733221644078594836900000000000000 : Int) * 6442065029584500409 * 6442065029584500409 := by decide +kernel
  have hBridge14 : (q11EdgeS005G023082Y * q11EdgeS005G023082Y) = N3.frac (28538733221644078594836900000000000000) (41500201845395550129851834450121167281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G023082Y ^ 2) = (q11EdgeS005G023082Y * q11EdgeS005G023082Y) := pow_two q11EdgeS005G023082Y
  have hBridge16 : (q11EdgeS005G023082Y ^ 2) = N3.frac (28538733221644078594836900000000000000) (41500201845395550129851834450121167281) := hBridge15.trans hBridge14
  have hInt17 : (16211016345857636769473372832078580969140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41500201845395550129851834450121167281 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (16211016345857636769473372832078580969140625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((12506484462956012258329839159227016547396729 : Int) * 41500201845395550129851834450121167281 + (28538733221644078594836900000000000000 : Int) * 16211016345857636769473372832078580969140625) * (16211016345857636769473372832078580969140625 : Int) = (23654427127660730459438003221727016547396729 : Int) * 16211016345857636769473372832078580969140625 * 41500201845395550129851834450121167281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G023082P07U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = N3.frac (23654427127660730459438003221727016547396729) (16211016345857636769473372832078580969140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082P07LogArgument = N3.frac (23654427127660730459438003221727016547396729) (16211016345857636769473372832078580969140625) := by simp only [q11EdgeS005G023082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (16211016345857636769473372832078580969140625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (16211016345857636769473372832078580969140625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23654427127660730459438003221727016547396729 : Int) * 16211016345857636769473372832078580969140625 = (23654427127660730459438003221727016547396729 : Int) * 16211016345857636769473372832078580969140625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G023082P07U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = q11EdgeS005G023082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G023082P07AtanArgument_exact : q11EdgeS005G023082P07U / q11EdgeS005G023082Y = q11EdgeS005G023082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G023082P07U = N3.frac (-3536450828578846825973) (4026290643490312755625) := by simp only [q11EdgeS005G023082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4026290643490312755625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3338853495543750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5342165592870000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3536450828578846825973 : Int) * 6442065029584500409 * (3338853495543750000000 : Int) = (-3536450828578846825973 : Int) * 4026290643490312755625 * (5342165592870000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P07U / q11EdgeS005G023082Y) = N3.frac (-3536450828578846825973) (3338853495543750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G023082P07AtanArgument = N3.frac (-3536450828578846825973) (3338853495543750000000) := by simp only [q11EdgeS005G023082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3338853495543750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3338853495543750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3536450828578846825973 : Int) * 3338853495543750000000 = (-3536450828578846825973 : Int) * 3338853495543750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082P07U / q11EdgeS005G023082Y) = q11EdgeS005G023082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G023082P07LogK : Int := 1
def q11EdgeS005G023082P07LogDown : Rat := ((802180354407 : Rat) / 1099511627776)
def q11EdgeS005G023082P07LogUp : Rat := ((100272544301 : Rat) / 137438953472)
def q11EdgeS005G023082P07LogY : Rat := ((-297331273369 : Rat) / 1901691982183)
theorem q11EdgeS005G023082P07LogK_exact : logRed q11EdgeS005G023082P07LogArgument = q11EdgeS005G023082P07LogK := by
  have hBridge1 : q11EdgeS005G023082P07LogArgument = N3.frac (23654427127660730459438003221727016547396729) (16211016345857636769473372832078580969140625) := by simp only [q11EdgeS005G023082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16211016345857636769473372832078580969140625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-3959555069966650078704634783069147092126006 : Int) * 23654427127660730459438003221727016547396729 + (5777614731997891549443397915473671362168471 : Int) * 16211016345857636769473372832078580969140625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G023082P07LogArgument.num = (23654427127660730459438003221727016547396729 : Int) ∧ q11EdgeS005G023082P07LogArgument.den = (16211016345857636769473372832078580969140625 : Nat) := N3.canonical hInt2 (-3959555069966650078704634783069147092126006) (5777614731997891549443397915473671362168471) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23654427127660730459438003221727016547396729 := by decide +kernel
  have hInt6 : (23654427127660730459438003221727016547396729 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 23654427127660730459438003221727016547396729 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 16211016345857636769473372832078580969140625 := by decide +kernel
  have hInt9 : (16211016345857636769473372832078580969140625 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 16211016345857636769473372832078580969140625 = 143 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (16211016345857636769473372832078580969140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (32422032691715273538946745664157161938281250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23654427127660730459438003221727016547396729 : Int) * 1 * (32422032691715273538946745664157161938281250 : Int) = (23654427127660730459438003221727016547396729 : Int) * 16211016345857636769473372832078580969140625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P07LogArgument / pow2z (1 : Int)) = N3.frac (23654427127660730459438003221727016547396729) (32422032691715273538946745664157161938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (32422032691715273538946745664157161938281250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (23654427127660730459438003221727016547396729 : Int) * 3 ≤ (4 : Int) * 32422032691715273538946745664157161938281250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G023082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (32422032691715273538946745664157161938281250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 32422032691715273538946745664157161938281250 ≤ (23654427127660730459438003221727016547396729 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G023082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 143 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G023082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G023082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23654427127660730459438003221727016547396729 : Int) - (Nat.log2 16211016345857636769473372832078580969140625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G023082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G023082P07LogDown_exact : rdn (q11EdgeS005G023082P07LogArgument / pow2z q11EdgeS005G023082P07LogK) = q11EdgeS005G023082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G023082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G023082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P07LogArgument = N3.frac (23654427127660730459438003221727016547396729) (16211016345857636769473372832078580969140625) := by simp only [q11EdgeS005G023082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (16211016345857636769473372832078580969140625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (32422032691715273538946745664157161938281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23654427127660730459438003221727016547396729 : Int) * 1 * (32422032691715273538946745664157161938281250 : Int) = (23654427127660730459438003221727016547396729 : Int) * 16211016345857636769473372832078580969140625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P07LogArgument / pow2z q11EdgeS005G023082P07LogK) = N3.frac (23654427127660730459438003221727016547396729) (32422032691715273538946745664157161938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (32422032691715273538946745664157161938281250 : Nat) := by decide +kernel
  have hInt17 : (802180354407 : Int) * 32422032691715273538946745664157161938281250 ≤ (23654427127660730459438003221727016547396729 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (23654427127660730459438003221727016547396729 : Int) * 1099511627776 < ((802180354407 : Int)+1) * 32422032691715273538946745664157161938281250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G023082P07LogArgument / pow2z q11EdgeS005G023082P07LogK)) = N3.frac (802180354407) 1099511627776 := root129_rdn_cert (802180354407 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082P07LogDown = N3.frac (802180354407) (1099511627776) := by simp only [q11EdgeS005G023082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (802180354407 : Int) * 1099511627776 = (802180354407 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G023082P07LogArgument / pow2z q11EdgeS005G023082P07LogK)) = q11EdgeS005G023082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082P07LogUp_exact : rup (q11EdgeS005G023082P07LogArgument / pow2z q11EdgeS005G023082P07LogK) = q11EdgeS005G023082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G023082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G023082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P07LogArgument = N3.frac (23654427127660730459438003221727016547396729) (16211016345857636769473372832078580969140625) := by simp only [q11EdgeS005G023082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (16211016345857636769473372832078580969140625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (32422032691715273538946745664157161938281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23654427127660730459438003221727016547396729 : Int) * 1 * (32422032691715273538946745664157161938281250 : Int) = (23654427127660730459438003221727016547396729 : Int) * 16211016345857636769473372832078580969140625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P07LogArgument / pow2z q11EdgeS005G023082P07LogK) = N3.frac (23654427127660730459438003221727016547396729) (32422032691715273538946745664157161938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (32422032691715273538946745664157161938281250 : Nat) := by decide +kernel
  have hInt17 : ((802180354408 : Int)-1) * 32422032691715273538946745664157161938281250 < (23654427127660730459438003221727016547396729 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (23654427127660730459438003221727016547396729 : Int) * 1099511627776 ≤ (802180354408 : Int) * 32422032691715273538946745664157161938281250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G023082P07LogArgument / pow2z q11EdgeS005G023082P07LogK)) = N3.frac (802180354408) 1099511627776 := root129_rup_cert (802180354408 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082P07LogUp = N3.frac (100272544301) (137438953472) := by simp only [q11EdgeS005G023082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (802180354408 : Int) * 137438953472 = (100272544301 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G023082P07LogArgument / pow2z q11EdgeS005G023082P07LogK)) = q11EdgeS005G023082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082P07LogY_exact : logCoordinate q11EdgeS005G023082P07LogDown = q11EdgeS005G023082P07LogY := by
  have hBridge1 : q11EdgeS005G023082P07LogDown = N3.frac (802180354407) (1099511627776) := by simp only [q11EdgeS005G023082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((802180354407 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-297331273369 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082P07LogDown - (1 : Rat)) = N3.frac (-297331273369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((802180354407 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1901691982183 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082P07LogDown + (1 : Rat)) = N3.frac (1901691982183) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-297331273369 : Int) * 1099511627776 * (1901691982183 : Int) = (-297331273369 : Int) * 1099511627776 * (1901691982183 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G023082P07LogDown - (1 : Rat)) / (q11EdgeS005G023082P07LogDown + (1 : Rat))) = N3.frac (-297331273369) (1901691982183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G023082P07LogDown = ((q11EdgeS005G023082P07LogDown - (1 : Rat)) / (q11EdgeS005G023082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G023082P07LogDown = N3.frac (-297331273369) (1901691982183) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G023082P07LogY = N3.frac (-297331273369) (1901691982183) := by simp only [q11EdgeS005G023082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-297331273369 : Int) * 1901691982183 = (-297331273369 : Int) * 1901691982183 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G023082P07LogDown = q11EdgeS005G023082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G023082P07LogH0 : Rat := ((308733585476546589015193688814786638409567197023555325749427366994942011796039763367468327556999527849757222037258631017758196 : Rat) / 306201245845046379074058468406179367138737555271372408873096953553203413377443656360253981668863447738819568680650377182392255)
def q11EdgeS005G023082P07LogH1 : Rat := ((28644468627013400229100644350090497785749317206409675733833105910222662301888689764634364864101918981 : Rat) / 84669423451687390554973273975029147493490330104374985606197324396546775523376480998565631700867957295)
def q11EdgeS005G023082P07LogH2 : Rat := ((4765830590325610223116091352945471565798784696960819543092291159852531812256 : Rat) / 23412417045713097683519719665771974390669141073370163702006637505488605258655)
def q11EdgeS005G023082P07LogH3 : Rat := ((188555728216583053249153119807497784471183986373305 : Rat) / 1294779743563904514094055657345082554660419742462979)
def q11EdgeS005G023082P07LogH4 : Rat := ((40576409321199262561391828 : Rat) / 358026807114811651355103411)
def q11EdgeS005G023082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082P07LogP1 : Rat := ((88405886123231008610161 : Rat) / 3616432395099107589445489)
def q11EdgeS005G023082P07LogP2 : Rat := ((7815600701233689012895705098369574516872445921 : Rat) / 13078583268322267819131875326718005602630502449121)
def q11EdgeS005G023082P07LogP3 : Rat := ((690945105577909927540819314899191050547408673404673481059726843603281 : Rat) / 47297812213561813502060039728832271496301295097717502428296237384825465169)
def q11EdgeS005G023082P07LogP4 : Rat := ((61083614321124531427061952168161210126045034318166228838447499081859512330740660357069538241 : Rat) / 171049340306439172838329846414200297966647131523989869911509746255650051562376729290031579193672641)
def q11EdgeS005G023082P07LogP5 : Rat := ((5400151051668698119490507157392100836223022162007640119881683296743155536359639821283891757430857713662883450666801 : Rat) / 618588375444538139543552461426624984118661727820954361359791825360006895712007386586371680139118076240039532688182580166449)
def q11EdgeS005G023082P07LogP6 : Rat := ((477405138922069096464447470988334280550727742776848535728502648086983956209229108911963699258260088341798281735957906429132788507713964961 : Rat) / 2237083040189357056407642929902353404277214741610021703539034912586744341917441744275438611964297413764002072630168992604142091405176748537232198561)
theorem q11EdgeS005G023082P07LogH6_exact : hsum (q11EdgeS005G023082P07LogY ^ 2) 6 0 = q11EdgeS005G023082P07LogH6 := by
  have hBridge1 : q11EdgeS005G023082P07LogY = N3.frac (-297331273369) (1901691982183) := by simp only [q11EdgeS005G023082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-297331273369 : Int) * (-297331273369 : Int) * (3616432395099107589445489 : Int) = (88405886123231008610161 : Int) * 1901691982183 * 1901691982183 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) = N3.frac (88405886123231008610161) (3616432395099107589445489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P07LogY ^ 2) = (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) := pow_two q11EdgeS005G023082P07LogY
  have hBridge8 : (q11EdgeS005G023082P07LogY ^ 2) = N3.frac (88405886123231008610161) (3616432395099107589445489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G023082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G023082P07LogH5_exact : hsum (q11EdgeS005G023082P07LogY ^ 2) 5 1 = q11EdgeS005G023082P07LogH5 := by
  have hBridge1 : q11EdgeS005G023082P07LogY = N3.frac (-297331273369) (1901691982183) := by simp only [q11EdgeS005G023082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-297331273369 : Int) * (-297331273369 : Int) * (3616432395099107589445489 : Int) = (88405886123231008610161 : Int) * 1901691982183 * 1901691982183 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) = N3.frac (88405886123231008610161) (3616432395099107589445489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P07LogY ^ 2) = (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) := pow_two q11EdgeS005G023082P07LogY
  have hBridge8 : (q11EdgeS005G023082P07LogY ^ 2) = N3.frac (88405886123231008610161) (3616432395099107589445489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88405886123231008610161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3616432395099107589445489 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P07LogY ^ 2) * q11EdgeS005G023082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082P07LogY ^ 2) * q11EdgeS005G023082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082P07LogY ^ 2) * q11EdgeS005G023082P07LogH6)) = q11EdgeS005G023082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P07LogY ^ 2) 5 0 q11EdgeS005G023082P07LogH6 q11EdgeS005G023082P07LogH5 q11EdgeS005G023082P07LogH6_exact hBridge32
theorem q11EdgeS005G023082P07LogH4_exact : hsum (q11EdgeS005G023082P07LogY ^ 2) 4 2 = q11EdgeS005G023082P07LogH4 := by
  have hBridge1 : q11EdgeS005G023082P07LogY = N3.frac (-297331273369) (1901691982183) := by simp only [q11EdgeS005G023082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-297331273369 : Int) * (-297331273369 : Int) * (3616432395099107589445489 : Int) = (88405886123231008610161 : Int) * 1901691982183 * 1901691982183 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) = N3.frac (88405886123231008610161) (3616432395099107589445489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P07LogY ^ 2) = (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) := pow_two q11EdgeS005G023082P07LogY
  have hBridge8 : (q11EdgeS005G023082P07LogY ^ 2) = N3.frac (88405886123231008610161) (3616432395099107589445489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P07LogH4 = N3.frac (40576409321199262561391828) (358026807114811651355103411) := by simp only [q11EdgeS005G023082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39780756346090183483900379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88405886123231008610161 : Int) * (1 : Int) * (39780756346090183483900379 : Int) = (88405886123231008610161 : Int) * 3616432395099107589445489 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P07LogY ^ 2) * q11EdgeS005G023082P07LogH5) = N3.frac (88405886123231008610161) (39780756346090183483900379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39780756346090183483900379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (358026807114811651355103411 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39780756346090183483900379 + (88405886123231008610161 : Int) * 9) * (358026807114811651355103411 : Int) = (40576409321199262561391828 : Int) * 9 * 39780756346090183483900379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082P07LogY ^ 2) * q11EdgeS005G023082P07LogH5)) = N3.frac (40576409321199262561391828) (358026807114811651355103411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (358026807114811651355103411 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (358026807114811651355103411 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40576409321199262561391828 : Int) * 358026807114811651355103411 = (40576409321199262561391828 : Int) * 358026807114811651355103411 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082P07LogY ^ 2) * q11EdgeS005G023082P07LogH5)) = q11EdgeS005G023082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P07LogY ^ 2) 4 1 q11EdgeS005G023082P07LogH5 q11EdgeS005G023082P07LogH4 q11EdgeS005G023082P07LogH5_exact hBridge32
theorem q11EdgeS005G023082P07LogH3_exact : hsum (q11EdgeS005G023082P07LogY ^ 2) 3 3 = q11EdgeS005G023082P07LogH3 := by
  have hBridge1 : q11EdgeS005G023082P07LogY = N3.frac (-297331273369) (1901691982183) := by simp only [q11EdgeS005G023082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-297331273369 : Int) * (-297331273369 : Int) * (3616432395099107589445489 : Int) = (88405886123231008610161 : Int) * 1901691982183 * 1901691982183 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) = N3.frac (88405886123231008610161) (3616432395099107589445489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P07LogY ^ 2) = (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) := pow_two q11EdgeS005G023082P07LogY
  have hBridge8 : (q11EdgeS005G023082P07LogY ^ 2) = N3.frac (88405886123231008610161) (3616432395099107589445489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P07LogH3 = N3.frac (188555728216583053249153119807497784471183986373305) (1294779743563904514094055657345082554660419742462979) := by simp only [q11EdgeS005G023082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P07LogH4 = N3.frac (40576409321199262561391828) (358026807114811651355103411) := by simp only [q11EdgeS005G023082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (358026807114811651355103411 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1294779743563904514094055657345082554660419742462979 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88405886123231008610161 : Int) * (40576409321199262561391828 : Int) * (1294779743563904514094055657345082554660419742462979 : Int) = (3587193421739551235716597329628848091124023164308 : Int) * 3616432395099107589445489 * 358026807114811651355103411 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P07LogY ^ 2) * q11EdgeS005G023082P07LogH4) = N3.frac (3587193421739551235716597329628848091124023164308) (1294779743563904514094055657345082554660419742462979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1294779743563904514094055657345082554660419742462979 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1294779743563904514094055657345082554660419742462979 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1294779743563904514094055657345082554660419742462979 + (3587193421739551235716597329628848091124023164308 : Int) * 7) * (1294779743563904514094055657345082554660419742462979 : Int) = (188555728216583053249153119807497784471183986373305 : Int) * 7 * 1294779743563904514094055657345082554660419742462979 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082P07LogY ^ 2) * q11EdgeS005G023082P07LogH4)) = N3.frac (188555728216583053249153119807497784471183986373305) (1294779743563904514094055657345082554660419742462979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1294779743563904514094055657345082554660419742462979 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1294779743563904514094055657345082554660419742462979 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (188555728216583053249153119807497784471183986373305 : Int) * 1294779743563904514094055657345082554660419742462979 = (188555728216583053249153119807497784471183986373305 : Int) * 1294779743563904514094055657345082554660419742462979 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082P07LogY ^ 2) * q11EdgeS005G023082P07LogH4)) = q11EdgeS005G023082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P07LogY ^ 2) 3 2 q11EdgeS005G023082P07LogH4 q11EdgeS005G023082P07LogH3 q11EdgeS005G023082P07LogH4_exact hBridge32
theorem q11EdgeS005G023082P07LogH2_exact : hsum (q11EdgeS005G023082P07LogY ^ 2) 2 4 = q11EdgeS005G023082P07LogH2 := by
  have hBridge1 : q11EdgeS005G023082P07LogY = N3.frac (-297331273369) (1901691982183) := by simp only [q11EdgeS005G023082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-297331273369 : Int) * (-297331273369 : Int) * (3616432395099107589445489 : Int) = (88405886123231008610161 : Int) * 1901691982183 * 1901691982183 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) = N3.frac (88405886123231008610161) (3616432395099107589445489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P07LogY ^ 2) = (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) := pow_two q11EdgeS005G023082P07LogY
  have hBridge8 : (q11EdgeS005G023082P07LogY ^ 2) = N3.frac (88405886123231008610161) (3616432395099107589445489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P07LogH2 = N3.frac (4765830590325610223116091352945471565798784696960819543092291159852531812256) (23412417045713097683519719665771974390669141073370163702006637505488605258655) := by simp only [q11EdgeS005G023082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P07LogH3 = N3.frac (188555728216583053249153119807497784471183986373305) (1294779743563904514094055657345082554660419742462979) := by simp only [q11EdgeS005G023082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1294779743563904514094055657345082554660419742462979 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4682483409142619536703943933154394878133828214674032740401327501097721051731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88405886123231008610161 : Int) * (188555728216583053249153119807497784471183986373305 : Int) * (4682483409142619536703943933154394878133828214674032740401327501097721051731 : Int) = (16669436236598137282429483958215337532991296457357360538192731750962152105 : Int) * 3616432395099107589445489 * 1294779743563904514094055657345082554660419742462979 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P07LogY ^ 2) * q11EdgeS005G023082P07LogH3) = N3.frac (16669436236598137282429483958215337532991296457357360538192731750962152105) (4682483409142619536703943933154394878133828214674032740401327501097721051731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4682483409142619536703943933154394878133828214674032740401327501097721051731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23412417045713097683519719665771974390669141073370163702006637505488605258655 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4682483409142619536703943933154394878133828214674032740401327501097721051731 + (16669436236598137282429483958215337532991296457357360538192731750962152105 : Int) * 5) * (23412417045713097683519719665771974390669141073370163702006637505488605258655 : Int) = (4765830590325610223116091352945471565798784696960819543092291159852531812256 : Int) * 5 * 4682483409142619536703943933154394878133828214674032740401327501097721051731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082P07LogY ^ 2) * q11EdgeS005G023082P07LogH3)) = N3.frac (4765830590325610223116091352945471565798784696960819543092291159852531812256) (23412417045713097683519719665771974390669141073370163702006637505488605258655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23412417045713097683519719665771974390669141073370163702006637505488605258655 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23412417045713097683519719665771974390669141073370163702006637505488605258655 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4765830590325610223116091352945471565798784696960819543092291159852531812256 : Int) * 23412417045713097683519719665771974390669141073370163702006637505488605258655 = (4765830590325610223116091352945471565798784696960819543092291159852531812256 : Int) * 23412417045713097683519719665771974390669141073370163702006637505488605258655 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082P07LogY ^ 2) * q11EdgeS005G023082P07LogH3)) = q11EdgeS005G023082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P07LogY ^ 2) 2 3 q11EdgeS005G023082P07LogH3 q11EdgeS005G023082P07LogH2 q11EdgeS005G023082P07LogH3_exact hBridge32
theorem q11EdgeS005G023082P07LogH1_exact : hsum (q11EdgeS005G023082P07LogY ^ 2) 1 5 = q11EdgeS005G023082P07LogH1 := by
  have hBridge1 : q11EdgeS005G023082P07LogY = N3.frac (-297331273369) (1901691982183) := by simp only [q11EdgeS005G023082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-297331273369 : Int) * (-297331273369 : Int) * (3616432395099107589445489 : Int) = (88405886123231008610161 : Int) * 1901691982183 * 1901691982183 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) = N3.frac (88405886123231008610161) (3616432395099107589445489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P07LogY ^ 2) = (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) := pow_two q11EdgeS005G023082P07LogY
  have hBridge8 : (q11EdgeS005G023082P07LogY ^ 2) = N3.frac (88405886123231008610161) (3616432395099107589445489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P07LogH1 = N3.frac (28644468627013400229100644350090497785749317206409675733833105910222662301888689764634364864101918981) (84669423451687390554973273975029147493490330104374985606197324396546775523376480998565631700867957295) := by simp only [q11EdgeS005G023082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P07LogH2 = N3.frac (4765830590325610223116091352945471565798784696960819543092291159852531812256) (23412417045713097683519719665771974390669141073370163702006637505488605258655) := by simp only [q11EdgeS005G023082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23412417045713097683519719665771974390669141073370163702006637505488605258655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84669423451687390554973273975029147493490330104374985606197324396546775523376480998565631700867957295 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88405886123231008610161 : Int) * (4765830590325610223116091352945471565798784696960819543092291159852531812256 : Int) * (84669423451687390554973273975029147493490330104374985606197324396546775523376480998565631700867957295 : Int) = (421327476450936710776219691747448621252540504951347198433997778040403794096529431779154297145933216 : Int) * 3616432395099107589445489 * 23412417045713097683519719665771974390669141073370163702006637505488605258655 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P07LogY ^ 2) * q11EdgeS005G023082P07LogH2) = N3.frac (421327476450936710776219691747448621252540504951347198433997778040403794096529431779154297145933216) (84669423451687390554973273975029147493490330104374985606197324396546775523376480998565631700867957295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (84669423451687390554973273975029147493490330104374985606197324396546775523376480998565631700867957295 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (84669423451687390554973273975029147493490330104374985606197324396546775523376480998565631700867957295 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 84669423451687390554973273975029147493490330104374985606197324396546775523376480998565631700867957295 + (421327476450936710776219691747448621252540504951347198433997778040403794096529431779154297145933216 : Int) * 3) * (84669423451687390554973273975029147493490330104374985606197324396546775523376480998565631700867957295 : Int) = (28644468627013400229100644350090497785749317206409675733833105910222662301888689764634364864101918981 : Int) * 3 * 84669423451687390554973273975029147493490330104374985606197324396546775523376480998565631700867957295 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082P07LogY ^ 2) * q11EdgeS005G023082P07LogH2)) = N3.frac (28644468627013400229100644350090497785749317206409675733833105910222662301888689764634364864101918981) (84669423451687390554973273975029147493490330104374985606197324396546775523376480998565631700867957295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84669423451687390554973273975029147493490330104374985606197324396546775523376480998565631700867957295 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (84669423451687390554973273975029147493490330104374985606197324396546775523376480998565631700867957295 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (28644468627013400229100644350090497785749317206409675733833105910222662301888689764634364864101918981 : Int) * 84669423451687390554973273975029147493490330104374985606197324396546775523376480998565631700867957295 = (28644468627013400229100644350090497785749317206409675733833105910222662301888689764634364864101918981 : Int) * 84669423451687390554973273975029147493490330104374985606197324396546775523376480998565631700867957295 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082P07LogY ^ 2) * q11EdgeS005G023082P07LogH2)) = q11EdgeS005G023082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P07LogY ^ 2) 1 4 q11EdgeS005G023082P07LogH2 q11EdgeS005G023082P07LogH1 q11EdgeS005G023082P07LogH2_exact hBridge32
theorem q11EdgeS005G023082P07LogH0_exact : hsum (q11EdgeS005G023082P07LogY ^ 2) 0 6 = q11EdgeS005G023082P07LogH0 := by
  have hBridge1 : q11EdgeS005G023082P07LogY = N3.frac (-297331273369) (1901691982183) := by simp only [q11EdgeS005G023082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-297331273369 : Int) * (-297331273369 : Int) * (3616432395099107589445489 : Int) = (88405886123231008610161 : Int) * 1901691982183 * 1901691982183 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) = N3.frac (88405886123231008610161) (3616432395099107589445489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P07LogY ^ 2) = (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) := pow_two q11EdgeS005G023082P07LogY
  have hBridge8 : (q11EdgeS005G023082P07LogY ^ 2) = N3.frac (88405886123231008610161) (3616432395099107589445489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P07LogH0 = N3.frac (308733585476546589015193688814786638409567197023555325749427366994942011796039763367468327556999527849757222037258631017758196) (306201245845046379074058468406179367138737555271372408873096953553203413377443656360253981668863447738819568680650377182392255) := by simp only [q11EdgeS005G023082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P07LogH1 = N3.frac (28644468627013400229100644350090497785749317206409675733833105910222662301888689764634364864101918981) (84669423451687390554973273975029147493490330104374985606197324396546775523376480998565631700867957295) := by simp only [q11EdgeS005G023082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (84669423451687390554973273975029147493490330104374985606197324396546775523376480998565631700867957295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (306201245845046379074058468406179367138737555271372408873096953553203413377443656360253981668863447738819568680650377182392255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88405886123231008610161 : Int) * (28644468627013400229100644350090497785749317206409675733833105910222662301888689764634364864101918981 : Int) * (306201245845046379074058468406179367138737555271372408873096953553203413377443656360253981668863447738819568680650377182392255 : Int) = (2532339631500209941135220408607271270829641752182916876330413441738598418596107007214345888136080110937653356608253835365941 : Int) * 3616432395099107589445489 * 84669423451687390554973273975029147493490330104374985606197324396546775523376480998565631700867957295 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P07LogY ^ 2) * q11EdgeS005G023082P07LogH1) = N3.frac (2532339631500209941135220408607271270829641752182916876330413441738598418596107007214345888136080110937653356608253835365941) (306201245845046379074058468406179367138737555271372408873096953553203413377443656360253981668863447738819568680650377182392255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (306201245845046379074058468406179367138737555271372408873096953553203413377443656360253981668863447738819568680650377182392255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (306201245845046379074058468406179367138737555271372408873096953553203413377443656360253981668863447738819568680650377182392255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 306201245845046379074058468406179367138737555271372408873096953553203413377443656360253981668863447738819568680650377182392255 + (2532339631500209941135220408607271270829641752182916876330413441738598418596107007214345888136080110937653356608253835365941 : Int) * 1) * (306201245845046379074058468406179367138737555271372408873096953553203413377443656360253981668863447738819568680650377182392255 : Int) = (308733585476546589015193688814786638409567197023555325749427366994942011796039763367468327556999527849757222037258631017758196 : Int) * 1 * 306201245845046379074058468406179367138737555271372408873096953553203413377443656360253981668863447738819568680650377182392255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082P07LogY ^ 2) * q11EdgeS005G023082P07LogH1)) = N3.frac (308733585476546589015193688814786638409567197023555325749427366994942011796039763367468327556999527849757222037258631017758196) (306201245845046379074058468406179367138737555271372408873096953553203413377443656360253981668863447738819568680650377182392255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (306201245845046379074058468406179367138737555271372408873096953553203413377443656360253981668863447738819568680650377182392255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (306201245845046379074058468406179367138737555271372408873096953553203413377443656360253981668863447738819568680650377182392255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (308733585476546589015193688814786638409567197023555325749427366994942011796039763367468327556999527849757222037258631017758196 : Int) * 306201245845046379074058468406179367138737555271372408873096953553203413377443656360253981668863447738819568680650377182392255 = (308733585476546589015193688814786638409567197023555325749427366994942011796039763367468327556999527849757222037258631017758196 : Int) * 306201245845046379074058468406179367138737555271372408873096953553203413377443656360253981668863447738819568680650377182392255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082P07LogY ^ 2) * q11EdgeS005G023082P07LogH1)) = q11EdgeS005G023082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P07LogY ^ 2) 0 5 q11EdgeS005G023082P07LogH1 q11EdgeS005G023082P07LogH0 q11EdgeS005G023082P07LogH1_exact hBridge32
theorem q11EdgeS005G023082P07LogP0_exact : (q11EdgeS005G023082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G023082P07LogP0 := by
  have hBridge1 : q11EdgeS005G023082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G023082P07LogP1_exact : (q11EdgeS005G023082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G023082P07LogP1 := by
  have hBridge1 : q11EdgeS005G023082P07LogP1 = N3.frac (88405886123231008610161) (3616432395099107589445489) := by simp only [q11EdgeS005G023082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P07LogY = N3.frac (-297331273369) (1901691982183) := by simp only [q11EdgeS005G023082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-297331273369 : Int) * (-297331273369 : Int) * (3616432395099107589445489 : Int) = (88405886123231008610161 : Int) * 1901691982183 * 1901691982183 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) = N3.frac (88405886123231008610161) (3616432395099107589445489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P07LogY ^ 2) = (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) := pow_two q11EdgeS005G023082P07LogY
  have hBridge10 : (q11EdgeS005G023082P07LogY ^ 2) = N3.frac (88405886123231008610161) (3616432395099107589445489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (88405886123231008610161 : Int) * (3616432395099107589445489 : Int) = (88405886123231008610161 : Int) * 1 * 3616432395099107589445489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P07LogP0 * (q11EdgeS005G023082P07LogY ^ 2)) = N3.frac (88405886123231008610161) (3616432395099107589445489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (88405886123231008610161 : Int) * 3616432395099107589445489 = (88405886123231008610161 : Int) * 3616432395099107589445489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P07LogP0 * (q11EdgeS005G023082P07LogY ^ 2)) = q11EdgeS005G023082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P07LogY ^ 2) 0 q11EdgeS005G023082P07LogP0 q11EdgeS005G023082P07LogP1 q11EdgeS005G023082P07LogP0_exact hBridge19
theorem q11EdgeS005G023082P07LogP2_exact : (q11EdgeS005G023082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G023082P07LogP2 := by
  have hBridge1 : q11EdgeS005G023082P07LogP2 = N3.frac (7815600701233689012895705098369574516872445921) (13078583268322267819131875326718005602630502449121) := by simp only [q11EdgeS005G023082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P07LogP1 = N3.frac (88405886123231008610161) (3616432395099107589445489) := by simp only [q11EdgeS005G023082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P07LogY = N3.frac (-297331273369) (1901691982183) := by simp only [q11EdgeS005G023082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-297331273369 : Int) * (-297331273369 : Int) * (3616432395099107589445489 : Int) = (88405886123231008610161 : Int) * 1901691982183 * 1901691982183 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) = N3.frac (88405886123231008610161) (3616432395099107589445489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P07LogY ^ 2) = (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) := pow_two q11EdgeS005G023082P07LogY
  have hBridge10 : (q11EdgeS005G023082P07LogY ^ 2) = N3.frac (88405886123231008610161) (3616432395099107589445489) := hBridge9.trans hBridge8
  have hInt11 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13078583268322267819131875326718005602630502449121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (88405886123231008610161 : Int) * (88405886123231008610161 : Int) * (13078583268322267819131875326718005602630502449121 : Int) = (7815600701233689012895705098369574516872445921 : Int) * 3616432395099107589445489 * 3616432395099107589445489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P07LogP1 * (q11EdgeS005G023082P07LogY ^ 2)) = N3.frac (7815600701233689012895705098369574516872445921) (13078583268322267819131875326718005602630502449121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13078583268322267819131875326718005602630502449121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13078583268322267819131875326718005602630502449121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7815600701233689012895705098369574516872445921 : Int) * 13078583268322267819131875326718005602630502449121 = (7815600701233689012895705098369574516872445921 : Int) * 13078583268322267819131875326718005602630502449121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P07LogP1 * (q11EdgeS005G023082P07LogY ^ 2)) = q11EdgeS005G023082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P07LogY ^ 2) 1 q11EdgeS005G023082P07LogP1 q11EdgeS005G023082P07LogP2 q11EdgeS005G023082P07LogP1_exact hBridge19
theorem q11EdgeS005G023082P07LogP3_exact : (q11EdgeS005G023082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G023082P07LogP3 := by
  have hBridge1 : q11EdgeS005G023082P07LogP3 = N3.frac (690945105577909927540819314899191050547408673404673481059726843603281) (47297812213561813502060039728832271496301295097717502428296237384825465169) := by simp only [q11EdgeS005G023082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P07LogP2 = N3.frac (7815600701233689012895705098369574516872445921) (13078583268322267819131875326718005602630502449121) := by simp only [q11EdgeS005G023082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P07LogY = N3.frac (-297331273369) (1901691982183) := by simp only [q11EdgeS005G023082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-297331273369 : Int) * (-297331273369 : Int) * (3616432395099107589445489 : Int) = (88405886123231008610161 : Int) * 1901691982183 * 1901691982183 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) = N3.frac (88405886123231008610161) (3616432395099107589445489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P07LogY ^ 2) = (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) := pow_two q11EdgeS005G023082P07LogY
  have hBridge10 : (q11EdgeS005G023082P07LogY ^ 2) = N3.frac (88405886123231008610161) (3616432395099107589445489) := hBridge9.trans hBridge8
  have hInt11 : (13078583268322267819131875326718005602630502449121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (47297812213561813502060039728832271496301295097717502428296237384825465169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7815600701233689012895705098369574516872445921 : Int) * (88405886123231008610161 : Int) * (47297812213561813502060039728832271496301295097717502428296237384825465169 : Int) = (690945105577909927540819314899191050547408673404673481059726843603281 : Int) * 13078583268322267819131875326718005602630502449121 * 3616432395099107589445489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P07LogP2 * (q11EdgeS005G023082P07LogY ^ 2)) = N3.frac (690945105577909927540819314899191050547408673404673481059726843603281) (47297812213561813502060039728832271496301295097717502428296237384825465169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47297812213561813502060039728832271496301295097717502428296237384825465169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (47297812213561813502060039728832271496301295097717502428296237384825465169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (690945105577909927540819314899191050547408673404673481059726843603281 : Int) * 47297812213561813502060039728832271496301295097717502428296237384825465169 = (690945105577909927540819314899191050547408673404673481059726843603281 : Int) * 47297812213561813502060039728832271496301295097717502428296237384825465169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P07LogP2 * (q11EdgeS005G023082P07LogY ^ 2)) = q11EdgeS005G023082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P07LogY ^ 2) 2 q11EdgeS005G023082P07LogP2 q11EdgeS005G023082P07LogP3 q11EdgeS005G023082P07LogP2_exact hBridge19
theorem q11EdgeS005G023082P07LogP4_exact : (q11EdgeS005G023082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G023082P07LogP4 := by
  have hBridge1 : q11EdgeS005G023082P07LogP4 = N3.frac (61083614321124531427061952168161210126045034318166228838447499081859512330740660357069538241) (171049340306439172838329846414200297966647131523989869911509746255650051562376729290031579193672641) := by simp only [q11EdgeS005G023082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P07LogP3 = N3.frac (690945105577909927540819314899191050547408673404673481059726843603281) (47297812213561813502060039728832271496301295097717502428296237384825465169) := by simp only [q11EdgeS005G023082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P07LogY = N3.frac (-297331273369) (1901691982183) := by simp only [q11EdgeS005G023082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-297331273369 : Int) * (-297331273369 : Int) * (3616432395099107589445489 : Int) = (88405886123231008610161 : Int) * 1901691982183 * 1901691982183 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) = N3.frac (88405886123231008610161) (3616432395099107589445489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P07LogY ^ 2) = (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) := pow_two q11EdgeS005G023082P07LogY
  have hBridge10 : (q11EdgeS005G023082P07LogY ^ 2) = N3.frac (88405886123231008610161) (3616432395099107589445489) := hBridge9.trans hBridge8
  have hInt11 : (47297812213561813502060039728832271496301295097717502428296237384825465169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (171049340306439172838329846414200297966647131523989869911509746255650051562376729290031579193672641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (690945105577909927540819314899191050547408673404673481059726843603281 : Int) * (88405886123231008610161 : Int) * (171049340306439172838329846414200297966647131523989869911509746255650051562376729290031579193672641 : Int) = (61083614321124531427061952168161210126045034318166228838447499081859512330740660357069538241 : Int) * 47297812213561813502060039728832271496301295097717502428296237384825465169 * 3616432395099107589445489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P07LogP3 * (q11EdgeS005G023082P07LogY ^ 2)) = N3.frac (61083614321124531427061952168161210126045034318166228838447499081859512330740660357069538241) (171049340306439172838329846414200297966647131523989869911509746255650051562376729290031579193672641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (171049340306439172838329846414200297966647131523989869911509746255650051562376729290031579193672641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (171049340306439172838329846414200297966647131523989869911509746255650051562376729290031579193672641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (61083614321124531427061952168161210126045034318166228838447499081859512330740660357069538241 : Int) * 171049340306439172838329846414200297966647131523989869911509746255650051562376729290031579193672641 = (61083614321124531427061952168161210126045034318166228838447499081859512330740660357069538241 : Int) * 171049340306439172838329846414200297966647131523989869911509746255650051562376729290031579193672641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P07LogP3 * (q11EdgeS005G023082P07LogY ^ 2)) = q11EdgeS005G023082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P07LogY ^ 2) 3 q11EdgeS005G023082P07LogP3 q11EdgeS005G023082P07LogP4 q11EdgeS005G023082P07LogP3_exact hBridge19
theorem q11EdgeS005G023082P07LogP5_exact : (q11EdgeS005G023082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G023082P07LogP5 := by
  have hBridge1 : q11EdgeS005G023082P07LogP5 = N3.frac (5400151051668698119490507157392100836223022162007640119881683296743155536359639821283891757430857713662883450666801) (618588375444538139543552461426624984118661727820954361359791825360006895712007386586371680139118076240039532688182580166449) := by simp only [q11EdgeS005G023082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P07LogP4 = N3.frac (61083614321124531427061952168161210126045034318166228838447499081859512330740660357069538241) (171049340306439172838329846414200297966647131523989869911509746255650051562376729290031579193672641) := by simp only [q11EdgeS005G023082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P07LogY = N3.frac (-297331273369) (1901691982183) := by simp only [q11EdgeS005G023082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-297331273369 : Int) * (-297331273369 : Int) * (3616432395099107589445489 : Int) = (88405886123231008610161 : Int) * 1901691982183 * 1901691982183 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) = N3.frac (88405886123231008610161) (3616432395099107589445489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P07LogY ^ 2) = (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) := pow_two q11EdgeS005G023082P07LogY
  have hBridge10 : (q11EdgeS005G023082P07LogY ^ 2) = N3.frac (88405886123231008610161) (3616432395099107589445489) := hBridge9.trans hBridge8
  have hInt11 : (171049340306439172838329846414200297966647131523989869911509746255650051562376729290031579193672641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (618588375444538139543552461426624984118661727820954361359791825360006895712007386586371680139118076240039532688182580166449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61083614321124531427061952168161210126045034318166228838447499081859512330740660357069538241 : Int) * (88405886123231008610161 : Int) * (618588375444538139543552461426624984118661727820954361359791825360006895712007386586371680139118076240039532688182580166449 : Int) = (5400151051668698119490507157392100836223022162007640119881683296743155536359639821283891757430857713662883450666801 : Int) * 171049340306439172838329846414200297966647131523989869911509746255650051562376729290031579193672641 * 3616432395099107589445489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P07LogP4 * (q11EdgeS005G023082P07LogY ^ 2)) = N3.frac (5400151051668698119490507157392100836223022162007640119881683296743155536359639821283891757430857713662883450666801) (618588375444538139543552461426624984118661727820954361359791825360006895712007386586371680139118076240039532688182580166449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (618588375444538139543552461426624984118661727820954361359791825360006895712007386586371680139118076240039532688182580166449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (618588375444538139543552461426624984118661727820954361359791825360006895712007386586371680139118076240039532688182580166449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5400151051668698119490507157392100836223022162007640119881683296743155536359639821283891757430857713662883450666801 : Int) * 618588375444538139543552461426624984118661727820954361359791825360006895712007386586371680139118076240039532688182580166449 = (5400151051668698119490507157392100836223022162007640119881683296743155536359639821283891757430857713662883450666801 : Int) * 618588375444538139543552461426624984118661727820954361359791825360006895712007386586371680139118076240039532688182580166449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P07LogP4 * (q11EdgeS005G023082P07LogY ^ 2)) = q11EdgeS005G023082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P07LogY ^ 2) 4 q11EdgeS005G023082P07LogP4 q11EdgeS005G023082P07LogP5 q11EdgeS005G023082P07LogP4_exact hBridge19
theorem q11EdgeS005G023082P07LogP6_exact : (q11EdgeS005G023082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G023082P07LogP6 := by
  have hBridge1 : q11EdgeS005G023082P07LogP6 = N3.frac (477405138922069096464447470988334280550727742776848535728502648086983956209229108911963699258260088341798281735957906429132788507713964961) (2237083040189357056407642929902353404277214741610021703539034912586744341917441744275438611964297413764002072630168992604142091405176748537232198561) := by simp only [q11EdgeS005G023082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P07LogP5 = N3.frac (5400151051668698119490507157392100836223022162007640119881683296743155536359639821283891757430857713662883450666801) (618588375444538139543552461426624984118661727820954361359791825360006895712007386586371680139118076240039532688182580166449) := by simp only [q11EdgeS005G023082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P07LogY = N3.frac (-297331273369) (1901691982183) := by simp only [q11EdgeS005G023082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-297331273369 : Int) * (-297331273369 : Int) * (3616432395099107589445489 : Int) = (88405886123231008610161 : Int) * 1901691982183 * 1901691982183 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) = N3.frac (88405886123231008610161) (3616432395099107589445489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P07LogY ^ 2) = (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) := pow_two q11EdgeS005G023082P07LogY
  have hBridge10 : (q11EdgeS005G023082P07LogY ^ 2) = N3.frac (88405886123231008610161) (3616432395099107589445489) := hBridge9.trans hBridge8
  have hInt11 : (618588375444538139543552461426624984118661727820954361359791825360006895712007386586371680139118076240039532688182580166449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2237083040189357056407642929902353404277214741610021703539034912586744341917441744275438611964297413764002072630168992604142091405176748537232198561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5400151051668698119490507157392100836223022162007640119881683296743155536359639821283891757430857713662883450666801 : Int) * (88405886123231008610161 : Int) * (2237083040189357056407642929902353404277214741610021703539034912586744341917441744275438611964297413764002072630168992604142091405176748537232198561 : Int) = (477405138922069096464447470988334280550727742776848535728502648086983956209229108911963699258260088341798281735957906429132788507713964961 : Int) * 618588375444538139543552461426624984118661727820954361359791825360006895712007386586371680139118076240039532688182580166449 * 3616432395099107589445489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P07LogP5 * (q11EdgeS005G023082P07LogY ^ 2)) = N3.frac (477405138922069096464447470988334280550727742776848535728502648086983956209229108911963699258260088341798281735957906429132788507713964961) (2237083040189357056407642929902353404277214741610021703539034912586744341917441744275438611964297413764002072630168992604142091405176748537232198561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2237083040189357056407642929902353404277214741610021703539034912586744341917441744275438611964297413764002072630168992604142091405176748537232198561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2237083040189357056407642929902353404277214741610021703539034912586744341917441744275438611964297413764002072630168992604142091405176748537232198561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (477405138922069096464447470988334280550727742776848535728502648086983956209229108911963699258260088341798281735957906429132788507713964961 : Int) * 2237083040189357056407642929902353404277214741610021703539034912586744341917441744275438611964297413764002072630168992604142091405176748537232198561 = (477405138922069096464447470988334280550727742776848535728502648086983956209229108911963699258260088341798281735957906429132788507713964961 : Int) * 2237083040189357056407642929902353404277214741610021703539034912586744341917441744275438611964297413764002072630168992604142091405176748537232198561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P07LogP5 * (q11EdgeS005G023082P07LogY ^ 2)) = q11EdgeS005G023082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P07LogY ^ 2) 5 q11EdgeS005G023082P07LogP5 q11EdgeS005G023082P07LogP6 q11EdgeS005G023082P07LogP5_exact hBridge19
def q11EdgeS005G023082P07LogPositive : QI := ⟨((207730324157 : Rat) / 549755813888), ((207730324233 : Rat) / 549755813888)⟩
theorem q11EdgeS005G023082P07LogPositive_exact : logPos q11EdgeS005G023082P07LogArgument q11EdgeS005G023082P07LogK = q11EdgeS005G023082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G023082P07LogArgument q11EdgeS005G023082P07LogK q11EdgeS005G023082P07LogDown q11EdgeS005G023082P07LogUp q11EdgeS005G023082P07LogY q11EdgeS005G023082P07LogH0 q11EdgeS005G023082P07LogP6 q11EdgeS005G023082P07LogPositive
    q11EdgeS005G023082P07LogDown_exact q11EdgeS005G023082P07LogUp_exact q11EdgeS005G023082P07LogY_exact q11EdgeS005G023082P07LogH0_exact q11EdgeS005G023082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P07LogDown = N3.frac (802180354407) (1099511627776) := by simp only [q11EdgeS005G023082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082P07LogUp = N3.frac (100272544301) (137438953472) := by simp only [q11EdgeS005G023082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082P07LogY = N3.frac (-297331273369) (1901691982183) := by simp only [q11EdgeS005G023082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G023082P07LogH0 = N3.frac (308733585476546589015193688814786638409567197023555325749427366994942011796039763367468327556999527849757222037258631017758196) (306201245845046379074058468406179367138737555271372408873096953553203413377443656360253981668863447738819568680650377182392255) := by simp only [q11EdgeS005G023082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082P07LogP6 = N3.frac (477405138922069096464447470988334280550727742776848535728502648086983956209229108911963699258260088341798281735957906429132788507713964961) (2237083040189357056407642929902353404277214741610021703539034912586744341917441744275438611964297413764002072630168992604142091405176748537232198561) := by simp only [q11EdgeS005G023082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (802180354407 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G023082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1901691982183 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-297331273369 : Int) * 1 < (0 : Int) * 1901691982183 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G023082P07LogY) = N3.frac (297331273369) (1901691982183) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-297331273369) (1901691982183))
  have hInt18 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (306201245845046379074058468406179367138737555271372408873096953553203413377443656360253981668863447738819568680650377182392255 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (582300454157970341492913060937784321459902314648239716704655282904530084135152365605130489537179076263191214840895121901590121936777192665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-297331273369 : Int) * (308733585476546589015193688814786638409567197023555325749427366994942011796039763367468327556999527849757222037258631017758196 : Int) * (582300454157970341492913060937784321459902314648239716704655282904530084135152365605130489537179076263191214840895121901590121936777192665 : Int) = (-91796150101518601996541047183472843594363579643185811692698833251182991349631121553406797302299462544500093345842177122495764868416282324 : Int) * 1901691982183 * 306201245845046379074058468406179367138737555271372408873096953553203413377443656360253981668863447738819568680650377182392255 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogH0) = N3.frac (-91796150101518601996541047183472843594363579643185811692698833251182991349631121553406797302299462544500093345842177122495764868416282324) (582300454157970341492913060937784321459902314648239716704655282904530084135152365605130489537179076263191214840895121901590121936777192665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (582300454157970341492913060937784321459902314648239716704655282904530084135152365605130489537179076263191214840895121901590121936777192665 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (582300454157970341492913060937784321459902314648239716704655282904530084135152365605130489537179076263191214840895121901590121936777192665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-91796150101518601996541047183472843594363579643185811692698833251182991349631121553406797302299462544500093345842177122495764868416282324 : Int) * (582300454157970341492913060937784321459902314648239716704655282904530084135152365605130489537179076263191214840895121901590121936777192665 : Int) = (-183592300203037203993082094366945687188727159286371623385397666502365982699262243106813594604598925089000186691684354244991529736832564648 : Int) * 1 * 582300454157970341492913060937784321459902314648239716704655282904530084135152365605130489537179076263191214840895121901590121936777192665 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogH0)) = N3.frac (-183592300203037203993082094366945687188727159286371623385397666502365982699262243106813594604598925089000186691684354244991529736832564648) (582300454157970341492913060937784321459902314648239716704655282904530084135152365605130489537179076263191214840895121901590121936777192665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2237083040189357056407642929902353404277214741610021703539034912586744341917441744275438611964297413764002072630168992604142091405176748537232198561 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4254242881005670272260188624636892168016514452394710342180797689031925983511639685611587847108118928007805608470986403831635240860493738713232045457999130238663 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (297331273369 : Int) * (477405138922069096464447470988334280550727742776848535728502648086983956209229108911963699258260088341798281735957906429132788507713964961 : Int) * (4254242881005670272260188624636892168016514452394710342180797689031925983511639685611587847108118928007805608470986403831635240860493738713232045457999130238663 : Int) = (141947477868603148507977462385973116580382370359475467140998784423391431574363425142655352818762232858057314815888580153557403765388362481077978423609 : Int) * 1901691982183 * 2237083040189357056407642929902353404277214741610021703539034912586744341917441744275438611964297413764002072630168992604142091405176748537232198561 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G023082P07LogY) * q11EdgeS005G023082P07LogP6) = N3.frac (141947477868603148507977462385973116580382370359475467140998784423391431574363425142655352818762232858057314815888580153557403765388362481077978423609) (4254242881005670272260188624636892168016514452394710342180797689031925983511639685611587847108118928007805608470986403831635240860493738713232045457999130238663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1901691982183 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-297331273369 : Int) * (-297331273369 : Int) * (3616432395099107589445489 : Int) = (88405886123231008610161 : Int) * 1901691982183 * 1901691982183 := by decide +kernel
  have hBridge37 : (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) = N3.frac (88405886123231008610161) (3616432395099107589445489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G023082P07LogY ^ 2) = (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogY) := pow_two q11EdgeS005G023082P07LogY
  have hBridge39 : (q11EdgeS005G023082P07LogY ^ 2) = N3.frac (88405886123231008610161) (3616432395099107589445489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3616432395099107589445489 - (88405886123231008610161 : Int) * 1) * (3616432395099107589445489 : Int) = (3528026508975876580835328 : Int) * 1 * 3616432395099107589445489 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G023082P07LogY ^ 2)) = N3.frac (3528026508975876580835328) (3616432395099107589445489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4254242881005670272260188624636892168016514452394710342180797689031925983511639685611587847108118928007805608470986403831635240860493738713232045457999130238663 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3616432395099107589445489 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4150245330218205172701713784841065790830741945334331304448282027349119239894059340696581580469247192805985317145042300118097544150554224155959071105304049483776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3528026508975876580835328 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (141947477868603148507977462385973116580382370359475467140998784423391431574363425142655352818762232858057314815888580153557403765388362481077978423609 : Int) * 3616432395099107589445489 * (4150245330218205172701713784841065790830741945334331304448282027349119239894059340696581580469247192805985317145042300118097544150554224155959071105304049483776 : Int) = (141947477868603148507977462385973116580382370359475467140998784423391431574363425142655352818762232858057314815888580153557403765388362481077978423609 : Int) * 4254242881005670272260188624636892168016514452394710342180797689031925983511639685611587847108118928007805608470986403831635240860493738713232045457999130238663 * (3528026508975876580835328 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G023082P07LogY) * q11EdgeS005G023082P07LogP6) / ((1 : Rat) - (q11EdgeS005G023082P07LogY ^ 2))) = N3.frac (141947477868603148507977462385973116580382370359475467140998784423391431574363425142655352818762232858057314815888580153557403765388362481077978423609) (4150245330218205172701713784841065790830741945334331304448282027349119239894059340696581580469247192805985317145042300118097544150554224155959071105304049483776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4150245330218205172701713784841065790830741945334331304448282027349119239894059340696581580469247192805985317145042300118097544150554224155959071105304049483776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2075122665109102586350856892420532895415370972667165652224141013674559619947029670348290790234623596402992658572521150059048772075277112077979535552652024741888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (141947477868603148507977462385973116580382370359475467140998784423391431574363425142655352818762232858057314815888580153557403765388362481077978423609 : Int) * (2075122665109102586350856892420532895415370972667165652224141013674559619947029670348290790234623596402992658572521150059048772075277112077979535552652024741888 : Int) = (141947477868603148507977462385973116580382370359475467140998784423391431574363425142655352818762232858057314815888580153557403765388362481077978423609 : Int) * 1 * 4150245330218205172701713784841065790830741945334331304448282027349119239894059340696581580469247192805985317145042300118097544150554224155959071105304049483776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G023082P07LogY) * q11EdgeS005G023082P07LogP6) / ((1 : Rat) - (q11EdgeS005G023082P07LogY ^ 2)))) = N3.frac (141947477868603148507977462385973116580382370359475467140998784423391431574363425142655352818762232858057314815888580153557403765388362481077978423609) (2075122665109102586350856892420532895415370972667165652224141013674559619947029670348290790234623596402992658572521150059048772075277112077979535552652024741888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G023082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G023082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G023082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G023082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((100272544301 : Int) * 1099511627776 - (802180354407 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G023082P07LogUp - q11EdgeS005G023082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (802180354407 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (802180354407 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (802180354407 : Int) = (1 : Int) * 1099511627776 * (802180354407 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082P07LogUp - q11EdgeS005G023082P07LogDown) / q11EdgeS005G023082P07LogDown) = N3.frac (1) (802180354407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (582300454157970341492913060937784321459902314648239716704655282904530084135152365605130489537179076263191214840895121901590121936777192665 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2075122665109102586350856892420532895415370972667165652224141013674559619947029670348290790234623596402992658572521150059048772075277112077979535552652024741888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (342395239743001926747891387249387927743536210490082332616983267256302337291259895607467980388712893406493788664465989759743047392420723492866623366187584082411520 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-183592300203037203993082094366945687188727159286371623385397666502365982699262243106813594604598925089000186691684354244991529736832564648 : Int) * 2075122665109102586350856892420532895415370972667165652224141013674559619947029670348290790234623596402992658572521150059048772075277112077979535552652024741888 - (141947477868603148507977462385973116580382370359475467140998784423391431574363425142655352818762232858057314815888580153557403765388362481077978423609 : Int) * 582300454157970341492913060937784321459902314648239716704655282904530084135152365605130489537179076263191214840895121901590121936777192665) * (342395239743001926747891387249387927743536210490082332616983267256302337291259895607467980388712893406493788664465989759743047392420723492866623366187584082411520 : Int) = (-107953083683450077846257872626528918434567384023212146474006840160339293400868507008663667665572457020507394339348012552951487917989917699135152635599202506942909 : Int) * 582300454157970341492913060937784321459902314648239716704655282904530084135152365605130489537179076263191214840895121901590121936777192665 * 2075122665109102586350856892420532895415370972667165652224141013674559619947029670348290790234623596402992658572521150059048772075277112077979535552652024741888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P07LogY) * q11EdgeS005G023082P07LogP6) / ((1 : Rat) - (q11EdgeS005G023082P07LogY ^ 2))))) = N3.frac (-107953083683450077846257872626528918434567384023212146474006840160339293400868507008663667665572457020507394339348012552951487917989917699135152635599202506942909) (342395239743001926747891387249387927743536210490082332616983267256302337291259895607467980388712893406493788664465989759743047392420723492866623366187584082411520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G023082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (342395239743001926747891387249387927743536210490082332616983267256302337291259895607467980388712893406493788664465989759743047392420723492866623366187584082411520 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (32653354620266144442357195591868202947953816460617287885378195500974878052831639824625776327964104977273348680922125793432526339761803006445562683695562752000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-107953083683450077846257872626528918434567384023212146474006840160339293400868507008663667665572457020507394339348012552951487917989917699135152635599202506942909 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 342395239743001926747891387249387927743536210490082332616983267256302337291259895607467980388712893406493788664465989759743047392420723492866623366187584082411520) * (32653354620266144442357195591868202947953816460617287885378195500974878052831639824625776327964104977273348680922125793432526339761803006445562683695562752000000000000000000000 : Int) = (12338372362285446250382683069700955561883582615861288294972412547357064805309195058498570420918079979755620765096574602674131272865804131132947397580340496433776145191499957459 : Int) * 342395239743001926747891387249387927743536210490082332616983267256302337291259895607467980388712893406493788664465989759743047392420723492866623366187584082411520 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P07LogY) * q11EdgeS005G023082P07LogP6) / ((1 : Rat) - (q11EdgeS005G023082P07LogY ^ 2))))) + ((q11EdgeS005G023082P07LogK : Rat) * L2.lo)) = N3.frac (12338372362285446250382683069700955561883582615861288294972412547357064805309195058498570420918079979755620765096574602674131272865804131132947397580340496433776145191499957459) (32653354620266144442357195591868202947953816460617287885378195500974878052831639824625776327964104977273348680922125793432526339761803006445562683695562752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (582300454157970341492913060937784321459902314648239716704655282904530084135152365605130489537179076263191214840895121901590121936777192665 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2075122665109102586350856892420532895415370972667165652224141013674559619947029670348290790234623596402992658572521150059048772075277112077979535552652024741888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (342395239743001926747891387249387927743536210490082332616983267256302337291259895607467980388712893406493788664465989759743047392420723492866623366187584082411520 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-183592300203037203993082094366945687188727159286371623385397666502365982699262243106813594604598925089000186691684354244991529736832564648 : Int) * 2075122665109102586350856892420532895415370972667165652224141013674559619947029670348290790234623596402992658572521150059048772075277112077979535552652024741888 + (141947477868603148507977462385973116580382370359475467140998784423391431574363425142655352818762232858057314815888580153557403765388362481077978423609 : Int) * 582300454157970341492913060937784321459902314648239716704655282904530084135152365605130489537179076263191214840895121901590121936777192665) * (342395239743001926747891387249387927743536210490082332616983267256302337291259895607467980388712893406493788664465989759743047392420723492866623366187584082411520 : Int) = (-107953083636607410149618833618896355847196255551685964255379936003809694541149334589123737368496190590315857496189098663708256467315974456556993016843469627151939 : Int) * 582300454157970341492913060937784321459902314648239716704655282904530084135152365605130489537179076263191214840895121901590121936777192665 * 2075122665109102586350856892420532895415370972667165652224141013674559619947029670348290790234623596402992658572521150059048772075277112077979535552652024741888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P07LogY) * q11EdgeS005G023082P07LogP6) / ((1 : Rat) - (q11EdgeS005G023082P07LogY ^ 2))))) = N3.frac (-107953083636607410149618833618896355847196255551685964255379936003809694541149334589123737368496190590315857496189098663708256467315974456556993016843469627151939) (342395239743001926747891387249387927743536210490082332616983267256302337291259895607467980388712893406493788664465989759743047392420723492866623366187584082411520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (342395239743001926747891387249387927743536210490082332616983267256302337291259895607467980388712893406493788664465989759743047392420723492866623366187584082411520 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (802180354407 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (342395239743001926747891387249387927743536210490082332616983267256302337291259895607467980388712893406493788664465989759743047392420723492866623366187584082411520 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-107953083636607410149618833618896355847196255551685964255379936003809694541149334589123737368496190590315857496189098663708256467315974456556993016843469627151939 : Int) * 802180354407 + (1 : Int) * 342395239743001926747891387249387927743536210490082332616983267256302337291259895607467980388712893406493788664465989759743047392420723492866623366187584082411520) * (342395239743001926747891387249387927743536210490082332616983267256302337291259895607467980388712893406493788664465989759743047392420723492866623366187584082411520 : Int) = (-107953083636180579402814877593816886891463086271451838360251378550631702121987122817115868294704007857110583160846865719693552784426030920921347538932452482176579 : Int) * 342395239743001926747891387249387927743536210490082332616983267256302337291259895607467980388712893406493788664465989759743047392420723492866623366187584082411520 * 802180354407 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P07LogY) * q11EdgeS005G023082P07LogP6) / ((1 : Rat) - (q11EdgeS005G023082P07LogY ^ 2))))) + ((q11EdgeS005G023082P07LogUp - q11EdgeS005G023082P07LogDown) / q11EdgeS005G023082P07LogDown)) = N3.frac (-107953083636180579402814877593816886891463086271451838360251378550631702121987122817115868294704007857110583160846865719693552784426030920921347538932452482176579) (342395239743001926747891387249387927743536210490082332616983267256302337291259895607467980388712893406493788664465989759743047392420723492866623366187584082411520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G023082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (342395239743001926747891387249387927743536210490082332616983267256302337291259895607467980388712893406493788664465989759743047392420723492866623366187584082411520 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (32653354620266144442357195591868202947953816460617287885378195500974878052831639824625776327964104977273348680922125793432526339761803006445562683695562752000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-107953083636180579402814877593816886891463086271451838360251378550631702121987122817115868294704007857110583160846865719693552784426030920921347538932452482176579 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 342395239743001926747891387249387927743536210490082332616983267256302337291259895607467980388712893406493788664465989759743047392420723492866623366187584082411520) * (32653354620266144442357195591868202947953816460617287885378195500974878052831639824625776327964104977273348680922125793432526339761803006445562683695562752000000000000000000000 : Int) = (12338372366793416911907016095867397810213907660398803557719127885129212328378421081104857586384360827210099902411357672920296445655220708278862252017135802473509709889355676461 : Int) * 342395239743001926747891387249387927743536210490082332616983267256302337291259895607467980388712893406493788664465989759743047392420723492866623366187584082411520 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P07LogY) * q11EdgeS005G023082P07LogP6) / ((1 : Rat) - (q11EdgeS005G023082P07LogY ^ 2))))) + ((q11EdgeS005G023082P07LogUp - q11EdgeS005G023082P07LogDown) / q11EdgeS005G023082P07LogDown)) + ((q11EdgeS005G023082P07LogK : Rat) * L2.hi)) = N3.frac (12338372366793416911907016095867397810213907660398803557719127885129212328378421081104857586384360827210099902411357672920296445655220708278862252017135802473509709889355676461) (32653354620266144442357195591868202947953816460617287885378195500974878052831639824625776327964104977273348680922125793432526339761803006445562683695562752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (32653354620266144442357195591868202947953816460617287885378195500974878052831639824625776327964104977273348680922125793432526339761803006445562683695562752000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (415460648314 : Int) * 32653354620266144442357195591868202947953816460617287885378195500974878052831639824625776327964104977273348680922125793432526339761803006445562683695562752000000000000000000000 ≤ (12338372362285446250382683069700955561883582615861288294972412547357064805309195058498570420918079979755620765096574602674131272865804131132947397580340496433776145191499957459 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (12338372362285446250382683069700955561883582615861288294972412547357064805309195058498570420918079979755620765096574602674131272865804131132947397580340496433776145191499957459 : Int) * 1099511627776 < ((415460648314 : Int)+1) * 32653354620266144442357195591868202947953816460617287885378195500974878052831639824625776327964104977273348680922125793432526339761803006445562683695562752000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P07LogY) * q11EdgeS005G023082P07LogP6) / ((1 : Rat) - (q11EdgeS005G023082P07LogY ^ 2))))) + ((q11EdgeS005G023082P07LogK : Rat) * L2.lo))) = N3.frac (415460648314) 1099511627776 := root129_rdn_cert (415460648314 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (32653354620266144442357195591868202947953816460617287885378195500974878052831639824625776327964104977273348680922125793432526339761803006445562683695562752000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((415460648466 : Int)-1) * 32653354620266144442357195591868202947953816460617287885378195500974878052831639824625776327964104977273348680922125793432526339761803006445562683695562752000000000000000000000 < (12338372366793416911907016095867397810213907660398803557719127885129212328378421081104857586384360827210099902411357672920296445655220708278862252017135802473509709889355676461 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (12338372366793416911907016095867397810213907660398803557719127885129212328378421081104857586384360827210099902411357672920296445655220708278862252017135802473509709889355676461 : Int) * 1099511627776 ≤ (415460648466 : Int) * 32653354620266144442357195591868202947953816460617287885378195500974878052831639824625776327964104977273348680922125793432526339761803006445562683695562752000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P07LogY) * q11EdgeS005G023082P07LogP6) / ((1 : Rat) - (q11EdgeS005G023082P07LogY ^ 2))))) + ((q11EdgeS005G023082P07LogUp - q11EdgeS005G023082P07LogDown) / q11EdgeS005G023082P07LogDown)) + ((q11EdgeS005G023082P07LogK : Rat) * L2.hi))) = N3.frac (415460648466) 1099511627776 := root129_rup_cert (415460648466 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G023082P07LogPositive.lo = N3.frac (207730324157) (549755813888) := by simp only [q11EdgeS005G023082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G023082P07LogPositive.hi = N3.frac (207730324233) (549755813888) := by simp only [q11EdgeS005G023082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (415460648314 : Int) * 549755813888 = (207730324157 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P07LogY) * q11EdgeS005G023082P07LogP6) / ((1 : Rat) - (q11EdgeS005G023082P07LogY ^ 2))))) + ((q11EdgeS005G023082P07LogK : Rat) * L2.lo))) = q11EdgeS005G023082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (415460648466 : Int) * 549755813888 = (207730324233 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G023082P07LogY * q11EdgeS005G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P07LogY) * q11EdgeS005G023082P07LogP6) / ((1 : Rat) - (q11EdgeS005G023082P07LogY ^ 2))))) + ((q11EdgeS005G023082P07LogUp - q11EdgeS005G023082P07LogDown) / q11EdgeS005G023082P07LogDown)) + ((q11EdgeS005G023082P07LogK : Rat) * L2.hi))) = q11EdgeS005G023082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G023082P07LogValue : QI := ⟨((207730324157 : Rat) / 549755813888), ((207730324233 : Rat) / 549755813888)⟩
theorem q11EdgeS005G023082P07LogValue_exact : logI q11EdgeS005G023082P07LogArgument = q11EdgeS005G023082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G023082P07LogArgument q11EdgeS005G023082P07LogK q11EdgeS005G023082P07LogPositive q11EdgeS005G023082P07LogValue q11EdgeS005G023082P07LogK_exact q11EdgeS005G023082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P07LogArgument = N3.frac (23654427127660730459438003221727016547396729) (16211016345857636769473372832078580969140625) := by simp only [q11EdgeS005G023082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (16211016345857636769473372832078580969140625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 16211016345857636769473372832078580969140625 < (23654427127660730459438003221727016547396729 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G023082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P07LogPositive.lo = N3.frac (207730324157) (549755813888) := by simp only [q11EdgeS005G023082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G023082P07LogPositive.hi = N3.frac (207730324233) (549755813888) := by simp only [q11EdgeS005G023082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G023082P07LogValue.lo = N3.frac (207730324157) (549755813888) := by simp only [q11EdgeS005G023082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G023082P07LogValue.hi = N3.frac (207730324233) (549755813888) := by simp only [q11EdgeS005G023082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (207730324157 : Int) * 549755813888 = (207730324157 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082P07LogPositive.lo = q11EdgeS005G023082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (207730324233 : Int) * 549755813888 = (207730324233 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G023082P07LogPositive.hi = q11EdgeS005G023082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G023082P07AtanMagnitude : Rat := ((3536450828578846825973 : Rat) / 3338853495543750000000)
def q11EdgeS005G023082P07AtanReduced : Rat := ((3338853495543750000000 : Rat) / 3536450828578846825973)
def q11EdgeS005G023082P07AtanRatio : Rat := ((2746061496438459522081 : Rat) / 24162363800946637303892)
def q11EdgeS005G023082P07AtanDown : Rat := ((62479949619 : Rat) / 549755813888)
def q11EdgeS005G023082P07AtanUp : Rat := ((124959899239 : Rat) / 1099511627776)
def q11EdgeS005G023082P07AtanIndex : Nat := 3
theorem q11EdgeS005G023082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G023082P07AtanArgument = q11EdgeS005G023082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G023082P07AtanArgument = N3.frac (-3536450828578846825973) (3338853495543750000000) := by simp only [q11EdgeS005G023082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (3338853495543750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-3536450828578846825973 : Int) * 1 < (0 : Int) * 3338853495543750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G023082P07AtanArgument) = N3.frac (3536450828578846825973) (3338853495543750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-3536450828578846825973) (3338853495543750000000))
  have hBridge8 : q11EdgeS005G023082P07AtanMagnitude = N3.frac (3536450828578846825973) (3338853495543750000000) := by simp only [q11EdgeS005G023082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3338853495543750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3338853495543750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3536450828578846825973 : Int) * 3338853495543750000000 = (3536450828578846825973 : Int) * 3338853495543750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G023082P07AtanArgument) = q11EdgeS005G023082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G023082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G023082P07AtanMagnitude = q11EdgeS005G023082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G023082P07AtanMagnitude = N3.frac (3536450828578846825973) (3338853495543750000000) := by simp only [q11EdgeS005G023082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (3338853495543750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 3338853495543750000000 < (3536450828578846825973 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G023082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (3338853495543750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3536450828578846825973 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3536450828578846825973 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 3338853495543750000000 * (3536450828578846825973 : Int) = (3338853495543750000000 : Int) * 1 * (3536450828578846825973 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G023082P07AtanMagnitude) = N3.frac (3338853495543750000000) (3536450828578846825973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G023082P07AtanReduced = N3.frac (3338853495543750000000) (3536450828578846825973) := by simp only [q11EdgeS005G023082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (3536450828578846825973 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3536450828578846825973 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3338853495543750000000 : Int) * 3536450828578846825973 = (3338853495543750000000 : Int) * 3536450828578846825973 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G023082P07AtanMagnitude) = q11EdgeS005G023082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G023082P07AtanIndex_exact : atIdx q11EdgeS005G023082P07AtanReduced = q11EdgeS005G023082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G023082P07AtanReduced = N3.frac (3338853495543750000000) (3536450828578846825973) := by simp only [q11EdgeS005G023082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (3536450828578846825973 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 3536450828578846825973 ≤ (3338853495543750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (3536450828578846825973 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 3536450828578846825973 ≤ (3338853495543750000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (3536450828578846825973 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 3536450828578846825973 ≤ (3338853495543750000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G023082P07AtanIndex]
theorem q11EdgeS005G023082P07AtanRatio_exact : (q11EdgeS005G023082P07AtanReduced - (q11EdgeS005G023082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G023082P07AtanReduced * ((q11EdgeS005G023082P07AtanIndex : Rat) / 4)) = q11EdgeS005G023082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G023082P07AtanReduced = N3.frac (3338853495543750000000) (3536450828578846825973) := by simp only [q11EdgeS005G023082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G023082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G023082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G023082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G023082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3536450828578846825973 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14145803314315387303892 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((3338853495543750000000 : Int) * 4 - (3 : Int) * 3536450828578846825973) * (14145803314315387303892 : Int) = (2746061496438459522081 : Int) * 3536450828578846825973 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G023082P07AtanReduced - ((q11EdgeS005G023082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2746061496438459522081) (14145803314315387303892) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3536450828578846825973 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3536450828578846825973 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3338853495543750000000 : Int) * (3 : Int) * (3536450828578846825973 : Int) = (2504140121657812500000 : Int) * 3536450828578846825973 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P07AtanReduced * ((q11EdgeS005G023082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2504140121657812500000) (3536450828578846825973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3536450828578846825973 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3536450828578846825973 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3536450828578846825973 + (2504140121657812500000 : Int) * 1) * (3536450828578846825973 : Int) = (6040590950236659325973 : Int) * 1 * 3536450828578846825973 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G023082P07AtanReduced * ((q11EdgeS005G023082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6040590950236659325973) (3536450828578846825973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14145803314315387303892 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3536450828578846825973 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24162363800946637303892 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6040590950236659325973 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2746061496438459522081 : Int) * 3536450828578846825973 * (24162363800946637303892 : Int) = (2746061496438459522081 : Int) * 14145803314315387303892 * (6040590950236659325973 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G023082P07AtanReduced - ((q11EdgeS005G023082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082P07AtanReduced * ((q11EdgeS005G023082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2746061496438459522081) (24162363800946637303892) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G023082P07AtanRatio = N3.frac (2746061496438459522081) (24162363800946637303892) := by simp only [q11EdgeS005G023082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (24162363800946637303892 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (24162363800946637303892 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2746061496438459522081 : Int) * 24162363800946637303892 = (2746061496438459522081 : Int) * 24162363800946637303892 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G023082P07AtanReduced - ((q11EdgeS005G023082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082P07AtanReduced * ((q11EdgeS005G023082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G023082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G023082P07AtanDown_exact : rdn q11EdgeS005G023082P07AtanRatio = q11EdgeS005G023082P07AtanDown := by
  have hBridge1 : q11EdgeS005G023082P07AtanRatio = N3.frac (2746061496438459522081) (24162363800946637303892) := by simp only [q11EdgeS005G023082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (24162363800946637303892 : Nat) := by decide +kernel
  have hInt3 : (124959899238 : Int) * 24162363800946637303892 ≤ (2746061496438459522081 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2746061496438459522081 : Int) * 1099511627776 < ((124959899238 : Int)+1) * 24162363800946637303892 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G023082P07AtanRatio) = N3.frac (124959899238) 1099511627776 := root129_rdn_cert (124959899238 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082P07AtanDown = N3.frac (62479949619) (549755813888) := by simp only [q11EdgeS005G023082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (124959899238 : Int) * 549755813888 = (62479949619 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G023082P07AtanRatio) = q11EdgeS005G023082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G023082P07AtanUp_exact : rup q11EdgeS005G023082P07AtanRatio = q11EdgeS005G023082P07AtanUp := by
  have hBridge1 : q11EdgeS005G023082P07AtanRatio = N3.frac (2746061496438459522081) (24162363800946637303892) := by simp only [q11EdgeS005G023082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (24162363800946637303892 : Nat) := by decide +kernel
  have hInt3 : ((124959899239 : Int)-1) * 24162363800946637303892 < (2746061496438459522081 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2746061496438459522081 : Int) * 1099511627776 ≤ (124959899239 : Int) * 24162363800946637303892 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G023082P07AtanRatio) = N3.frac (124959899239) 1099511627776 := root129_rup_cert (124959899239 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082P07AtanUp = N3.frac (124959899239) (1099511627776) := by simp only [q11EdgeS005G023082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (124959899239 : Int) * 1099511627776 = (124959899239 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G023082P07AtanRatio) = q11EdgeS005G023082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G023082P07AtanH0 : Rat := ((966717500738668263650275583484540458321978694914271257508033034543500338327021995292344485834047382584941339848827257093 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G023082P07AtanH1 : Rat := ((3187656641600161156202767264953501616338966420342046286626242952501132035788272151003222385945481 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G023082P07AtanH2 : Rat := ((2106320750935170373403254536492001085325968885430954357579318641506479413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G023082P07AtanH3 : Rat := ((994794912631373858426354598185341913427062515191 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G023082P07AtanH4 : Rat := ((3289412307000695226235535 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G023082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082P07AtanP1 : Rat := ((3903744104392778245161 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G023082P07AtanP2 : Rat := ((15239218032581374333607715311359754619915921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G023082P07AtanP3 : Rat := ((59490007550245653271501226829319250526549892727849921991745108281 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G023082P07AtanP4 : Rat := ((232233766244553333480451353690169949142796666484230601677492590835283710782617109278241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G023082P07AtanP5 : Rat := ((906581195818105668860523306725544092924824235178833911140400890183063943833744893157221601366346071260841801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G023082P07AtanP6 : Rat := ((3539060998328284832452640713350728805831110881187624245197506237876492221332114910803883957224550757167150716482951401292414774961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G023082P07AtanH6_exact : hsum (-q11EdgeS005G023082P07AtanDown ^ 2) 6 0 = q11EdgeS005G023082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G023082P07AtanDown = N3.frac (62479949619) (549755813888) := by simp only [q11EdgeS005G023082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62479949619 : Int) * (62479949619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903744104392778245161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P07AtanDown ^ 2) = (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) := pow_two q11EdgeS005G023082P07AtanDown
  have hBridge8 : (q11EdgeS005G023082P07AtanDown ^ 2) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P07AtanDown ^ 2)) = N3.frac (-3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G023082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G023082P07AtanH5_exact : hsum (-q11EdgeS005G023082P07AtanDown ^ 2) 5 1 = q11EdgeS005G023082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G023082P07AtanDown = N3.frac (62479949619) (549755813888) := by simp only [q11EdgeS005G023082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62479949619 : Int) * (62479949619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903744104392778245161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P07AtanDown ^ 2) = (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) := pow_two q11EdgeS005G023082P07AtanDown
  have hBridge8 : (q11EdgeS005G023082P07AtanDown ^ 2) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P07AtanDown ^ 2)) = N3.frac (-3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3903744104392778245161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P07AtanDown ^ 2)) * q11EdgeS005G023082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082P07AtanDown ^ 2)) * q11EdgeS005G023082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082P07AtanDown ^ 2)) * q11EdgeS005G023082P07AtanH6)) = q11EdgeS005G023082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P07AtanDown ^ 2) 5 0 q11EdgeS005G023082P07AtanH6 q11EdgeS005G023082P07AtanH5 q11EdgeS005G023082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_faceb227888fd446 : q11EdgeS005G023082P07AtanH4 = N3.frac (3289412307000695226235535) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G023082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P07AtanH4_exact : hsum (-q11EdgeS005G023082P07AtanDown ^ 2) 4 2 = q11EdgeS005G023082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G023082P07AtanDown = N3.frac (62479949619) (549755813888) := by simp only [q11EdgeS005G023082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62479949619 : Int) * (62479949619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903744104392778245161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P07AtanDown ^ 2) = (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) := pow_two q11EdgeS005G023082P07AtanDown
  have hBridge8 : (q11EdgeS005G023082P07AtanDown ^ 2) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P07AtanDown ^ 2)) = N3.frac (-3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P07AtanH4 = N3.frac (3289412307000695226235535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_faceb227888fd446
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3903744104392778245161 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3903744104392778245161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P07AtanDown ^ 2)) * q11EdgeS005G023082P07AtanH5) = N3.frac (-3903744104392778245161) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3903744104392778245161 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3289412307000695226235535 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082P07AtanDown ^ 2)) * q11EdgeS005G023082P07AtanH5)) = N3.frac (3289412307000695226235535) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3289412307000695226235535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3289412307000695226235535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082P07AtanDown ^ 2)) * q11EdgeS005G023082P07AtanH5)) = q11EdgeS005G023082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P07AtanDown ^ 2) 4 1 q11EdgeS005G023082P07AtanH5 q11EdgeS005G023082P07AtanH4 q11EdgeS005G023082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e8716131ae1d66bf : q11EdgeS005G023082P07AtanH3 = N3.frac (994794912631373858426354598185341913427062515191) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G023082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P07AtanH3_exact : hsum (-q11EdgeS005G023082P07AtanDown ^ 2) 3 3 = q11EdgeS005G023082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G023082P07AtanDown = N3.frac (62479949619) (549755813888) := by simp only [q11EdgeS005G023082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62479949619 : Int) * (62479949619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903744104392778245161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P07AtanDown ^ 2) = (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) := pow_two q11EdgeS005G023082P07AtanDown
  have hBridge8 : (q11EdgeS005G023082P07AtanDown ^ 2) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P07AtanDown ^ 2)) = N3.frac (-3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P07AtanH3 = N3.frac (994794912631373858426354598185341913427062515191) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e8716131ae1d66bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P07AtanH4 = N3.frac (3289412307000695226235535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_faceb227888fd446
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3903744104392778245161 : Int) * (3289412307000695226235535 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1426780433374556834096960615300380369484444015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P07AtanDown ^ 2)) * q11EdgeS005G023082P07AtanH4) = N3.frac (-1426780433374556834096960615300380369484444015) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1426780433374556834096960615300380369484444015 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (994794912631373858426354598185341913427062515191 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082P07AtanDown ^ 2)) * q11EdgeS005G023082P07AtanH4)) = N3.frac (994794912631373858426354598185341913427062515191) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (994794912631373858426354598185341913427062515191 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (994794912631373858426354598185341913427062515191 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082P07AtanDown ^ 2)) * q11EdgeS005G023082P07AtanH4)) = q11EdgeS005G023082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P07AtanDown ^ 2) 3 2 q11EdgeS005G023082P07AtanH4 q11EdgeS005G023082P07AtanH3 q11EdgeS005G023082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_959f055b92e9b094 : q11EdgeS005G023082P07AtanH2 = N3.frac (2106320750935170373403254536492001085325968885430954357579318641506479413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G023082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P07AtanH2_exact : hsum (-q11EdgeS005G023082P07AtanDown ^ 2) 2 4 = q11EdgeS005G023082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G023082P07AtanDown = N3.frac (62479949619) (549755813888) := by simp only [q11EdgeS005G023082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62479949619 : Int) * (62479949619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903744104392778245161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P07AtanDown ^ 2) = (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) := pow_two q11EdgeS005G023082P07AtanDown
  have hBridge8 : (q11EdgeS005G023082P07AtanDown ^ 2) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P07AtanDown ^ 2)) = N3.frac (-3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P07AtanH2 = N3.frac (2106320750935170373403254536492001085325968885430954357579318641506479413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_959f055b92e9b094
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P07AtanH3 = N3.frac (994794912631373858426354598185341913427062515191) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e8716131ae1d66bf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3903744104392778245161 : Int) * (994794912631373858426354598185341913427062515191 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3883424775264654625330053817864550805794535599504940282147763884740751 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P07AtanDown ^ 2)) * q11EdgeS005G023082P07AtanH3) = N3.frac (-3883424775264654625330053817864550805794535599504940282147763884740751) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3883424775264654625330053817864550805794535599504940282147763884740751 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2106320750935170373403254536492001085325968885430954357579318641506479413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082P07AtanDown ^ 2)) * q11EdgeS005G023082P07AtanH3)) = N3.frac (2106320750935170373403254536492001085325968885430954357579318641506479413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2106320750935170373403254536492001085325968885430954357579318641506479413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2106320750935170373403254536492001085325968885430954357579318641506479413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082P07AtanDown ^ 2)) * q11EdgeS005G023082P07AtanH3)) = q11EdgeS005G023082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P07AtanDown ^ 2) 2 3 q11EdgeS005G023082P07AtanH3 q11EdgeS005G023082P07AtanH2 q11EdgeS005G023082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_86c0d771b73dc99c : q11EdgeS005G023082P07AtanH1 = N3.frac (3187656641600161156202767264953501616338966420342046286626242952501132035788272151003222385945481) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G023082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P07AtanH1_exact : hsum (-q11EdgeS005G023082P07AtanDown ^ 2) 1 5 = q11EdgeS005G023082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G023082P07AtanDown = N3.frac (62479949619) (549755813888) := by simp only [q11EdgeS005G023082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62479949619 : Int) * (62479949619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903744104392778245161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P07AtanDown ^ 2) = (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) := pow_two q11EdgeS005G023082P07AtanDown
  have hBridge8 : (q11EdgeS005G023082P07AtanDown ^ 2) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P07AtanDown ^ 2)) = N3.frac (-3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P07AtanH1 = N3.frac (3187656641600161156202767264953501616338966420342046286626242952501132035788272151003222385945481) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_86c0d771b73dc99c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P07AtanH2 = N3.frac (2106320750935170373403254536492001085325968885430954357579318641506479413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_959f055b92e9b094
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3903744104392778245161 : Int) * (2106320750935170373403254536492001085325968885430954357579318641506479413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-8222537213423340799706949280183789504252392577796181058975030170917699562173100393249313370493 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P07AtanDown ^ 2)) * q11EdgeS005G023082P07AtanH2) = N3.frac (-8222537213423340799706949280183789504252392577796181058975030170917699562173100393249313370493) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-8222537213423340799706949280183789504252392577796181058975030170917699562173100393249313370493 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3187656641600161156202767264953501616338966420342046286626242952501132035788272151003222385945481 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082P07AtanDown ^ 2)) * q11EdgeS005G023082P07AtanH2)) = N3.frac (3187656641600161156202767264953501616338966420342046286626242952501132035788272151003222385945481) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3187656641600161156202767264953501616338966420342046286626242952501132035788272151003222385945481 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3187656641600161156202767264953501616338966420342046286626242952501132035788272151003222385945481 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082P07AtanDown ^ 2)) * q11EdgeS005G023082P07AtanH2)) = q11EdgeS005G023082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P07AtanDown ^ 2) 1 4 q11EdgeS005G023082P07AtanH2 q11EdgeS005G023082P07AtanH1 q11EdgeS005G023082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9df5fd115c2908ea : q11EdgeS005G023082P07AtanH0 = N3.frac (966717500738668263650275583484540458321978694914271257508033034543500338327021995292344485834047382584941339848827257093) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G023082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P07AtanH0_exact : hsum (-q11EdgeS005G023082P07AtanDown ^ 2) 0 6 = q11EdgeS005G023082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G023082P07AtanDown = N3.frac (62479949619) (549755813888) := by simp only [q11EdgeS005G023082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62479949619 : Int) * (62479949619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903744104392778245161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P07AtanDown ^ 2) = (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) := pow_two q11EdgeS005G023082P07AtanDown
  have hBridge8 : (q11EdgeS005G023082P07AtanDown ^ 2) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P07AtanDown ^ 2)) = N3.frac (-3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P07AtanH0 = N3.frac (966717500738668263650275583484540458321978694914271257508033034543500338327021995292344485834047382584941339848827257093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9df5fd115c2908ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P07AtanH1 = N3.frac (3187656641600161156202767264953501616338966420342046286626242952501132035788272151003222385945481) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_86c0d771b73dc99c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3903744104392778245161 : Int) * (3187656641600161156202767264953501616338966420342046286626242952501132035788272151003222385945481 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-4147931940491704140279964582998185835186080709997348390212914937114246122669274172903034686316938804533973832332689147 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P07AtanDown ^ 2)) * q11EdgeS005G023082P07AtanH1) = N3.frac (-4147931940491704140279964582998185835186080709997348390212914937114246122669274172903034686316938804533973832332689147) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-4147931940491704140279964582998185835186080709997348390212914937114246122669274172903034686316938804533973832332689147 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (966717500738668263650275583484540458321978694914271257508033034543500338327021995292344485834047382584941339848827257093 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082P07AtanDown ^ 2)) * q11EdgeS005G023082P07AtanH1)) = N3.frac (966717500738668263650275583484540458321978694914271257508033034543500338327021995292344485834047382584941339848827257093) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (966717500738668263650275583484540458321978694914271257508033034543500338327021995292344485834047382584941339848827257093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (966717500738668263650275583484540458321978694914271257508033034543500338327021995292344485834047382584941339848827257093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082P07AtanDown ^ 2)) * q11EdgeS005G023082P07AtanH1)) = q11EdgeS005G023082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P07AtanDown ^ 2) 0 5 q11EdgeS005G023082P07AtanH1 q11EdgeS005G023082P07AtanH0 q11EdgeS005G023082P07AtanH1_exact hBridge33
theorem q11EdgeS005G023082P07AtanP0_exact : (q11EdgeS005G023082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G023082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G023082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_211fb34f1cbfe18d : q11EdgeS005G023082P07AtanP1 = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G023082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P07AtanP1_exact : (q11EdgeS005G023082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G023082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G023082P07AtanP1 = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_211fb34f1cbfe18d
  have hBridge2 : q11EdgeS005G023082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P07AtanDown = N3.frac (62479949619) (549755813888) := by simp only [q11EdgeS005G023082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62479949619 : Int) * (62479949619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903744104392778245161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P07AtanDown ^ 2) = (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) := pow_two q11EdgeS005G023082P07AtanDown
  have hBridge10 : (q11EdgeS005G023082P07AtanDown ^ 2) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3903744104392778245161 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903744104392778245161 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P07AtanP0 * (q11EdgeS005G023082P07AtanDown ^ 2)) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3903744104392778245161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3903744104392778245161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P07AtanP0 * (q11EdgeS005G023082P07AtanDown ^ 2)) = q11EdgeS005G023082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P07AtanDown ^ 2) 0 q11EdgeS005G023082P07AtanP0 q11EdgeS005G023082P07AtanP1 q11EdgeS005G023082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3da64c4c109c24e4 : q11EdgeS005G023082P07AtanP2 = N3.frac (15239218032581374333607715311359754619915921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G023082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P07AtanP2_exact : (q11EdgeS005G023082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G023082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G023082P07AtanP2 = N3.frac (15239218032581374333607715311359754619915921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3da64c4c109c24e4
  have hBridge2 : q11EdgeS005G023082P07AtanP1 = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_211fb34f1cbfe18d
  have hBridge3 : q11EdgeS005G023082P07AtanDown = N3.frac (62479949619) (549755813888) := by simp only [q11EdgeS005G023082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62479949619 : Int) * (62479949619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903744104392778245161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P07AtanDown ^ 2) = (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) := pow_two q11EdgeS005G023082P07AtanDown
  have hBridge10 : (q11EdgeS005G023082P07AtanDown ^ 2) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3903744104392778245161 : Int) * (3903744104392778245161 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (15239218032581374333607715311359754619915921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P07AtanP1 * (q11EdgeS005G023082P07AtanDown ^ 2)) = N3.frac (15239218032581374333607715311359754619915921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15239218032581374333607715311359754619915921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (15239218032581374333607715311359754619915921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P07AtanP1 * (q11EdgeS005G023082P07AtanDown ^ 2)) = q11EdgeS005G023082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P07AtanDown ^ 2) 1 q11EdgeS005G023082P07AtanP1 q11EdgeS005G023082P07AtanP2 q11EdgeS005G023082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_59e3d78d52b0a24e : q11EdgeS005G023082P07AtanP3 = N3.frac (59490007550245653271501226829319250526549892727849921991745108281) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G023082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P07AtanP3_exact : (q11EdgeS005G023082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G023082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G023082P07AtanP3 = N3.frac (59490007550245653271501226829319250526549892727849921991745108281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_59e3d78d52b0a24e
  have hBridge2 : q11EdgeS005G023082P07AtanP2 = N3.frac (15239218032581374333607715311359754619915921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3da64c4c109c24e4
  have hBridge3 : q11EdgeS005G023082P07AtanDown = N3.frac (62479949619) (549755813888) := by simp only [q11EdgeS005G023082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62479949619 : Int) * (62479949619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903744104392778245161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P07AtanDown ^ 2) = (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) := pow_two q11EdgeS005G023082P07AtanDown
  have hBridge10 : (q11EdgeS005G023082P07AtanDown ^ 2) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15239218032581374333607715311359754619915921 : Int) * (3903744104392778245161 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (59490007550245653271501226829319250526549892727849921991745108281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P07AtanP2 * (q11EdgeS005G023082P07AtanDown ^ 2)) = N3.frac (59490007550245653271501226829319250526549892727849921991745108281) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59490007550245653271501226829319250526549892727849921991745108281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (59490007550245653271501226829319250526549892727849921991745108281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P07AtanP2 * (q11EdgeS005G023082P07AtanDown ^ 2)) = q11EdgeS005G023082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P07AtanDown ^ 2) 2 q11EdgeS005G023082P07AtanP2 q11EdgeS005G023082P07AtanP3 q11EdgeS005G023082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6d8d9471382ff413 : q11EdgeS005G023082P07AtanP4 = N3.frac (232233766244553333480451353690169949142796666484230601677492590835283710782617109278241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G023082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P07AtanP4_exact : (q11EdgeS005G023082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G023082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G023082P07AtanP4 = N3.frac (232233766244553333480451353690169949142796666484230601677492590835283710782617109278241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6d8d9471382ff413
  have hBridge2 : q11EdgeS005G023082P07AtanP3 = N3.frac (59490007550245653271501226829319250526549892727849921991745108281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_59e3d78d52b0a24e
  have hBridge3 : q11EdgeS005G023082P07AtanDown = N3.frac (62479949619) (549755813888) := by simp only [q11EdgeS005G023082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62479949619 : Int) * (62479949619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903744104392778245161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P07AtanDown ^ 2) = (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) := pow_two q11EdgeS005G023082P07AtanDown
  have hBridge10 : (q11EdgeS005G023082P07AtanDown ^ 2) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59490007550245653271501226829319250526549892727849921991745108281 : Int) * (3903744104392778245161 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (232233766244553333480451353690169949142796666484230601677492590835283710782617109278241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P07AtanP3 * (q11EdgeS005G023082P07AtanDown ^ 2)) = N3.frac (232233766244553333480451353690169949142796666484230601677492590835283710782617109278241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (232233766244553333480451353690169949142796666484230601677492590835283710782617109278241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (232233766244553333480451353690169949142796666484230601677492590835283710782617109278241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P07AtanP3 * (q11EdgeS005G023082P07AtanDown ^ 2)) = q11EdgeS005G023082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P07AtanDown ^ 2) 3 q11EdgeS005G023082P07AtanP3 q11EdgeS005G023082P07AtanP4 q11EdgeS005G023082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8d7d87c18f1e3aaf : q11EdgeS005G023082P07AtanP5 = N3.frac (906581195818105668860523306725544092924824235178833911140400890183063943833744893157221601366346071260841801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G023082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P07AtanP5_exact : (q11EdgeS005G023082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G023082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G023082P07AtanP5 = N3.frac (906581195818105668860523306725544092924824235178833911140400890183063943833744893157221601366346071260841801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8d7d87c18f1e3aaf
  have hBridge2 : q11EdgeS005G023082P07AtanP4 = N3.frac (232233766244553333480451353690169949142796666484230601677492590835283710782617109278241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6d8d9471382ff413
  have hBridge3 : q11EdgeS005G023082P07AtanDown = N3.frac (62479949619) (549755813888) := by simp only [q11EdgeS005G023082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62479949619 : Int) * (62479949619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903744104392778245161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P07AtanDown ^ 2) = (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) := pow_two q11EdgeS005G023082P07AtanDown
  have hBridge10 : (q11EdgeS005G023082P07AtanDown ^ 2) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (232233766244553333480451353690169949142796666484230601677492590835283710782617109278241 : Int) * (3903744104392778245161 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (906581195818105668860523306725544092924824235178833911140400890183063943833744893157221601366346071260841801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P07AtanP4 * (q11EdgeS005G023082P07AtanDown ^ 2)) = N3.frac (906581195818105668860523306725544092924824235178833911140400890183063943833744893157221601366346071260841801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (906581195818105668860523306725544092924824235178833911140400890183063943833744893157221601366346071260841801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (906581195818105668860523306725544092924824235178833911140400890183063943833744893157221601366346071260841801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P07AtanP4 * (q11EdgeS005G023082P07AtanDown ^ 2)) = q11EdgeS005G023082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P07AtanDown ^ 2) 4 q11EdgeS005G023082P07AtanP4 q11EdgeS005G023082P07AtanP5 q11EdgeS005G023082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0ee256453eaf92b1 : q11EdgeS005G023082P07AtanP6 = N3.frac (3539060998328284832452640713350728805831110881187624245197506237876492221332114910803883957224550757167150716482951401292414774961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G023082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P07AtanP6_exact : (q11EdgeS005G023082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G023082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G023082P07AtanP6 = N3.frac (3539060998328284832452640713350728805831110881187624245197506237876492221332114910803883957224550757167150716482951401292414774961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0ee256453eaf92b1
  have hBridge2 : q11EdgeS005G023082P07AtanP5 = N3.frac (906581195818105668860523306725544092924824235178833911140400890183063943833744893157221601366346071260841801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8d7d87c18f1e3aaf
  have hBridge3 : q11EdgeS005G023082P07AtanDown = N3.frac (62479949619) (549755813888) := by simp only [q11EdgeS005G023082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62479949619 : Int) * (62479949619 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3903744104392778245161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P07AtanDown ^ 2) = (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanDown) := pow_two q11EdgeS005G023082P07AtanDown
  have hBridge10 : (q11EdgeS005G023082P07AtanDown ^ 2) = N3.frac (3903744104392778245161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (906581195818105668860523306725544092924824235178833911140400890183063943833744893157221601366346071260841801 : Int) * (3903744104392778245161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3539060998328284832452640713350728805831110881187624245197506237876492221332114910803883957224550757167150716482951401292414774961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P07AtanP5 * (q11EdgeS005G023082P07AtanDown ^ 2)) = N3.frac (3539060998328284832452640713350728805831110881187624245197506237876492221332114910803883957224550757167150716482951401292414774961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3539060998328284832452640713350728805831110881187624245197506237876492221332114910803883957224550757167150716482951401292414774961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3539060998328284832452640713350728805831110881187624245197506237876492221332114910803883957224550757167150716482951401292414774961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P07AtanP5 * (q11EdgeS005G023082P07AtanDown ^ 2)) = q11EdgeS005G023082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P07AtanDown ^ 2) 5 q11EdgeS005G023082P07AtanP5 q11EdgeS005G023082P07AtanP6 q11EdgeS005G023082P07AtanP5_exact hBridge19
def q11EdgeS005G023082P07AtanSeries : QI := ⟨((237313948649524877968047987115389759291926854329752846847513276360219374102792652873066775221366244472739531684690753925562928815679289015158995123997794109 : Rat) / (5005 * 2 ^ 507)), ((237313948651602410109283952009535368907219454419373642543467141781668835261384648350474815530596762869287025591786500983051377364018241201700743210497450179 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G023082P07AtanShifted : QI := ⟨((151326901913163318832733059296431223971229434620679694131752357618677822257261759831915474826471284053251082179637951864870625298678091125362401544353839130507481633863853 : Rat) / (477313995361328125 * 2 ^ 507)), ((151326901913361447737393573160298811436792050009263490520076135292573323411715664103943935087297319467316244081020723766642704060127755457793536057229702404910642147542867 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G023082P07AtanPositive : QI := ⟨((162819324465497288834505415390392899404807244884561468218636190101749283388749581835300394715489781111658864778542170851551594109627725436942571961143438656063274406983853 : Rat) / (477313995361328125 * 2 ^ 507)), ((162819324465695417740165887749897705501926013497792611638017358732703228102246691264636054051694563849160963130858240501525588633654198738819576369588891554015745789839187 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G023082P07AtanValue : QI := ⟨((-447572927421 : Rat) / 549755813888), ((-111893231855 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_9c12588f3a5d9d3f : q11EdgeS005G023082P07AtanSeries.lo = N3.frac (237313948649524877968047987115389759291926854329752846847513276360219374102792652873066775221366244472739531684690753925562928815679289015158995123997794109) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba259766fdca76df : q11EdgeS005G023082P07AtanSeries.hi = N3.frac (237313948651602410109283952009535368907219454419373642543467141781668835261384648350474815530596762869287025591786500983051377364018241201700743210497450179) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P07AtanSeries_exact : atser q11EdgeS005G023082P07AtanRatio = q11EdgeS005G023082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G023082P07AtanRatio q11EdgeS005G023082P07AtanDown q11EdgeS005G023082P07AtanUp q11EdgeS005G023082P07AtanH0 q11EdgeS005G023082P07AtanP6 q11EdgeS005G023082P07AtanSeries
    q11EdgeS005G023082P07AtanDown_exact q11EdgeS005G023082P07AtanUp_exact q11EdgeS005G023082P07AtanH0_exact q11EdgeS005G023082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P07AtanDown = N3.frac (62479949619) (549755813888) := by simp only [q11EdgeS005G023082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082P07AtanUp = N3.frac (124959899239) (1099511627776) := by simp only [q11EdgeS005G023082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082P07AtanH0 = N3.frac (966717500738668263650275583484540458321978694914271257508033034543500338327021995292344485834047382584941339848827257093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9df5fd115c2908ea
  have hBridge7 : q11EdgeS005G023082P07AtanP6 = N3.frac (3539060998328284832452640713350728805831110881187624245197506237876492221332114910803883957224550757167150716482951401292414774961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0ee256453eaf92b1
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (62479949619 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G023082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (62479949619 : Int) * (966717500738668263650275583484540458321978694914271257508033034543500338327021995292344485834047382584941339848827257093 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (60400460741957588398023427491579916301324398138635039693201679486065587802581789012170538651303739658765952901825084099404600397567 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanH0) = N3.frac (60400460741957588398023427491579916301324398138635039693201679486065587802581789012170538651303739658765952901825084099404600397567) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (62479949619 : Int) * (3539060998328284832452640713350728805831110881187624245197506237876492221332114910803883957224550757167150716482951401292414774961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (221120352874119079554322847973661756465259841279405457726243092446961463533275936693745348436912282377711879927634556425175526626414502689859 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanP6) = N3.frac (221120352874119079554322847973661756465259841279405457726243092446961463533275936693745348436912282377711879927634556425175526626414502689859) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (221120352874119079554322847973661756465259841279405457726243092446961463533275936693745348436912282377711879927634556425175526626414502689859 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (221120352874119079554322847973661756465259841279405457726243092446961463533275936693745348436912282377711879927634556425175526626414502689859 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanP6) / (13 : Rat)) = N3.frac (221120352874119079554322847973661756465259841279405457726243092446961463533275936693745348436912282377711879927634556425175526626414502689859) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((60400460741957588398023427491579916301324398138635039693201679486065587802581789012170538651303739658765952901825084099404600397567 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (221120352874119079554322847973661756465259841279405457726243092446961463533275936693745348436912282377711879927634556425175526626414502689859 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (237313948649524877968047987115389759291926854329752846847513276360219374102792652873066775221366244472739531684690753925562928815679289015158995123997794109 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanH0) - ((q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanP6) / (13 : Rat))) = N3.frac (237313948649524877968047987115389759291926854329752846847513276360219374102792652873066775221366244472739531684690753925562928815679289015158995123997794109) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((60400460741957588398023427491579916301324398138635039693201679486065587802581789012170538651303739658765952901825084099404600397567 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (221120352874119079554322847973661756465259841279405457726243092446961463533275936693745348436912282377711879927634556425175526626414502689859 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (237313948649695140639761058806646587884866573882231096925298418562668581283976813199987397692620428391035954142121592073107207424126674170661334291068985539 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanH0) + ((q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanP6) / (13 : Rat))) = N3.frac (237313948649695140639761058806646587884866573882231096925298418562668581283976813199987397692620428391035954142121592073107207424126674170661334291068985539) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((124959899239 : Int) * 549755813888 - (62479949619 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G023082P07AtanUp - q11EdgeS005G023082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((237313948649695140639761058806646587884866573882231096925298418562668581283976813199987397692620428391035954142121592073107207424126674170661334291068985539 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (237313948651602410109283952009535368907219454419373642543467141781668835261384648350474815530596762869287025591786500983051377364018241201700743210497450179 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanH0) + ((q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G023082P07AtanUp - q11EdgeS005G023082P07AtanDown)) = N3.frac (237313948651602410109283952009535368907219454419373642543467141781668835261384648350474815530596762869287025591786500983051377364018241201700743210497450179) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G023082P07AtanSeries.lo = N3.frac (237313948649524877968047987115389759291926854329752846847513276360219374102792652873066775221366244472739531684690753925562928815679289015158995123997794109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c12588f3a5d9d3f
  have hBridge52 : q11EdgeS005G023082P07AtanSeries.hi = N3.frac (237313948651602410109283952009535368907219454419373642543467141781668835261384648350474815530596762869287025591786500983051377364018241201700743210497450179) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba259766fdca76df
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (237313948649524877968047987115389759291926854329752846847513276360219374102792652873066775221366244472739531684690753925562928815679289015158995123997794109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (237313948649524877968047987115389759291926854329752846847513276360219374102792652873066775221366244472739531684690753925562928815679289015158995123997794109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanH0) - ((q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanP6) / (13 : Rat))) = q11EdgeS005G023082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (237313948651602410109283952009535368907219454419373642543467141781668835261384648350474815530596762869287025591786500983051377364018241201700743210497450179 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (237313948651602410109283952009535368907219454419373642543467141781668835261384648350474815530596762869287025591786500983051377364018241201700743210497450179 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanH0) + ((q11EdgeS005G023082P07AtanDown * q11EdgeS005G023082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G023082P07AtanUp - q11EdgeS005G023082P07AtanDown)) = q11EdgeS005G023082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_794ed4dfe6229068 : q11EdgeS005G023082P07AtanShifted.lo = N3.frac (151326901913163318832733059296431223971229434620679694131752357618677822257261759831915474826471284053251082179637951864870625298678091125362401544353839130507481633863853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab252828e168fb31 : q11EdgeS005G023082P07AtanShifted.hi = N3.frac (151326901913361447737393573160298811436792050009263490520076135292573323411715664103943935087297319467316244081020723766642704060127755457793536057229702404910642147542867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P07AtanShifted_exact : atanS q11EdgeS005G023082P07AtanReduced = q11EdgeS005G023082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G023082P07AtanReduced q11EdgeS005G023082P07AtanRatio q11EdgeS005G023082P07AtanIndex q11EdgeS005G023082P07AtanSeries q11EdgeS005G023082P07AtanShifted
    q11EdgeS005G023082P07AtanIndex_exact q11EdgeS005G023082P07AtanRatio_exact q11EdgeS005G023082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082P07AtanSeries.lo = N3.frac (237313948649524877968047987115389759291926854329752846847513276360219374102792652873066775221366244472739531684690753925562928815679289015158995123997794109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c12588f3a5d9d3f
  have hBridge9 : q11EdgeS005G023082P07AtanSeries.hi = N3.frac (237313948651602410109283952009535368907219454419373642543467141781668835261384648350474815530596762869287025591786500983051377364018241201700743210497450179) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba259766fdca76df
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (237313948649524877968047987115389759291926854329752846847513276360219374102792652873066775221366244472739531684690753925562928815679289015158995123997794109 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (151326901913163318832733059296431223971229434620679694131752357618677822257261759831915474826471284053251082179637951864870625298678091125362401544353839130507481633863853 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G023082P07AtanSeries.lo) = N3.frac (151326901913163318832733059296431223971229434620679694131752357618677822257261759831915474826471284053251082179637951864870625298678091125362401544353839130507481633863853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (237313948651602410109283952009535368907219454419373642543467141781668835261384648350474815530596762869287025591786500983051377364018241201700743210497450179 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (151326901913361447737393573160298811436792050009263490520076135292573323411715664103943935087297319467316244081020723766642704060127755457793536057229702404910642147542867 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G023082P07AtanSeries.hi) = N3.frac (151326901913361447737393573160298811436792050009263490520076135292573323411715664103943935087297319467316244081020723766642704060127755457793536057229702404910642147542867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G023082P07AtanShifted.lo = N3.frac (151326901913163318832733059296431223971229434620679694131752357618677822257261759831915474826471284053251082179637951864870625298678091125362401544353839130507481633863853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_794ed4dfe6229068
  have hBridge21 : q11EdgeS005G023082P07AtanShifted.hi = N3.frac (151326901913361447737393573160298811436792050009263490520076135292573323411715664103943935087297319467316244081020723766642704060127755457793536057229702404910642147542867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab252828e168fb31
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (151326901913163318832733059296431223971229434620679694131752357618677822257261759831915474826471284053251082179637951864870625298678091125362401544353839130507481633863853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (151326901913163318832733059296431223971229434620679694131752357618677822257261759831915474826471284053251082179637951864870625298678091125362401544353839130507481633863853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G023082P07AtanSeries.lo) = q11EdgeS005G023082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (151326901913361447737393573160298811436792050009263490520076135292573323411715664103943935087297319467316244081020723766642704060127755457793536057229702404910642147542867 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (151326901913361447737393573160298811436792050009263490520076135292573323411715664103943935087297319467316244081020723766642704060127755457793536057229702404910642147542867 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G023082P07AtanSeries.hi) = q11EdgeS005G023082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G023082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4a6abdf654d8383d : q11EdgeS005G023082P07AtanPositive.lo = N3.frac (162819324465497288834505415390392899404807244884561468218636190101749283388749581835300394715489781111658864778542170851551594109627725436942571961143438656063274406983853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc6fdeda63325f09 : q11EdgeS005G023082P07AtanPositive.hi = N3.frac (162819324465695417740165887749897705501926013497792611638017358732703228102246691264636054051694563849160963130858240501525588633654198738819576369588891554015745789839187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P07AtanPositive_exact : atanP q11EdgeS005G023082P07AtanMagnitude = q11EdgeS005G023082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G023082P07AtanMagnitude q11EdgeS005G023082P07AtanReduced q11EdgeS005G023082P07AtanShifted q11EdgeS005G023082P07AtanPositive
    q11EdgeS005G023082P07AtanReduced_exact q11EdgeS005G023082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P07AtanMagnitude = N3.frac (3536450828578846825973) (3338853495543750000000) := by simp only [q11EdgeS005G023082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3338853495543750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 3338853495543750000000 < (3536450828578846825973 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G023082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G023082P07AtanShifted.lo = N3.frac (151326901913163318832733059296431223971229434620679694131752357618677822257261759831915474826471284053251082179637951864870625298678091125362401544353839130507481633863853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_794ed4dfe6229068
  have hBridge24 : q11EdgeS005G023082P07AtanShifted.hi = N3.frac (151326901913361447737393573160298811436792050009263490520076135292573323411715664103943935087297319467316244081020723766642704060127755457793536057229702404910642147542867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab252828e168fb31
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (151326901913361447737393573160298811436792050009263490520076135292573323411715664103943935087297319467316244081020723766642704060127755457793536057229702404910642147542867 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (162819324465497288834505415390392899404807244884561468218636190101749283388749581835300394715489781111658864778542170851551594109627725436942571961143438656063274406983853 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G023082P07AtanShifted.hi) = N3.frac (162819324465497288834505415390392899404807244884561468218636190101749283388749581835300394715489781111658864778542170851551594109627725436942571961143438656063274406983853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (151326901913163318832733059296431223971229434620679694131752357618677822257261759831915474826471284053251082179637951864870625298678091125362401544353839130507481633863853 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (162819324465695417740165887749897705501926013497792611638017358732703228102246691264636054051694563849160963130858240501525588633654198738819576369588891554015745789839187 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G023082P07AtanShifted.lo) = N3.frac (162819324465695417740165887749897705501926013497792611638017358732703228102246691264636054051694563849160963130858240501525588633654198738819576369588891554015745789839187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G023082P07AtanPositive.lo = N3.frac (162819324465497288834505415390392899404807244884561468218636190101749283388749581835300394715489781111658864778542170851551594109627725436942571961143438656063274406983853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a6abdf654d8383d
  have hBridge46 : q11EdgeS005G023082P07AtanPositive.hi = N3.frac (162819324465695417740165887749897705501926013497792611638017358732703228102246691264636054051694563849160963130858240501525588633654198738819576369588891554015745789839187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc6fdeda63325f09
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (162819324465497288834505415390392899404807244884561468218636190101749283388749581835300394715489781111658864778542170851551594109627725436942571961143438656063274406983853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (162819324465497288834505415390392899404807244884561468218636190101749283388749581835300394715489781111658864778542170851551594109627725436942571961143438656063274406983853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G023082P07AtanShifted.hi) = q11EdgeS005G023082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (162819324465695417740165887749897705501926013497792611638017358732703228102246691264636054051694563849160963130858240501525588633654198738819576369588891554015745789839187 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (162819324465695417740165887749897705501926013497792611638017358732703228102246691264636054051694563849160963130858240501525588633654198738819576369588891554015745789839187 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G023082P07AtanShifted.lo) = q11EdgeS005G023082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G023082P07AtanValue_exact : atanI q11EdgeS005G023082P07AtanArgument = q11EdgeS005G023082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G023082P07AtanArgument q11EdgeS005G023082P07AtanMagnitude q11EdgeS005G023082P07AtanPositive q11EdgeS005G023082P07AtanValue
    q11EdgeS005G023082P07AtanMagnitude_exact q11EdgeS005G023082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P07AtanArgument = N3.frac (-3536450828578846825973) (3338853495543750000000) := by simp only [q11EdgeS005G023082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (3338853495543750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-3536450828578846825973 : Int) * 1 < (0 : Int) * 3338853495543750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P07AtanPositive.lo = N3.frac (162819324465497288834505415390392899404807244884561468218636190101749283388749581835300394715489781111658864778542170851551594109627725436942571961143438656063274406983853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a6abdf654d8383d
  have hBridge10 : q11EdgeS005G023082P07AtanPositive.hi = N3.frac (162819324465695417740165887749897705501926013497792611638017358732703228102246691264636054051694563849160963130858240501525588633654198738819576369588891554015745789839187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc6fdeda63325f09
  have hBridge11 : (-q11EdgeS005G023082P07AtanPositive.hi) = N3.frac (-162819324465695417740165887749897705501926013497792611638017358732703228102246691264636054051694563849160963130858240501525588633654198738819576369588891554015745789839187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (162819324465695417740165887749897705501926013497792611638017358732703228102246691264636054051694563849160963130858240501525588633654198738819576369588891554015745789839187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-895145854842 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (-162819324465695417740165887749897705501926013497792611638017358732703228102246691264636054051694563849160963130858240501525588633654198738819576369588891554015745789839187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 74209659802340344258740266749648079579692877765088244328505010685066676325080395067070358302176038932530218095562773285022623819651730866372228264897117079296700357541888 rfl
  have hInt14 : (-162819324465695417740165887749897705501926013497792611638017358732703228102246691264636054051694563849160963130858240501525588633654198738819576369588891554015745789839187 : Int) * 1099511627776 < ((-895145854842 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 125782039325103382052490378179821326631785313646600467480136020776373138750669069620316931884483510707852934419799020604151355294266193843489945570366882920703299642458111 rfl
  have hBridge15 : (rdn (-q11EdgeS005G023082P07AtanPositive.hi)) = N3.frac (-895145854842) 1099511627776 := root129_rdn_cert (-895145854842 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G023082P07AtanPositive.lo) = N3.frac (-162819324465497288834505415390392899404807244884561468218636190101749283388749581835300394715489781111658864778542170851551594109627725436942571961143438656063274406983853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (162819324465497288834505415390392899404807244884561468218636190101749283388749581835300394715489781111658864778542170851551594109627725436942571961143438656063274406983853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-895145854840 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (-162819324465497288834505415390392899404807244884561468218636190101749283388749581835300394715489781111658864778542170851551594109627725436942571961143438656063274406983853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 92062996247120122327694438958485494902687358334898880541185150849143607368980173412415385902873968862836346065698254577106646569124359429097931962891344724622685421699071 rfl
  have hInt19 : (-162819324465497288834505415390392899404807244884561468218636190101749283388749581835300394715489781111658864778542170851551594109627725436942571961143438656063274406983853 : Int) * 1099511627776 ≤ (-895145854840 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 107928702880323603983536205970983911308790833076789831267455880612296207706769291274971904283785580777546806449663539312067332544793565280764241872372655275377314578300928 rfl
  have hBridge20 : (rup (-q11EdgeS005G023082P07AtanPositive.lo)) = N3.frac (-895145854840) 1099511627776 := root129_rup_cert (-895145854840 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G023082P07AtanValue.lo = N3.frac (-447572927421) (549755813888) := by simp only [q11EdgeS005G023082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G023082P07AtanValue.hi = N3.frac (-111893231855) (137438953472) := by simp only [q11EdgeS005G023082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-895145854842 : Int) * 549755813888 = (-447572927421 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G023082P07AtanPositive.hi)) = q11EdgeS005G023082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-895145854840 : Int) * 137438953472 = (-111893231855 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G023082P07AtanPositive.lo)) = q11EdgeS005G023082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G023082P07 : EV := ⟨⟨((20487823405 : Rat) / 549755813888), ((1280488965 : Rat) / 34359738368)⟩, ⟨((207730324157 : Rat) / 1099511627776), ((207730324233 : Rat) / 1099511627776)⟩, ⟨((-447572927421 : Rat) / 549755813888), ((-111893231855 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G023082P07AtU_exact : edge q11EdgeS005G023082P07U q11EdgeS005G023082Y = q11EdgeS005G023082P07 := by
  refine q11Edge082_exact q11EdgeS005G023082P07U q11EdgeS005G023082Y q11EdgeS005G023082P07LogArgument q11EdgeS005G023082P07AtanArgument q11EdgeS005G023082P07LogValue q11EdgeS005G023082P07AtanValue q11EdgeS005G023082P07
    q11EdgeS005G023082P07LogArgument_exact q11EdgeS005G023082P07AtanArgument_exact q11EdgeS005G023082P07LogValue_exact q11EdgeS005G023082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P07U = N3.frac (-3536450828578846825973) (4026290643490312755625) := by simp only [q11EdgeS005G023082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (4026290643490312755625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-3536450828578846825973 : Int) * 1 < (0 : Int) * 4026290643490312755625 := by decide +kernel
  have hBridge19 : q11EdgeS005G023082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6442065029584500409 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6442065029584500409 ≤ (5342165592870000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G023082P07LogValue.lo = N3.frac (207730324157) (549755813888) := by simp only [q11EdgeS005G023082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G023082P07LogValue.hi = N3.frac (207730324233) (549755813888) := by simp only [q11EdgeS005G023082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (207730324157 : Int) * (1099511627776 : Int) = (207730324157 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P07LogValue.lo) = N3.frac (207730324157) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (207730324233 : Int) * (1099511627776 : Int) = (207730324233 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P07LogValue.hi) = N3.frac (207730324233) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G023082P07AtanValue.lo = N3.frac (-447572927421) (549755813888) := by simp only [q11EdgeS005G023082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G023082P07AtanValue.hi = N3.frac (-111893231855) (137438953472) := by simp only [q11EdgeS005G023082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((207730324233 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-891781303543 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P07LogValue.hi) - (1 : Rat)) = N3.frac (-891781303543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4026290643490312755625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4426953379323312276024579850240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-3536450828578846825973 : Int) * (-891781303543 : Int) * (4426953379323312276024579850240000 : Int) = (3153740729825766460621930009322339 : Int) * 4026290643490312755625 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P07LogValue.hi) - (1 : Rat))) = N3.frac (3153740729825766460621930009322339) (4426953379323312276024579850240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5342165592870000000 : Int) * (-447572927421 : Int) * (27668458620770701725153624064 : Int) = (-18679755415379437071002109375 : Int) * 6442065029584500409 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G023082Y * q11EdgeS005G023082P07AtanValue.lo) = N3.frac (-18679755415379437071002109375) (27668458620770701725153624064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4426953379323312276024579850240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4426953379323312276024579850240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3153740729825766460621930009322339 : Int) * 27668458620770701725153624064 + (-18679755415379437071002109375 : Int) * 4426953379323312276024579850240000) * (4426953379323312276024579850240000 : Int) = (164979863365056529261592509322339 : Int) * 4426953379323312276024579850240000 * 27668458620770701725153624064 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P07AtanValue.lo)) = N3.frac (164979863365056529261592509322339) (4426953379323312276024579850240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((207730324157 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-891781303619 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P07LogValue.lo) - (1 : Rat)) = N3.frac (-891781303619) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4026290643490312755625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4426953379323312276024579850240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-3536450828578846825973 : Int) * (-891781303619 : Int) * (4426953379323312276024579850240000 : Int) = (3153740730094536723593922368096287 : Int) * 4026290643490312755625 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P07LogValue.lo) - (1 : Rat))) = N3.frac (3153740730094536723593922368096287) (4426953379323312276024579850240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (6917114655192675431288406016 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5342165592870000000 : Int) * (-111893231855 : Int) * (6917114655192675431288406016 : Int) = (-4669938853834425350576953125 : Int) * 6442065029584500409 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G023082Y * q11EdgeS005G023082P07AtanValue.hi) = N3.frac (-4669938853834425350576953125) (6917114655192675431288406016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4426953379323312276024579850240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (6917114655192675431288406016 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4426953379323312276024579850240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3153740730094536723593922368096287 : Int) * 6917114655192675431288406016 + (-4669938853834425350576953125 : Int) * 4426953379323312276024579850240000) * (4426953379323312276024579850240000 : Int) = (164979863640504499224672368096287 : Int) * 4426953379323312276024579850240000 * 6917114655192675431288406016 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P07AtanValue.hi)) = N3.frac (164979863640504499224672368096287) (4426953379323312276024579850240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4426953379323312276024579850240000 : Nat) := by decide +kernel
  have hInt79 : (40975646810 : Int) * 4426953379323312276024579850240000 ≤ (164979863365056529261592509322339 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (164979863365056529261592509322339 : Int) * 1099511627776 < ((40975646810 : Int)+1) * 4426953379323312276024579850240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P07AtanValue.lo))) = N3.frac (40975646810) 1099511627776 := root129_rdn_cert (40975646810 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4426953379323312276024579850240000 : Nat) := by decide +kernel
  have hInt83 : ((40975646880 : Int)-1) * 4426953379323312276024579850240000 < (164979863640504499224672368096287 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (164979863640504499224672368096287 : Int) * 1099511627776 ≤ (40975646880 : Int) * 4426953379323312276024579850240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P07AtanValue.hi))) = N3.frac (40975646880) 1099511627776 := root129_rup_cert (40975646880 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G023082P07.g.lo = N3.frac (20487823405) (549755813888) := by simp only [q11EdgeS005G023082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (40975646810 : Int) * 549755813888 = (20487823405 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P07AtanValue.lo))) = q11EdgeS005G023082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G023082P07.g.hi = N3.frac (1280488965) (34359738368) := by simp only [q11EdgeS005G023082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (40975646880 : Int) * 34359738368 = (1280488965 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P07AtanValue.hi))) = q11EdgeS005G023082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G023082P07.l.lo = N3.frac (207730324157) (1099511627776) := by simp only [q11EdgeS005G023082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (207730324157 : Int) * 1099511627776 = (207730324157 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P07LogValue.lo) = q11EdgeS005G023082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G023082P07.l.hi = N3.frac (207730324233) (1099511627776) := by simp only [q11EdgeS005G023082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (207730324233 : Int) * 1099511627776 = (207730324233 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P07LogValue.hi) = q11EdgeS005G023082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G023082P07.a.lo = N3.frac (-447572927421) (549755813888) := by simp only [q11EdgeS005G023082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-447572927421 : Int) * 549755813888 = (-447572927421 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G023082P07AtanValue.lo = q11EdgeS005G023082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G023082P07.a.hi = N3.frac (-111893231855) (137438953472) := by simp only [q11EdgeS005G023082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-111893231855 : Int) * 137438953472 = (-111893231855 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G023082P07AtanValue.hi = q11EdgeS005G023082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G023082P07_exact : edge (q11EdgeS005G023082X - pinnedEdge 7) q11EdgeS005G023082Y = q11EdgeS005G023082P07 := by
  rw [q11EdgeS005G023082P07U_exact]
  exact q11EdgeS005G023082P07AtU_exact

end Li2Lean.P0.Q11Data
end
