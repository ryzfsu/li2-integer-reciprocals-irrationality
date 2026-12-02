/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G014.Coordinates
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

def q11EdgeS005G014082P07U : Rat := ((-11322853968159680797 : Rat) / 28458007248400000625)
def q11EdgeS005G014082P07LogArgument : Rat := ((1085479695312730789848321492011430555209 : Rat) / 809858176549986974875069060500000390625)
def q11EdgeS005G014082P07AtanArgument : Rat := ((-11322853968159680797 : Rat) / 30939823421093750000)
theorem q11EdgeS005G014082P07U_exact : q11EdgeS005G014082X - pinnedEdge 7 = q11EdgeS005G014082P07U := by
  have hBridge1 : q11EdgeS005G014082X = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28458007248400000625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((165539233490322559249 : Int) * 32 - (36 : Int) * 227664057987200005000) * (28458007248400000625 : Int) = (-11322853968159680797 : Int) * 227664057987200005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082X - pinnedEdge 7) = N3.frac (-11322853968159680797) (28458007248400000625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G014082P07U = N3.frac (-11322853968159680797) (28458007248400000625) := by simp only [q11EdgeS005G014082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (28458007248400000625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (28458007248400000625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-11322853968159680797 : Int) * 28458007248400000625 = (-11322853968159680797 : Int) * 28458007248400000625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G014082X - pinnedEdge 7) = q11EdgeS005G014082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G014082P07LogArgument_exact : q11EdgeS005G014082P07U ^ 2 + q11EdgeS005G014082Y ^ 2 = q11EdgeS005G014082P07LogArgument := by
  have hBridge1 : q11EdgeS005G014082P07U = N3.frac (-11322853968159680797) (28458007248400000625) := by simp only [q11EdgeS005G014082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28458007248400000625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (28458007248400000625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (809858176549986974875069060500000390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-11322853968159680797 : Int) * (-11322853968159680797 : Int) * (809858176549986974875069060500000390625 : Int) = (128207021984269429715875202948930555209 : Int) * 28458007248400000625 * 28458007248400000625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P07U * q11EdgeS005G014082P07U) = N3.frac (128207021984269429715875202948930555209) (809858176549986974875069060500000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P07U ^ 2) = (q11EdgeS005G014082P07U * q11EdgeS005G014082P07U) := pow_two q11EdgeS005G014082P07U
  have hBridge8 : (q11EdgeS005G014082P07U ^ 2) = N3.frac (128207021984269429715875202948930555209) (809858176549986974875069060500000390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2073236931967966655680176794880001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (49503717473750000 : Int) * (49503717473750000 : Int) * (2073236931967966655680176794880001 : Int) = (2450618043720861081939062500000000 : Int) * 45532811597440001 * 45532811597440001 := by decide +kernel
  have hBridge14 : (q11EdgeS005G014082Y * q11EdgeS005G014082Y) = N3.frac (2450618043720861081939062500000000) (2073236931967966655680176794880001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G014082Y ^ 2) = (q11EdgeS005G014082Y * q11EdgeS005G014082Y) := pow_two q11EdgeS005G014082Y
  have hBridge16 : (q11EdgeS005G014082Y ^ 2) = N3.frac (2450618043720861081939062500000000) (2073236931967966655680176794880001) := hBridge15.trans hBridge14
  have hInt17 : (809858176549986974875069060500000390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2073236931967966655680176794880001 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (809858176549986974875069060500000390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((128207021984269429715875202948930555209 : Int) * 2073236931967966655680176794880001 + (2450618043720861081939062500000000 : Int) * 809858176549986974875069060500000390625) * (809858176549986974875069060500000390625 : Int) = (1085479695312730789848321492011430555209 : Int) * 809858176549986974875069060500000390625 * 2073236931967966655680176794880001 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G014082P07U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = N3.frac (1085479695312730789848321492011430555209) (809858176549986974875069060500000390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082P07LogArgument = N3.frac (1085479695312730789848321492011430555209) (809858176549986974875069060500000390625) := by simp only [q11EdgeS005G014082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (809858176549986974875069060500000390625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (809858176549986974875069060500000390625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1085479695312730789848321492011430555209 : Int) * 809858176549986974875069060500000390625 = (1085479695312730789848321492011430555209 : Int) * 809858176549986974875069060500000390625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G014082P07U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = q11EdgeS005G014082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G014082P07AtanArgument_exact : q11EdgeS005G014082P07U / q11EdgeS005G014082Y = q11EdgeS005G014082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G014082P07U = N3.frac (-11322853968159680797) (28458007248400000625) := by simp only [q11EdgeS005G014082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (28458007248400000625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30939823421093750000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (49503717473750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-11322853968159680797 : Int) * 45532811597440001 * (30939823421093750000 : Int) = (-11322853968159680797 : Int) * 28458007248400000625 * (49503717473750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P07U / q11EdgeS005G014082Y) = N3.frac (-11322853968159680797) (30939823421093750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G014082P07AtanArgument = N3.frac (-11322853968159680797) (30939823421093750000) := by simp only [q11EdgeS005G014082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (30939823421093750000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (30939823421093750000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-11322853968159680797 : Int) * 30939823421093750000 = (-11322853968159680797 : Int) * 30939823421093750000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082P07U / q11EdgeS005G014082Y) = q11EdgeS005G014082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G014082P07LogK : Int := 1
def q11EdgeS005G014082P07LogDown : Rat := ((736855897285 : Rat) / 1099511627776)
def q11EdgeS005G014082P07LogUp : Rat := ((368427948643 : Rat) / 549755813888)
def q11EdgeS005G014082P07LogY : Rat := ((-362655730491 : Rat) / 1836367525061)
theorem q11EdgeS005G014082P07LogK_exact : logRed q11EdgeS005G014082P07LogArgument = q11EdgeS005G014082P07LogK := by
  have hBridge1 : q11EdgeS005G014082P07LogArgument = N3.frac (1085479695312730789848321492011430555209) (809858176549986974875069060500000390625) := by simp only [q11EdgeS005G014082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (809858176549986974875069060500000390625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-56264041964743866696221833433923729686 : Int) * 1085479695312730789848321492011430555209 + (75412556046698413390480769077550517799 : Int) * 809858176549986974875069060500000390625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G014082P07LogArgument.num = (1085479695312730789848321492011430555209 : Int) ∧ q11EdgeS005G014082P07LogArgument.den = (809858176549986974875069060500000390625 : Nat) := N3.canonical hInt2 (-56264041964743866696221833433923729686) (75412556046698413390480769077550517799) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1085479695312730789848321492011430555209 := by decide +kernel
  have hInt6 : (1085479695312730789848321492011430555209 : Nat) < 2 ^ (129 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1085479695312730789848321492011430555209 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 129 ≤ 809858176549986974875069060500000390625 := by decide +kernel
  have hInt9 : (809858176549986974875069060500000390625 : Nat) < 2 ^ (129 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 809858176549986974875069060500000390625 = 129 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (809858176549986974875069060500000390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (809858176549986974875069060500000390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1085479695312730789848321492011430555209 : Int) * 1 * (809858176549986974875069060500000390625 : Int) = (1085479695312730789848321492011430555209 : Int) * 809858176549986974875069060500000390625 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P07LogArgument / pow2z (0 : Int)) = N3.frac (1085479695312730789848321492011430555209) (809858176549986974875069060500000390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (809858176549986974875069060500000390625 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 809858176549986974875069060500000390625 < (1085479695312730789848321492011430555209 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G014082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 129 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G014082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G014082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1085479695312730789848321492011430555209 : Int) - (Nat.log2 809858176549986974875069060500000390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G014082P07LogArgument (0) he hBridge42
theorem q11EdgeS005G014082P07LogDown_exact : rdn (q11EdgeS005G014082P07LogArgument / pow2z q11EdgeS005G014082P07LogK) = q11EdgeS005G014082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G014082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G014082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P07LogArgument = N3.frac (1085479695312730789848321492011430555209) (809858176549986974875069060500000390625) := by simp only [q11EdgeS005G014082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (809858176549986974875069060500000390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1619716353099973949750138121000000781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1085479695312730789848321492011430555209 : Int) * 1 * (1619716353099973949750138121000000781250 : Int) = (1085479695312730789848321492011430555209 : Int) * 809858176549986974875069060500000390625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P07LogArgument / pow2z q11EdgeS005G014082P07LogK) = N3.frac (1085479695312730789848321492011430555209) (1619716353099973949750138121000000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1619716353099973949750138121000000781250 : Nat) := by decide +kernel
  have hInt17 : (736855897285 : Int) * 1619716353099973949750138121000000781250 ≤ (1085479695312730789848321492011430555209 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1085479695312730789848321492011430555209 : Int) * 1099511627776 < ((736855897285 : Int)+1) * 1619716353099973949750138121000000781250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G014082P07LogArgument / pow2z q11EdgeS005G014082P07LogK)) = N3.frac (736855897285) 1099511627776 := root129_rdn_cert (736855897285 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082P07LogDown = N3.frac (736855897285) (1099511627776) := by simp only [q11EdgeS005G014082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (736855897285 : Int) * 1099511627776 = (736855897285 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G014082P07LogArgument / pow2z q11EdgeS005G014082P07LogK)) = q11EdgeS005G014082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082P07LogUp_exact : rup (q11EdgeS005G014082P07LogArgument / pow2z q11EdgeS005G014082P07LogK) = q11EdgeS005G014082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G014082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G014082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P07LogArgument = N3.frac (1085479695312730789848321492011430555209) (809858176549986974875069060500000390625) := by simp only [q11EdgeS005G014082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (809858176549986974875069060500000390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1619716353099973949750138121000000781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1085479695312730789848321492011430555209 : Int) * 1 * (1619716353099973949750138121000000781250 : Int) = (1085479695312730789848321492011430555209 : Int) * 809858176549986974875069060500000390625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P07LogArgument / pow2z q11EdgeS005G014082P07LogK) = N3.frac (1085479695312730789848321492011430555209) (1619716353099973949750138121000000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1619716353099973949750138121000000781250 : Nat) := by decide +kernel
  have hInt17 : ((736855897286 : Int)-1) * 1619716353099973949750138121000000781250 < (1085479695312730789848321492011430555209 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1085479695312730789848321492011430555209 : Int) * 1099511627776 ≤ (736855897286 : Int) * 1619716353099973949750138121000000781250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G014082P07LogArgument / pow2z q11EdgeS005G014082P07LogK)) = N3.frac (736855897286) 1099511627776 := root129_rup_cert (736855897286 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082P07LogUp = N3.frac (368427948643) (549755813888) := by simp only [q11EdgeS005G014082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (736855897286 : Int) * 549755813888 = (368427948643 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G014082P07LogArgument / pow2z q11EdgeS005G014082P07LogK)) = q11EdgeS005G014082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082P07LogY_exact : logCoordinate q11EdgeS005G014082P07LogDown = q11EdgeS005G014082P07LogY := by
  have hBridge1 : q11EdgeS005G014082P07LogDown = N3.frac (736855897285) (1099511627776) := by simp only [q11EdgeS005G014082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((736855897285 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-362655730491 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082P07LogDown - (1 : Rat)) = N3.frac (-362655730491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((736855897285 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1836367525061 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082P07LogDown + (1 : Rat)) = N3.frac (1836367525061) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-362655730491 : Int) * 1099511627776 * (1836367525061 : Int) = (-362655730491 : Int) * 1099511627776 * (1836367525061 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G014082P07LogDown - (1 : Rat)) / (q11EdgeS005G014082P07LogDown + (1 : Rat))) = N3.frac (-362655730491) (1836367525061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G014082P07LogDown = ((q11EdgeS005G014082P07LogDown - (1 : Rat)) / (q11EdgeS005G014082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G014082P07LogDown = N3.frac (-362655730491) (1836367525061) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G014082P07LogY = N3.frac (-362655730491) (1836367525061) := by simp only [q11EdgeS005G014082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-362655730491 : Int) * 1836367525061 = (-362655730491 : Int) * 1836367525061 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G014082P07LogDown = q11EdgeS005G014082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G014082P07LogH0 : Rat := ((170137649403740578803215417269556592733065567622079726394603162284043811062994308049344660731694730622268314610369903889927852 : Rat) / 167902347822956872198338375928475298824040008232925096889884087085518504944800455503088657359467502400231806782420576781051385)
def q11EdgeS005G014082P07LogH1 : Rat := ((50988036882388221121309793609243665587140095629199967643167812391400889124591072737417458923496750721 : Rat) / 149368429885142458008599995683103266054990639422635172366232764659193133144672808666051710229562859555)
def q11EdgeS005G014082P07LogH2 : Rat := ((3037732505162695251400574112023834659330415190546011247681736667939180992352 : Rat) / 14764486709513024491479026404520694571715356249037428859555291388492526878985)
def q11EdgeS005G014082P07LogH3 : Rat := ((129008048859111773942911653384221568432257459125831 : Rat) / 875647155009975817701012493383323026324144959829757)
def q11EdgeS005G014082P07LogH4 : Rat := ((38278375167806934537500660 : Rat) / 333852323022767583842318379)
def q11EdgeS005G014082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082P07LogP1 : Rat := ((131519178857960827101081 : Rat) / 3372245687098662463053721)
def q11EdgeS005G014082P07LogP2 : Rat := ((17297294407472290209165372902807005718191368561 : Rat) / 11372040974155530100013149264718480861352531945841)
def q11EdgeS005G014082P07LogP3 : Rat := ((2274925956935153682532706813681884166786162745599593317857861672514441 : Rat) / 38349316128605258419426042609144661225234691555941373661182575035045524361)
def q11EdgeS005G014082P07LogP4 : Rat := ((299196393818772167236177187741259420906063818163322285133088498347761834613981485522139210721 : Rat) / 129323315917872258016103892366323174073584969197086729321413649055578470255127972871040441757197281)
def q11EdgeS005G014082P07LogP5 : Rat := ((39350064032307981910595083004210309471746749676563462960572865528033187638374388009029544881473653915379779825889401 : Rat) / 436109994345342525190489288125909867075428592812792459454244382040307805051429754553477032102512993247355342292001498132601)
def q11EdgeS005G014082P07LogP6 : Rat := ((5175288109537324707359789508720431036780529923087749292187994087045136296627571937305611832045915699890698718637219468350868017075353542481 : Rat) / 1470670047531703405315772186422459225333234572438494965537391292571487665987471998748516809212159350385385517245476293492180385690607927737444458321)
theorem q11EdgeS005G014082P07LogH6_exact : hsum (q11EdgeS005G014082P07LogY ^ 2) 6 0 = q11EdgeS005G014082P07LogH6 := by
  have hBridge1 : q11EdgeS005G014082P07LogY = N3.frac (-362655730491) (1836367525061) := by simp only [q11EdgeS005G014082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-362655730491 : Int) * (-362655730491 : Int) * (3372245687098662463053721 : Int) = (131519178857960827101081 : Int) * 1836367525061 * 1836367525061 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) = N3.frac (131519178857960827101081) (3372245687098662463053721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P07LogY ^ 2) = (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) := pow_two q11EdgeS005G014082P07LogY
  have hBridge8 : (q11EdgeS005G014082P07LogY ^ 2) = N3.frac (131519178857960827101081) (3372245687098662463053721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G014082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G014082P07LogH5_exact : hsum (q11EdgeS005G014082P07LogY ^ 2) 5 1 = q11EdgeS005G014082P07LogH5 := by
  have hBridge1 : q11EdgeS005G014082P07LogY = N3.frac (-362655730491) (1836367525061) := by simp only [q11EdgeS005G014082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-362655730491 : Int) * (-362655730491 : Int) * (3372245687098662463053721 : Int) = (131519178857960827101081 : Int) * 1836367525061 * 1836367525061 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) = N3.frac (131519178857960827101081) (3372245687098662463053721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P07LogY ^ 2) = (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) := pow_two q11EdgeS005G014082P07LogY
  have hBridge8 : (q11EdgeS005G014082P07LogY ^ 2) = N3.frac (131519178857960827101081) (3372245687098662463053721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (131519178857960827101081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3372245687098662463053721 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P07LogY ^ 2) * q11EdgeS005G014082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082P07LogY ^ 2) * q11EdgeS005G014082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082P07LogY ^ 2) * q11EdgeS005G014082P07LogH6)) = q11EdgeS005G014082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P07LogY ^ 2) 5 0 q11EdgeS005G014082P07LogH6 q11EdgeS005G014082P07LogH5 q11EdgeS005G014082P07LogH6_exact hBridge32
theorem q11EdgeS005G014082P07LogH4_exact : hsum (q11EdgeS005G014082P07LogY ^ 2) 4 2 = q11EdgeS005G014082P07LogH4 := by
  have hBridge1 : q11EdgeS005G014082P07LogY = N3.frac (-362655730491) (1836367525061) := by simp only [q11EdgeS005G014082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-362655730491 : Int) * (-362655730491 : Int) * (3372245687098662463053721 : Int) = (131519178857960827101081 : Int) * 1836367525061 * 1836367525061 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) = N3.frac (131519178857960827101081) (3372245687098662463053721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P07LogY ^ 2) = (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) := pow_two q11EdgeS005G014082P07LogY
  have hBridge8 : (q11EdgeS005G014082P07LogY ^ 2) = N3.frac (131519178857960827101081) (3372245687098662463053721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P07LogH4 = N3.frac (38278375167806934537500660) (333852323022767583842318379) := by simp only [q11EdgeS005G014082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37094702558085287093590931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (131519178857960827101081 : Int) * (1 : Int) * (37094702558085287093590931 : Int) = (131519178857960827101081 : Int) * 3372245687098662463053721 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P07LogY ^ 2) * q11EdgeS005G014082P07LogH5) = N3.frac (131519178857960827101081) (37094702558085287093590931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37094702558085287093590931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (333852323022767583842318379 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37094702558085287093590931 + (131519178857960827101081 : Int) * 9) * (333852323022767583842318379 : Int) = (38278375167806934537500660 : Int) * 9 * 37094702558085287093590931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082P07LogY ^ 2) * q11EdgeS005G014082P07LogH5)) = N3.frac (38278375167806934537500660) (333852323022767583842318379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333852323022767583842318379 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (333852323022767583842318379 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38278375167806934537500660 : Int) * 333852323022767583842318379 = (38278375167806934537500660 : Int) * 333852323022767583842318379 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082P07LogY ^ 2) * q11EdgeS005G014082P07LogH5)) = q11EdgeS005G014082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P07LogY ^ 2) 4 1 q11EdgeS005G014082P07LogH5 q11EdgeS005G014082P07LogH4 q11EdgeS005G014082P07LogH5_exact hBridge32
theorem q11EdgeS005G014082P07LogH3_exact : hsum (q11EdgeS005G014082P07LogY ^ 2) 3 3 = q11EdgeS005G014082P07LogH3 := by
  have hBridge1 : q11EdgeS005G014082P07LogY = N3.frac (-362655730491) (1836367525061) := by simp only [q11EdgeS005G014082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-362655730491 : Int) * (-362655730491 : Int) * (3372245687098662463053721 : Int) = (131519178857960827101081 : Int) * 1836367525061 * 1836367525061 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) = N3.frac (131519178857960827101081) (3372245687098662463053721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P07LogY ^ 2) = (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) := pow_two q11EdgeS005G014082P07LogY
  have hBridge8 : (q11EdgeS005G014082P07LogY ^ 2) = N3.frac (131519178857960827101081) (3372245687098662463053721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P07LogH3 = N3.frac (129008048859111773942911653384221568432257459125831) (875647155009975817701012493383323026324144959829757) := by simp only [q11EdgeS005G014082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P07LogH4 = N3.frac (38278375167806934537500660) (333852323022767583842318379) := by simp only [q11EdgeS005G014082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (333852323022767583842318379 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (125092450715710831100144641911903289474877851404251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (131519178857960827101081 : Int) * (38278375167806934537500660 : Int) * (125092450715710831100144641911903289474877851404251 : Int) = (559371163342991834681001638902611279625658245940 : Int) * 3372245687098662463053721 * 333852323022767583842318379 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P07LogY ^ 2) * q11EdgeS005G014082P07LogH4) = N3.frac (559371163342991834681001638902611279625658245940) (125092450715710831100144641911903289474877851404251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (125092450715710831100144641911903289474877851404251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (875647155009975817701012493383323026324144959829757 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 125092450715710831100144641911903289474877851404251 + (559371163342991834681001638902611279625658245940 : Int) * 7) * (875647155009975817701012493383323026324144959829757 : Int) = (129008048859111773942911653384221568432257459125831 : Int) * 7 * 125092450715710831100144641911903289474877851404251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082P07LogY ^ 2) * q11EdgeS005G014082P07LogH4)) = N3.frac (129008048859111773942911653384221568432257459125831) (875647155009975817701012493383323026324144959829757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (875647155009975817701012493383323026324144959829757 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (875647155009975817701012493383323026324144959829757 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (129008048859111773942911653384221568432257459125831 : Int) * 875647155009975817701012493383323026324144959829757 = (129008048859111773942911653384221568432257459125831 : Int) * 875647155009975817701012493383323026324144959829757 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082P07LogY ^ 2) * q11EdgeS005G014082P07LogH4)) = q11EdgeS005G014082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P07LogY ^ 2) 3 2 q11EdgeS005G014082P07LogH4 q11EdgeS005G014082P07LogH3 q11EdgeS005G014082P07LogH4_exact hBridge32
theorem q11EdgeS005G014082P07LogH2_exact : hsum (q11EdgeS005G014082P07LogY ^ 2) 2 4 = q11EdgeS005G014082P07LogH2 := by
  have hBridge1 : q11EdgeS005G014082P07LogY = N3.frac (-362655730491) (1836367525061) := by simp only [q11EdgeS005G014082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-362655730491 : Int) * (-362655730491 : Int) * (3372245687098662463053721 : Int) = (131519178857960827101081 : Int) * 1836367525061 * 1836367525061 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) = N3.frac (131519178857960827101081) (3372245687098662463053721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P07LogY ^ 2) = (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) := pow_two q11EdgeS005G014082P07LogY
  have hBridge8 : (q11EdgeS005G014082P07LogY ^ 2) = N3.frac (131519178857960827101081) (3372245687098662463053721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P07LogH2 = N3.frac (3037732505162695251400574112023834659330415190546011247681736667939180992352) (14764486709513024491479026404520694571715356249037428859555291388492526878985) := by simp only [q11EdgeS005G014082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P07LogH3 = N3.frac (129008048859111773942911653384221568432257459125831) (875647155009975817701012493383323026324144959829757) := by simp only [q11EdgeS005G014082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (875647155009975817701012493383323026324144959829757 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2952897341902604898295805280904138914343071249807485771911058277698505375797 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (131519178857960827101081 : Int) * (129008048859111773942911653384221568432257459125831 : Int) * (2952897341902604898295805280904138914343071249807485771911058277698505375797 : Int) = (16967032652018070620953766223939148997468788147705095154135678048135123311 : Int) * 3372245687098662463053721 * 875647155009975817701012493383323026324144959829757 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P07LogY ^ 2) * q11EdgeS005G014082P07LogH3) = N3.frac (16967032652018070620953766223939148997468788147705095154135678048135123311) (2952897341902604898295805280904138914343071249807485771911058277698505375797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2952897341902604898295805280904138914343071249807485771911058277698505375797 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14764486709513024491479026404520694571715356249037428859555291388492526878985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2952897341902604898295805280904138914343071249807485771911058277698505375797 + (16967032652018070620953766223939148997468788147705095154135678048135123311 : Int) * 5) * (14764486709513024491479026404520694571715356249037428859555291388492526878985 : Int) = (3037732505162695251400574112023834659330415190546011247681736667939180992352 : Int) * 5 * 2952897341902604898295805280904138914343071249807485771911058277698505375797 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082P07LogY ^ 2) * q11EdgeS005G014082P07LogH3)) = N3.frac (3037732505162695251400574112023834659330415190546011247681736667939180992352) (14764486709513024491479026404520694571715356249037428859555291388492526878985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14764486709513024491479026404520694571715356249037428859555291388492526878985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14764486709513024491479026404520694571715356249037428859555291388492526878985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3037732505162695251400574112023834659330415190546011247681736667939180992352 : Int) * 14764486709513024491479026404520694571715356249037428859555291388492526878985 = (3037732505162695251400574112023834659330415190546011247681736667939180992352 : Int) * 14764486709513024491479026404520694571715356249037428859555291388492526878985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082P07LogY ^ 2) * q11EdgeS005G014082P07LogH3)) = q11EdgeS005G014082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P07LogY ^ 2) 2 3 q11EdgeS005G014082P07LogH3 q11EdgeS005G014082P07LogH2 q11EdgeS005G014082P07LogH3_exact hBridge32
theorem q11EdgeS005G014082P07LogH1_exact : hsum (q11EdgeS005G014082P07LogY ^ 2) 1 5 = q11EdgeS005G014082P07LogH1 := by
  have hBridge1 : q11EdgeS005G014082P07LogY = N3.frac (-362655730491) (1836367525061) := by simp only [q11EdgeS005G014082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-362655730491 : Int) * (-362655730491 : Int) * (3372245687098662463053721 : Int) = (131519178857960827101081 : Int) * 1836367525061 * 1836367525061 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) = N3.frac (131519178857960827101081) (3372245687098662463053721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P07LogY ^ 2) = (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) := pow_two q11EdgeS005G014082P07LogY
  have hBridge8 : (q11EdgeS005G014082P07LogY ^ 2) = N3.frac (131519178857960827101081) (3372245687098662463053721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P07LogH1 = N3.frac (50988036882388221121309793609243665587140095629199967643167812391400889124591072737417458923496750721) (149368429885142458008599995683103266054990639422635172366232764659193133144672808666051710229562859555) := by simp only [q11EdgeS005G014082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P07LogH2 = N3.frac (3037732505162695251400574112023834659330415190546011247681736667939180992352) (14764486709513024491479026404520694571715356249037428859555291388492526878985) := by simp only [q11EdgeS005G014082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14764486709513024491479026404520694571715356249037428859555291388492526878985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49789476628380819336199998561034422018330213140878390788744254886397711048224269555350570076520953185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (131519178857960827101081 : Int) * (3037732505162695251400574112023834659330415190546011247681736667939180992352 : Int) * (49789476628380819336199998561034422018330213140878390788744254886397711048224269555350570076520953185 : Int) = (399520084669133928369931682736414522936627496107192284807852501667726025455601060688962948991932512 : Int) * 3372245687098662463053721 * 14764486709513024491479026404520694571715356249037428859555291388492526878985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P07LogY ^ 2) * q11EdgeS005G014082P07LogH2) = N3.frac (399520084669133928369931682736414522936627496107192284807852501667726025455601060688962948991932512) (49789476628380819336199998561034422018330213140878390788744254886397711048224269555350570076520953185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49789476628380819336199998561034422018330213140878390788744254886397711048224269555350570076520953185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (149368429885142458008599995683103266054990639422635172366232764659193133144672808666051710229562859555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 49789476628380819336199998561034422018330213140878390788744254886397711048224269555350570076520953185 + (399520084669133928369931682736414522936627496107192284807852501667726025455601060688962948991932512 : Int) * 3) * (149368429885142458008599995683103266054990639422635172366232764659193133144672808666051710229562859555 : Int) = (50988036882388221121309793609243665587140095629199967643167812391400889124591072737417458923496750721 : Int) * 3 * 49789476628380819336199998561034422018330213140878390788744254886397711048224269555350570076520953185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082P07LogY ^ 2) * q11EdgeS005G014082P07LogH2)) = N3.frac (50988036882388221121309793609243665587140095629199967643167812391400889124591072737417458923496750721) (149368429885142458008599995683103266054990639422635172366232764659193133144672808666051710229562859555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (149368429885142458008599995683103266054990639422635172366232764659193133144672808666051710229562859555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (149368429885142458008599995683103266054990639422635172366232764659193133144672808666051710229562859555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50988036882388221121309793609243665587140095629199967643167812391400889124591072737417458923496750721 : Int) * 149368429885142458008599995683103266054990639422635172366232764659193133144672808666051710229562859555 = (50988036882388221121309793609243665587140095629199967643167812391400889124591072737417458923496750721 : Int) * 149368429885142458008599995683103266054990639422635172366232764659193133144672808666051710229562859555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082P07LogY ^ 2) * q11EdgeS005G014082P07LogH2)) = q11EdgeS005G014082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P07LogY ^ 2) 1 4 q11EdgeS005G014082P07LogH2 q11EdgeS005G014082P07LogH1 q11EdgeS005G014082P07LogH2_exact hBridge32
theorem q11EdgeS005G014082P07LogH0_exact : hsum (q11EdgeS005G014082P07LogY ^ 2) 0 6 = q11EdgeS005G014082P07LogH0 := by
  have hBridge1 : q11EdgeS005G014082P07LogY = N3.frac (-362655730491) (1836367525061) := by simp only [q11EdgeS005G014082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-362655730491 : Int) * (-362655730491 : Int) * (3372245687098662463053721 : Int) = (131519178857960827101081 : Int) * 1836367525061 * 1836367525061 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) = N3.frac (131519178857960827101081) (3372245687098662463053721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P07LogY ^ 2) = (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) := pow_two q11EdgeS005G014082P07LogY
  have hBridge8 : (q11EdgeS005G014082P07LogY ^ 2) = N3.frac (131519178857960827101081) (3372245687098662463053721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P07LogH0 = N3.frac (170137649403740578803215417269556592733065567622079726394603162284043811062994308049344660731694730622268314610369903889927852) (167902347822956872198338375928475298824040008232925096889884087085518504944800455503088657359467502400231806782420576781051385) := by simp only [q11EdgeS005G014082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P07LogH1 = N3.frac (50988036882388221121309793609243665587140095629199967643167812391400889124591072737417458923496750721) (149368429885142458008599995683103266054990639422635172366232764659193133144672808666051710229562859555) := by simp only [q11EdgeS005G014082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (149368429885142458008599995683103266054990639422635172366232764659193133144672808666051710229562859555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (167902347822956872198338375928475298824040008232925096889884087085518504944800455503088657359467502400231806782420576781051385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (131519178857960827101081 : Int) * (50988036882388221121309793609243665587140095629199967643167812391400889124591072737417458923496750721 : Int) * (167902347822956872198338375928475298824040008232925096889884087085518504944800455503088657359467502400231806782420576781051385 : Int) = (2235301580783706604877041341081293909025559389154629504719075198525306118193852546256003372227228222036507827949327108876467 : Int) * 3372245687098662463053721 * 149368429885142458008599995683103266054990639422635172366232764659193133144672808666051710229562859555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P07LogY ^ 2) * q11EdgeS005G014082P07LogH1) = N3.frac (2235301580783706604877041341081293909025559389154629504719075198525306118193852546256003372227228222036507827949327108876467) (167902347822956872198338375928475298824040008232925096889884087085518504944800455503088657359467502400231806782420576781051385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (167902347822956872198338375928475298824040008232925096889884087085518504944800455503088657359467502400231806782420576781051385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (167902347822956872198338375928475298824040008232925096889884087085518504944800455503088657359467502400231806782420576781051385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 167902347822956872198338375928475298824040008232925096889884087085518504944800455503088657359467502400231806782420576781051385 + (2235301580783706604877041341081293909025559389154629504719075198525306118193852546256003372227228222036507827949327108876467 : Int) * 1) * (167902347822956872198338375928475298824040008232925096889884087085518504944800455503088657359467502400231806782420576781051385 : Int) = (170137649403740578803215417269556592733065567622079726394603162284043811062994308049344660731694730622268314610369903889927852 : Int) * 1 * 167902347822956872198338375928475298824040008232925096889884087085518504944800455503088657359467502400231806782420576781051385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082P07LogY ^ 2) * q11EdgeS005G014082P07LogH1)) = N3.frac (170137649403740578803215417269556592733065567622079726394603162284043811062994308049344660731694730622268314610369903889927852) (167902347822956872198338375928475298824040008232925096889884087085518504944800455503088657359467502400231806782420576781051385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (167902347822956872198338375928475298824040008232925096889884087085518504944800455503088657359467502400231806782420576781051385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (167902347822956872198338375928475298824040008232925096889884087085518504944800455503088657359467502400231806782420576781051385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (170137649403740578803215417269556592733065567622079726394603162284043811062994308049344660731694730622268314610369903889927852 : Int) * 167902347822956872198338375928475298824040008232925096889884087085518504944800455503088657359467502400231806782420576781051385 = (170137649403740578803215417269556592733065567622079726394603162284043811062994308049344660731694730622268314610369903889927852 : Int) * 167902347822956872198338375928475298824040008232925096889884087085518504944800455503088657359467502400231806782420576781051385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082P07LogY ^ 2) * q11EdgeS005G014082P07LogH1)) = q11EdgeS005G014082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P07LogY ^ 2) 0 5 q11EdgeS005G014082P07LogH1 q11EdgeS005G014082P07LogH0 q11EdgeS005G014082P07LogH1_exact hBridge32
theorem q11EdgeS005G014082P07LogP0_exact : (q11EdgeS005G014082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G014082P07LogP0 := by
  have hBridge1 : q11EdgeS005G014082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G014082P07LogP1_exact : (q11EdgeS005G014082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G014082P07LogP1 := by
  have hBridge1 : q11EdgeS005G014082P07LogP1 = N3.frac (131519178857960827101081) (3372245687098662463053721) := by simp only [q11EdgeS005G014082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P07LogY = N3.frac (-362655730491) (1836367525061) := by simp only [q11EdgeS005G014082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-362655730491 : Int) * (-362655730491 : Int) * (3372245687098662463053721 : Int) = (131519178857960827101081 : Int) * 1836367525061 * 1836367525061 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) = N3.frac (131519178857960827101081) (3372245687098662463053721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P07LogY ^ 2) = (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) := pow_two q11EdgeS005G014082P07LogY
  have hBridge10 : (q11EdgeS005G014082P07LogY ^ 2) = N3.frac (131519178857960827101081) (3372245687098662463053721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (131519178857960827101081 : Int) * (3372245687098662463053721 : Int) = (131519178857960827101081 : Int) * 1 * 3372245687098662463053721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P07LogP0 * (q11EdgeS005G014082P07LogY ^ 2)) = N3.frac (131519178857960827101081) (3372245687098662463053721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (131519178857960827101081 : Int) * 3372245687098662463053721 = (131519178857960827101081 : Int) * 3372245687098662463053721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P07LogP0 * (q11EdgeS005G014082P07LogY ^ 2)) = q11EdgeS005G014082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P07LogY ^ 2) 0 q11EdgeS005G014082P07LogP0 q11EdgeS005G014082P07LogP1 q11EdgeS005G014082P07LogP0_exact hBridge19
theorem q11EdgeS005G014082P07LogP2_exact : (q11EdgeS005G014082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G014082P07LogP2 := by
  have hBridge1 : q11EdgeS005G014082P07LogP2 = N3.frac (17297294407472290209165372902807005718191368561) (11372040974155530100013149264718480861352531945841) := by simp only [q11EdgeS005G014082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P07LogP1 = N3.frac (131519178857960827101081) (3372245687098662463053721) := by simp only [q11EdgeS005G014082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P07LogY = N3.frac (-362655730491) (1836367525061) := by simp only [q11EdgeS005G014082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-362655730491 : Int) * (-362655730491 : Int) * (3372245687098662463053721 : Int) = (131519178857960827101081 : Int) * 1836367525061 * 1836367525061 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) = N3.frac (131519178857960827101081) (3372245687098662463053721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P07LogY ^ 2) = (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) := pow_two q11EdgeS005G014082P07LogY
  have hBridge10 : (q11EdgeS005G014082P07LogY ^ 2) = N3.frac (131519178857960827101081) (3372245687098662463053721) := hBridge9.trans hBridge8
  have hInt11 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11372040974155530100013149264718480861352531945841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (131519178857960827101081 : Int) * (131519178857960827101081 : Int) * (11372040974155530100013149264718480861352531945841 : Int) = (17297294407472290209165372902807005718191368561 : Int) * 3372245687098662463053721 * 3372245687098662463053721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P07LogP1 * (q11EdgeS005G014082P07LogY ^ 2)) = N3.frac (17297294407472290209165372902807005718191368561) (11372040974155530100013149264718480861352531945841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11372040974155530100013149264718480861352531945841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11372040974155530100013149264718480861352531945841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17297294407472290209165372902807005718191368561 : Int) * 11372040974155530100013149264718480861352531945841 = (17297294407472290209165372902807005718191368561 : Int) * 11372040974155530100013149264718480861352531945841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P07LogP1 * (q11EdgeS005G014082P07LogY ^ 2)) = q11EdgeS005G014082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P07LogY ^ 2) 1 q11EdgeS005G014082P07LogP1 q11EdgeS005G014082P07LogP2 q11EdgeS005G014082P07LogP1_exact hBridge19
theorem q11EdgeS005G014082P07LogP3_exact : (q11EdgeS005G014082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G014082P07LogP3 := by
  have hBridge1 : q11EdgeS005G014082P07LogP3 = N3.frac (2274925956935153682532706813681884166786162745599593317857861672514441) (38349316128605258419426042609144661225234691555941373661182575035045524361) := by simp only [q11EdgeS005G014082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P07LogP2 = N3.frac (17297294407472290209165372902807005718191368561) (11372040974155530100013149264718480861352531945841) := by simp only [q11EdgeS005G014082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P07LogY = N3.frac (-362655730491) (1836367525061) := by simp only [q11EdgeS005G014082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-362655730491 : Int) * (-362655730491 : Int) * (3372245687098662463053721 : Int) = (131519178857960827101081 : Int) * 1836367525061 * 1836367525061 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) = N3.frac (131519178857960827101081) (3372245687098662463053721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P07LogY ^ 2) = (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) := pow_two q11EdgeS005G014082P07LogY
  have hBridge10 : (q11EdgeS005G014082P07LogY ^ 2) = N3.frac (131519178857960827101081) (3372245687098662463053721) := hBridge9.trans hBridge8
  have hInt11 : (11372040974155530100013149264718480861352531945841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38349316128605258419426042609144661225234691555941373661182575035045524361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17297294407472290209165372902807005718191368561 : Int) * (131519178857960827101081 : Int) * (38349316128605258419426042609144661225234691555941373661182575035045524361 : Int) = (2274925956935153682532706813681884166786162745599593317857861672514441 : Int) * 11372040974155530100013149264718480861352531945841 * 3372245687098662463053721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P07LogP2 * (q11EdgeS005G014082P07LogY ^ 2)) = N3.frac (2274925956935153682532706813681884166786162745599593317857861672514441) (38349316128605258419426042609144661225234691555941373661182575035045524361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38349316128605258419426042609144661225234691555941373661182575035045524361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (38349316128605258419426042609144661225234691555941373661182575035045524361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2274925956935153682532706813681884166786162745599593317857861672514441 : Int) * 38349316128605258419426042609144661225234691555941373661182575035045524361 = (2274925956935153682532706813681884166786162745599593317857861672514441 : Int) * 38349316128605258419426042609144661225234691555941373661182575035045524361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P07LogP2 * (q11EdgeS005G014082P07LogY ^ 2)) = q11EdgeS005G014082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P07LogY ^ 2) 2 q11EdgeS005G014082P07LogP2 q11EdgeS005G014082P07LogP3 q11EdgeS005G014082P07LogP2_exact hBridge19
theorem q11EdgeS005G014082P07LogP4_exact : (q11EdgeS005G014082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G014082P07LogP4 := by
  have hBridge1 : q11EdgeS005G014082P07LogP4 = N3.frac (299196393818772167236177187741259420906063818163322285133088498347761834613981485522139210721) (129323315917872258016103892366323174073584969197086729321413649055578470255127972871040441757197281) := by simp only [q11EdgeS005G014082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P07LogP3 = N3.frac (2274925956935153682532706813681884166786162745599593317857861672514441) (38349316128605258419426042609144661225234691555941373661182575035045524361) := by simp only [q11EdgeS005G014082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P07LogY = N3.frac (-362655730491) (1836367525061) := by simp only [q11EdgeS005G014082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-362655730491 : Int) * (-362655730491 : Int) * (3372245687098662463053721 : Int) = (131519178857960827101081 : Int) * 1836367525061 * 1836367525061 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) = N3.frac (131519178857960827101081) (3372245687098662463053721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P07LogY ^ 2) = (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) := pow_two q11EdgeS005G014082P07LogY
  have hBridge10 : (q11EdgeS005G014082P07LogY ^ 2) = N3.frac (131519178857960827101081) (3372245687098662463053721) := hBridge9.trans hBridge8
  have hInt11 : (38349316128605258419426042609144661225234691555941373661182575035045524361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (129323315917872258016103892366323174073584969197086729321413649055578470255127972871040441757197281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2274925956935153682532706813681884166786162745599593317857861672514441 : Int) * (131519178857960827101081 : Int) * (129323315917872258016103892366323174073584969197086729321413649055578470255127972871040441757197281 : Int) = (299196393818772167236177187741259420906063818163322285133088498347761834613981485522139210721 : Int) * 38349316128605258419426042609144661225234691555941373661182575035045524361 * 3372245687098662463053721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P07LogP3 * (q11EdgeS005G014082P07LogY ^ 2)) = N3.frac (299196393818772167236177187741259420906063818163322285133088498347761834613981485522139210721) (129323315917872258016103892366323174073584969197086729321413649055578470255127972871040441757197281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129323315917872258016103892366323174073584969197086729321413649055578470255127972871040441757197281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (129323315917872258016103892366323174073584969197086729321413649055578470255127972871040441757197281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (299196393818772167236177187741259420906063818163322285133088498347761834613981485522139210721 : Int) * 129323315917872258016103892366323174073584969197086729321413649055578470255127972871040441757197281 = (299196393818772167236177187741259420906063818163322285133088498347761834613981485522139210721 : Int) * 129323315917872258016103892366323174073584969197086729321413649055578470255127972871040441757197281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P07LogP3 * (q11EdgeS005G014082P07LogY ^ 2)) = q11EdgeS005G014082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P07LogY ^ 2) 3 q11EdgeS005G014082P07LogP3 q11EdgeS005G014082P07LogP4 q11EdgeS005G014082P07LogP3_exact hBridge19
theorem q11EdgeS005G014082P07LogP5_exact : (q11EdgeS005G014082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G014082P07LogP5 := by
  have hBridge1 : q11EdgeS005G014082P07LogP5 = N3.frac (39350064032307981910595083004210309471746749676563462960572865528033187638374388009029544881473653915379779825889401) (436109994345342525190489288125909867075428592812792459454244382040307805051429754553477032102512993247355342292001498132601) := by simp only [q11EdgeS005G014082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P07LogP4 = N3.frac (299196393818772167236177187741259420906063818163322285133088498347761834613981485522139210721) (129323315917872258016103892366323174073584969197086729321413649055578470255127972871040441757197281) := by simp only [q11EdgeS005G014082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P07LogY = N3.frac (-362655730491) (1836367525061) := by simp only [q11EdgeS005G014082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-362655730491 : Int) * (-362655730491 : Int) * (3372245687098662463053721 : Int) = (131519178857960827101081 : Int) * 1836367525061 * 1836367525061 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) = N3.frac (131519178857960827101081) (3372245687098662463053721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P07LogY ^ 2) = (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) := pow_two q11EdgeS005G014082P07LogY
  have hBridge10 : (q11EdgeS005G014082P07LogY ^ 2) = N3.frac (131519178857960827101081) (3372245687098662463053721) := hBridge9.trans hBridge8
  have hInt11 : (129323315917872258016103892366323174073584969197086729321413649055578470255127972871040441757197281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (436109994345342525190489288125909867075428592812792459454244382040307805051429754553477032102512993247355342292001498132601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (299196393818772167236177187741259420906063818163322285133088498347761834613981485522139210721 : Int) * (131519178857960827101081 : Int) * (436109994345342525190489288125909867075428592812792459454244382040307805051429754553477032102512993247355342292001498132601 : Int) = (39350064032307981910595083004210309471746749676563462960572865528033187638374388009029544881473653915379779825889401 : Int) * 129323315917872258016103892366323174073584969197086729321413649055578470255127972871040441757197281 * 3372245687098662463053721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P07LogP4 * (q11EdgeS005G014082P07LogY ^ 2)) = N3.frac (39350064032307981910595083004210309471746749676563462960572865528033187638374388009029544881473653915379779825889401) (436109994345342525190489288125909867075428592812792459454244382040307805051429754553477032102512993247355342292001498132601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (436109994345342525190489288125909867075428592812792459454244382040307805051429754553477032102512993247355342292001498132601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (436109994345342525190489288125909867075428592812792459454244382040307805051429754553477032102512993247355342292001498132601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (39350064032307981910595083004210309471746749676563462960572865528033187638374388009029544881473653915379779825889401 : Int) * 436109994345342525190489288125909867075428592812792459454244382040307805051429754553477032102512993247355342292001498132601 = (39350064032307981910595083004210309471746749676563462960572865528033187638374388009029544881473653915379779825889401 : Int) * 436109994345342525190489288125909867075428592812792459454244382040307805051429754553477032102512993247355342292001498132601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P07LogP4 * (q11EdgeS005G014082P07LogY ^ 2)) = q11EdgeS005G014082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P07LogY ^ 2) 4 q11EdgeS005G014082P07LogP4 q11EdgeS005G014082P07LogP5 q11EdgeS005G014082P07LogP4_exact hBridge19
theorem q11EdgeS005G014082P07LogP6_exact : (q11EdgeS005G014082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G014082P07LogP6 := by
  have hBridge1 : q11EdgeS005G014082P07LogP6 = N3.frac (5175288109537324707359789508720431036780529923087749292187994087045136296627571937305611832045915699890698718637219468350868017075353542481) (1470670047531703405315772186422459225333234572438494965537391292571487665987471998748516809212159350385385517245476293492180385690607927737444458321) := by simp only [q11EdgeS005G014082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P07LogP5 = N3.frac (39350064032307981910595083004210309471746749676563462960572865528033187638374388009029544881473653915379779825889401) (436109994345342525190489288125909867075428592812792459454244382040307805051429754553477032102512993247355342292001498132601) := by simp only [q11EdgeS005G014082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P07LogY = N3.frac (-362655730491) (1836367525061) := by simp only [q11EdgeS005G014082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-362655730491 : Int) * (-362655730491 : Int) * (3372245687098662463053721 : Int) = (131519178857960827101081 : Int) * 1836367525061 * 1836367525061 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) = N3.frac (131519178857960827101081) (3372245687098662463053721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P07LogY ^ 2) = (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) := pow_two q11EdgeS005G014082P07LogY
  have hBridge10 : (q11EdgeS005G014082P07LogY ^ 2) = N3.frac (131519178857960827101081) (3372245687098662463053721) := hBridge9.trans hBridge8
  have hInt11 : (436109994345342525190489288125909867075428592812792459454244382040307805051429754553477032102512993247355342292001498132601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1470670047531703405315772186422459225333234572438494965537391292571487665987471998748516809212159350385385517245476293492180385690607927737444458321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (39350064032307981910595083004210309471746749676563462960572865528033187638374388009029544881473653915379779825889401 : Int) * (131519178857960827101081 : Int) * (1470670047531703405315772186422459225333234572438494965537391292571487665987471998748516809212159350385385517245476293492180385690607927737444458321 : Int) = (5175288109537324707359789508720431036780529923087749292187994087045136296627571937305611832045915699890698718637219468350868017075353542481 : Int) * 436109994345342525190489288125909867075428592812792459454244382040307805051429754553477032102512993247355342292001498132601 * 3372245687098662463053721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P07LogP5 * (q11EdgeS005G014082P07LogY ^ 2)) = N3.frac (5175288109537324707359789508720431036780529923087749292187994087045136296627571937305611832045915699890698718637219468350868017075353542481) (1470670047531703405315772186422459225333234572438494965537391292571487665987471998748516809212159350385385517245476293492180385690607927737444458321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1470670047531703405315772186422459225333234572438494965537391292571487665987471998748516809212159350385385517245476293492180385690607927737444458321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1470670047531703405315772186422459225333234572438494965537391292571487665987471998748516809212159350385385517245476293492180385690607927737444458321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5175288109537324707359789508720431036780529923087749292187994087045136296627571937305611832045915699890698718637219468350868017075353542481 : Int) * 1470670047531703405315772186422459225333234572438494965537391292571487665987471998748516809212159350385385517245476293492180385690607927737444458321 = (5175288109537324707359789508720431036780529923087749292187994087045136296627571937305611832045915699890698718637219468350868017075353542481 : Int) * 1470670047531703405315772186422459225333234572438494965537391292571487665987471998748516809212159350385385517245476293492180385690607927737444458321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P07LogP5 * (q11EdgeS005G014082P07LogY ^ 2)) = q11EdgeS005G014082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P07LogY ^ 2) 5 q11EdgeS005G014082P07LogP5 q11EdgeS005G014082P07LogP6 q11EdgeS005G014082P07LogP5_exact hBridge19
def q11EdgeS005G014082P07LogPositive : QI := ⟨((161033450883 : Rat) / 549755813888), ((80516726237 : Rat) / 274877906944)⟩
theorem q11EdgeS005G014082P07LogPositive_exact : logPos q11EdgeS005G014082P07LogArgument q11EdgeS005G014082P07LogK = q11EdgeS005G014082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G014082P07LogArgument q11EdgeS005G014082P07LogK q11EdgeS005G014082P07LogDown q11EdgeS005G014082P07LogUp q11EdgeS005G014082P07LogY q11EdgeS005G014082P07LogH0 q11EdgeS005G014082P07LogP6 q11EdgeS005G014082P07LogPositive
    q11EdgeS005G014082P07LogDown_exact q11EdgeS005G014082P07LogUp_exact q11EdgeS005G014082P07LogY_exact q11EdgeS005G014082P07LogH0_exact q11EdgeS005G014082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P07LogDown = N3.frac (736855897285) (1099511627776) := by simp only [q11EdgeS005G014082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082P07LogUp = N3.frac (368427948643) (549755813888) := by simp only [q11EdgeS005G014082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082P07LogY = N3.frac (-362655730491) (1836367525061) := by simp only [q11EdgeS005G014082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G014082P07LogH0 = N3.frac (170137649403740578803215417269556592733065567622079726394603162284043811062994308049344660731694730622268314610369903889927852) (167902347822956872198338375928475298824040008232925096889884087085518504944800455503088657359467502400231806782420576781051385) := by simp only [q11EdgeS005G014082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082P07LogP6 = N3.frac (5175288109537324707359789508720431036780529923087749292187994087045136296627571937305611832045915699890698718637219468350868017075353542481) (1470670047531703405315772186422459225333234572438494965537391292571487665987471998748516809212159350385385517245476293492180385690607927737444458321) := by simp only [q11EdgeS005G014082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (736855897285 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G014082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1836367525061 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-362655730491 : Int) * 1 < (0 : Int) * 1836367525061 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G014082P07LogY) = N3.frac (362655730491) (1836367525061) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-362655730491) (1836367525061))
  have hInt18 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (167902347822956872198338375928475298824040008232925096889884087085518504944800455503088657359467502400231806782420576781051385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (308330418923574492797804321720392402456774753647942724188270069448401009579400102892712375356466780799572760093726028306219453953916259485 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-362655730491 : Int) * (170137649403740578803215417269556592733065567622079726394603162284043811062994308049344660731694730622268314610369903889927852 : Int) * (308330418923574492797804321720392402456774753647942724188270069448401009579400102892712375356466780799572760093726028306219453953916259485 : Int) = (-61701393528535190193739237689524422793274875595784880996276223538178528334497788003410169211483315090234182626427105538923247624346535332 : Int) * 1836367525061 * 167902347822956872198338375928475298824040008232925096889884087085518504944800455503088657359467502400231806782420576781051385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogH0) = N3.frac (-61701393528535190193739237689524422793274875595784880996276223538178528334497788003410169211483315090234182626427105538923247624346535332) (308330418923574492797804321720392402456774753647942724188270069448401009579400102892712375356466780799572760093726028306219453953916259485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (308330418923574492797804321720392402456774753647942724188270069448401009579400102892712375356466780799572760093726028306219453953916259485 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (308330418923574492797804321720392402456774753647942724188270069448401009579400102892712375356466780799572760093726028306219453953916259485 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-61701393528535190193739237689524422793274875595784880996276223538178528334497788003410169211483315090234182626427105538923247624346535332 : Int) * (308330418923574492797804321720392402456774753647942724188270069448401009579400102892712375356466780799572760093726028306219453953916259485 : Int) = (-123402787057070380387478475379048845586549751191569761992552447076357056668995576006820338422966630180468365252854211077846495248693070664 : Int) * 1 * 308330418923574492797804321720392402456774753647942724188270069448401009579400102892712375356466780799572760093726028306219453953916259485 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogH0)) = N3.frac (-123402787057070380387478475379048845586549751191569761992552447076357056668995576006820338422966630180468365252854211077846495248693070664) (308330418923574492797804321720392402456774753647942724188270069448401009579400102892712375356466780799572760093726028306219453953916259485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1470670047531703405315772186422459225333234572438494965537391292571487665987471998748516809212159350385385517245476293492180385690607927737444458321 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2700690715367137414353230321168712155410379284778639523507607735793834559604301382973852702277489791534759918848428635078382955627230099531716813343884537482581 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (362655730491 : Int) * (5175288109537324707359789508720431036780529923087749292187994087045136296627571937305611832045915699890698718637219468350868017075353542481 : Int) * (2700690715367137414353230321168712155410379284778639523507607735793834559604301382973852702277489791534759918848428635078382955627230099531716813343884537482581 : Int) = (1876847889865644915777427268245005932340031568103471765851505195337342543342130560695218713264304361196866872663778502315870695826391000340531655488171 : Int) * 1836367525061 * 1470670047531703405315772186422459225333234572438494965537391292571487665987471998748516809212159350385385517245476293492180385690607927737444458321 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G014082P07LogY) * q11EdgeS005G014082P07LogP6) = N3.frac (1876847889865644915777427268245005932340031568103471765851505195337342543342130560695218713264304361196866872663778502315870695826391000340531655488171) (2700690715367137414353230321168712155410379284778639523507607735793834559604301382973852702277489791534759918848428635078382955627230099531716813343884537482581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1836367525061 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-362655730491 : Int) * (-362655730491 : Int) * (3372245687098662463053721 : Int) = (131519178857960827101081 : Int) * 1836367525061 * 1836367525061 := by decide +kernel
  have hBridge37 : (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) = N3.frac (131519178857960827101081) (3372245687098662463053721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G014082P07LogY ^ 2) = (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogY) := pow_two q11EdgeS005G014082P07LogY
  have hBridge39 : (q11EdgeS005G014082P07LogY ^ 2) = N3.frac (131519178857960827101081) (3372245687098662463053721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3372245687098662463053721 - (131519178857960827101081 : Int) * 1) * (3372245687098662463053721 : Int) = (3240726508240701635952640 : Int) * 1 * 3372245687098662463053721 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G014082P07LogY ^ 2)) = N3.frac (3240726508240701635952640) (3372245687098662463053721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2700690715367137414353230321168712155410379284778639523507607735793834559604301382973852702277489791534759918848428635078382955627230099531716813343884537482581 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3372245687098662463053721 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2595362498448281353691861715169654681222179328542067543503541626332677663029691205930071375814315995094414695926469582177795657466992985367266720274759853015040 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3240726508240701635952640 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1876847889865644915777427268245005932340031568103471765851505195337342543342130560695218713264304361196866872663778502315870695826391000340531655488171 : Int) * 3372245687098662463053721 * (2595362498448281353691861715169654681222179328542067543503541626332677663029691205930071375814315995094414695926469582177795657466992985367266720274759853015040 : Int) = (1876847889865644915777427268245005932340031568103471765851505195337342543342130560695218713264304361196866872663778502315870695826391000340531655488171 : Int) * 2700690715367137414353230321168712155410379284778639523507607735793834559604301382973852702277489791534759918848428635078382955627230099531716813343884537482581 * (3240726508240701635952640 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G014082P07LogY) * q11EdgeS005G014082P07LogP6) / ((1 : Rat) - (q11EdgeS005G014082P07LogY ^ 2))) = N3.frac (1876847889865644915777427268245005932340031568103471765851505195337342543342130560695218713264304361196866872663778502315870695826391000340531655488171) (2595362498448281353691861715169654681222179328542067543503541626332677663029691205930071375814315995094414695926469582177795657466992985367266720274759853015040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2595362498448281353691861715169654681222179328542067543503541626332677663029691205930071375814315995094414695926469582177795657466992985367266720274759853015040 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1297681249224140676845930857584827340611089664271033771751770813166338831514845602965035687907157997547207347963234791088897828733496492683633360137379926507520 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1876847889865644915777427268245005932340031568103471765851505195337342543342130560695218713264304361196866872663778502315870695826391000340531655488171 : Int) * (1297681249224140676845930857584827340611089664271033771751770813166338831514845602965035687907157997547207347963234791088897828733496492683633360137379926507520 : Int) = (1876847889865644915777427268245005932340031568103471765851505195337342543342130560695218713264304361196866872663778502315870695826391000340531655488171 : Int) * 1 * 2595362498448281353691861715169654681222179328542067543503541626332677663029691205930071375814315995094414695926469582177795657466992985367266720274759853015040 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G014082P07LogY) * q11EdgeS005G014082P07LogP6) / ((1 : Rat) - (q11EdgeS005G014082P07LogY ^ 2)))) = N3.frac (1876847889865644915777427268245005932340031568103471765851505195337342543342130560695218713264304361196866872663778502315870695826391000340531655488171) (1297681249224140676845930857584827340611089664271033771751770813166338831514845602965035687907157997547207347963234791088897828733496492683633360137379926507520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G014082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G014082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G014082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G014082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((368427948643 : Int) * 1099511627776 - (736855897285 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G014082P07LogUp - q11EdgeS005G014082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (736855897285 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (736855897285 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (736855897285 : Int) = (1 : Int) * 1099511627776 * (736855897285 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082P07LogUp - q11EdgeS005G014082P07LogDown) / q11EdgeS005G014082P07LogDown) = N3.frac (1) (736855897285) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (308330418923574492797804321720392402456774753647942724188270069448401009579400102892712375356466780799572760093726028306219453953916259485 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1297681249224140676845930857584827340611089664271033771751770813166338831514845602965035687907157997547207347963234791088897828733496492683633360137379926507520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (99921456190258832117136676034031705227053904148869600424886352613808090026643111428307747968851165811134965793169078913845132812479229936639768730578254341079040 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-123402787057070380387478475379048845586549751191569761992552447076357056668995576006820338422966630180468365252854211077846495248693070664 : Int) * 1297681249224140676845930857584827340611089664271033771751770813166338831514845602965035687907157997547207347963234791088897828733496492683633360137379926507520 - (1876847889865644915777427268245005932340031568103471765851505195337342543342130560695218713264304361196866872663778502315870695826391000340531655488171 : Int) * 308330418923574492797804321720392402456774753647942724188270069448401009579400102892712375356466780799572760093726028306219453953916259485) * (99921456190258832117136676034031705227053904148869600424886352613808090026643111428307747968851165811134965793169078913845132812479229936639768730578254341079040 : Int) = (-39991468465180341846564350152031346799115695151179117264041366842958166392894117984030766667391765577558972988207226760777441598810792156964287052991967720324463 : Int) * 308330418923574492797804321720392402456774753647942724188270069448401009579400102892712375356466780799572760093726028306219453953916259485 * 1297681249224140676845930857584827340611089664271033771751770813166338831514845602965035687907157997547207347963234791088897828733496492683633360137379926507520 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082P07LogY) * q11EdgeS005G014082P07LogP6) / ((1 : Rat) - (q11EdgeS005G014082P07LogY ^ 2))))) = N3.frac (-39991468465180341846564350152031346799115695151179117264041366842958166392894117984030766667391765577558972988207226760777441598810792156964287052991967720324463) (99921456190258832117136676034031705227053904148869600424886352613808090026643111428307747968851165811134965793169078913845132812479229936639768730578254341079040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G014082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (99921456190258832117136676034031705227053904148869600424886352613808090026643111428307747968851165811134965793169078913845132812479229936639768730578254341079040 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (9529252642656214915956180194285555384354963698279342691887507687931832316078482764082693859944454747308250979725749865898621827361987107910134194429231104000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-39991468465180341846564350152031346799115695151179117264041366842958166392894117984030766667391765577558972988207226760777441598810792156964287052991967720324463 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 99921456190258832117136676034031705227053904148869600424886352613808090026643111428307747968851165811134965793169078913845132812479229936639768730578254341079040) * (9529252642656214915956180194285555384354963698279342691887507687931832316078482764082693859944454747308250979725749865898621827361987107910134194429231104000000000000000000000 : Int) = (2791290967039266758859067753475043006855273229880426507584768174408596387067701077037142735664705142331930205236580253272585476331191831597546497747247090590304724641268396993 : Int) * 99921456190258832117136676034031705227053904148869600424886352613808090026643111428307747968851165811134965793169078913845132812479229936639768730578254341079040 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082P07LogY) * q11EdgeS005G014082P07LogP6) / ((1 : Rat) - (q11EdgeS005G014082P07LogY ^ 2))))) + ((q11EdgeS005G014082P07LogK : Rat) * L2.lo)) = N3.frac (2791290967039266758859067753475043006855273229880426507584768174408596387067701077037142735664705142331930205236580253272585476331191831597546497747247090590304724641268396993) (9529252642656214915956180194285555384354963698279342691887507687931832316078482764082693859944454747308250979725749865898621827361987107910134194429231104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (308330418923574492797804321720392402456774753647942724188270069448401009579400102892712375356466780799572760093726028306219453953916259485 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1297681249224140676845930857584827340611089664271033771751770813166338831514845602965035687907157997547207347963234791088897828733496492683633360137379926507520 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (99921456190258832117136676034031705227053904148869600424886352613808090026643111428307747968851165811134965793169078913845132812479229936639768730578254341079040 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-123402787057070380387478475379048845586549751191569761992552447076357056668995576006820338422966630180468365252854211077846495248693070664 : Int) * 1297681249224140676845930857584827340611089664271033771751770813166338831514845602965035687907157997547207347963234791088897828733496492683633360137379926507520 + (1876847889865644915777427268245005932340031568103471765851505195337342543342130560695218713264304361196866872663778502315870695826391000340531655488171 : Int) * 308330418923574492797804321720392402456774753647942724188270069448401009579400102892712375356466780799572760093726028306219453953916259485) * (99921456190258832117136676034031705227053904148869600424886352613808090026643111428307747968851165811134965793169078913845132812479229936639768730578254341079040 : Int) = (-39991468176145766807255033122307547489384781570814255776106714901826366310943366309342660320328083734856101363889728370555552242166704999700073000550092775146129 : Int) * 308330418923574492797804321720392402456774753647942724188270069448401009579400102892712375356466780799572760093726028306219453953916259485 * 1297681249224140676845930857584827340611089664271033771751770813166338831514845602965035687907157997547207347963234791088897828733496492683633360137379926507520 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082P07LogY) * q11EdgeS005G014082P07LogP6) / ((1 : Rat) - (q11EdgeS005G014082P07LogY ^ 2))))) = N3.frac (-39991468176145766807255033122307547489384781570814255776106714901826366310943366309342660320328083734856101363889728370555552242166704999700073000550092775146129) (99921456190258832117136676034031705227053904148869600424886352613808090026643111428307747968851165811134965793169078913845132812479229936639768730578254341079040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (99921456190258832117136676034031705227053904148869600424886352613808090026643111428307747968851165811134965793169078913845132812479229936639768730578254341079040 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (736855897285 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (19984291238051766423427335206806341045410780829773920084977270522761618005328622285661549593770233162226993158633815782769026562495845987327953746115650868215808 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-39991468176145766807255033122307547489384781570814255776106714901826366310943366309342660320328083734856101363889728370555552242166704999700073000550092775146129 : Int) * 736855897285 + (1 : Int) * 99921456190258832117136676034031705227053904148869600424886352613808090026643111428307747968851165811134965793169078913845132812479229936639768730578254341079040) * (19984291238051766423427335206806341045410780829773920084977270522761618005328622285661549593770233162226993158633815782769026562495845987327953746115650868215808 : Int) = (-7998293635202032330986725393716188904419875014710154218352348508468804411601096305029888225965684901361942808905544967850630301256704935619890732449510911072797 : Int) * 99921456190258832117136676034031705227053904148869600424886352613808090026643111428307747968851165811134965793169078913845132812479229936639768730578254341079040 * 736855897285 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082P07LogY) * q11EdgeS005G014082P07LogP6) / ((1 : Rat) - (q11EdgeS005G014082P07LogY ^ 2))))) + ((q11EdgeS005G014082P07LogUp - q11EdgeS005G014082P07LogDown) / q11EdgeS005G014082P07LogDown)) = N3.frac (-7998293635202032330986725393716188904419875014710154218352348508468804411601096305029888225965684901361942808905544967850630301256704935619890732449510911072797) (19984291238051766423427335206806341045410780829773920084977270522761618005328622285661549593770233162226993158633815782769026562495845987327953746115650868215808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G014082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (19984291238051766423427335206806341045410780829773920084977270522761618005328622285661549593770233162226993158633815782769026562495845987327953746115650868215808 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (9529252642656214915956180194285555384354963698279342691887507687931832316078482764082693859944454747308250979725749865898621827361987107910134194429231104000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-7998293635202032330986725393716188904419875014710154218352348508468804411601096305029888225965684901361942808905544967850630301256704935619890732449510911072797 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 19984291238051766423427335206806341045410780829773920084977270522761618005328622285661549593770233162226993158633815782769026562495845987327953746115650868215808) * (9529252642656214915956180194285555384354963698279342691887507687931832316078482764082693859944454747308250979725749865898621827361987107910134194429231104000000000000000000000 : Int) = (2791290994616684150801153462058937842244740159665428059928773587918252714822057729439556449843742635291674343157756504429909796010493718897911804940706829788714546030521846847 : Int) * 19984291238051766423427335206806341045410780829773920084977270522761618005328622285661549593770233162226993158633815782769026562495845987327953746115650868215808 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082P07LogY) * q11EdgeS005G014082P07LogP6) / ((1 : Rat) - (q11EdgeS005G014082P07LogY ^ 2))))) + ((q11EdgeS005G014082P07LogUp - q11EdgeS005G014082P07LogDown) / q11EdgeS005G014082P07LogDown)) + ((q11EdgeS005G014082P07LogK : Rat) * L2.hi)) = N3.frac (2791290994616684150801153462058937842244740159665428059928773587918252714822057729439556449843742635291674343157756504429909796010493718897911804940706829788714546030521846847) (9529252642656214915956180194285555384354963698279342691887507687931832316078482764082693859944454747308250979725749865898621827361987107910134194429231104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9529252642656214915956180194285555384354963698279342691887507687931832316078482764082693859944454747308250979725749865898621827361987107910134194429231104000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (322066901766 : Int) * 9529252642656214915956180194285555384354963698279342691887507687931832316078482764082693859944454747308250979725749865898621827361987107910134194429231104000000000000000000000 ≤ (2791290967039266758859067753475043006855273229880426507584768174408596387067701077037142735664705142331930205236580253272585476331191831597546497747247090590304724641268396993 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (2791290967039266758859067753475043006855273229880426507584768174408596387067701077037142735664705142331930205236580253272585476331191831597546497747247090590304724641268396993 : Int) * 1099511627776 < ((322066901766 : Int)+1) * 9529252642656214915956180194285555384354963698279342691887507687931832316078482764082693859944454747308250979725749865898621827361987107910134194429231104000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082P07LogY) * q11EdgeS005G014082P07LogP6) / ((1 : Rat) - (q11EdgeS005G014082P07LogY ^ 2))))) + ((q11EdgeS005G014082P07LogK : Rat) * L2.lo))) = N3.frac (322066901766) 1099511627776 := root129_rdn_cert (322066901766 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9529252642656214915956180194285555384354963698279342691887507687931832316078482764082693859944454747308250979725749865898621827361987107910134194429231104000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((322066904948 : Int)-1) * 9529252642656214915956180194285555384354963698279342691887507687931832316078482764082693859944454747308250979725749865898621827361987107910134194429231104000000000000000000000 < (2791290994616684150801153462058937842244740159665428059928773587918252714822057729439556449843742635291674343157756504429909796010493718897911804940706829788714546030521846847 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2791290994616684150801153462058937842244740159665428059928773587918252714822057729439556449843742635291674343157756504429909796010493718897911804940706829788714546030521846847 : Int) * 1099511627776 ≤ (322066904948 : Int) * 9529252642656214915956180194285555384354963698279342691887507687931832316078482764082693859944454747308250979725749865898621827361987107910134194429231104000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082P07LogY) * q11EdgeS005G014082P07LogP6) / ((1 : Rat) - (q11EdgeS005G014082P07LogY ^ 2))))) + ((q11EdgeS005G014082P07LogUp - q11EdgeS005G014082P07LogDown) / q11EdgeS005G014082P07LogDown)) + ((q11EdgeS005G014082P07LogK : Rat) * L2.hi))) = N3.frac (322066904948) 1099511627776 := root129_rup_cert (322066904948 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G014082P07LogPositive.lo = N3.frac (161033450883) (549755813888) := by simp only [q11EdgeS005G014082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G014082P07LogPositive.hi = N3.frac (80516726237) (274877906944) := by simp only [q11EdgeS005G014082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (322066901766 : Int) * 549755813888 = (161033450883 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G014082P07LogY) * q11EdgeS005G014082P07LogP6) / ((1 : Rat) - (q11EdgeS005G014082P07LogY ^ 2))))) + ((q11EdgeS005G014082P07LogK : Rat) * L2.lo))) = q11EdgeS005G014082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (322066904948 : Int) * 274877906944 = (80516726237 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G014082P07LogY * q11EdgeS005G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G014082P07LogY) * q11EdgeS005G014082P07LogP6) / ((1 : Rat) - (q11EdgeS005G014082P07LogY ^ 2))))) + ((q11EdgeS005G014082P07LogUp - q11EdgeS005G014082P07LogDown) / q11EdgeS005G014082P07LogDown)) + ((q11EdgeS005G014082P07LogK : Rat) * L2.hi))) = q11EdgeS005G014082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G014082P07LogValue : QI := ⟨((161033450883 : Rat) / 549755813888), ((80516726237 : Rat) / 274877906944)⟩
theorem q11EdgeS005G014082P07LogValue_exact : logI q11EdgeS005G014082P07LogArgument = q11EdgeS005G014082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G014082P07LogArgument q11EdgeS005G014082P07LogK q11EdgeS005G014082P07LogPositive q11EdgeS005G014082P07LogValue q11EdgeS005G014082P07LogK_exact q11EdgeS005G014082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P07LogArgument = N3.frac (1085479695312730789848321492011430555209) (809858176549986974875069060500000390625) := by simp only [q11EdgeS005G014082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (809858176549986974875069060500000390625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 809858176549986974875069060500000390625 < (1085479695312730789848321492011430555209 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G014082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P07LogPositive.lo = N3.frac (161033450883) (549755813888) := by simp only [q11EdgeS005G014082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G014082P07LogPositive.hi = N3.frac (80516726237) (274877906944) := by simp only [q11EdgeS005G014082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G014082P07LogValue.lo = N3.frac (161033450883) (549755813888) := by simp only [q11EdgeS005G014082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G014082P07LogValue.hi = N3.frac (80516726237) (274877906944) := by simp only [q11EdgeS005G014082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (161033450883 : Int) * 549755813888 = (161033450883 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082P07LogPositive.lo = q11EdgeS005G014082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (80516726237 : Int) * 274877906944 = (80516726237 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G014082P07LogPositive.hi = q11EdgeS005G014082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G014082P07AtanMagnitude : Rat := ((11322853968159680797 : Rat) / 30939823421093750000)
def q11EdgeS005G014082P07AtanReduced : Rat := ((11322853968159680797 : Rat) / 30939823421093750000)
def q11EdgeS005G014082P07AtanRatio : Rat := ((14351592451544973188 : Rat) / 135082147652534680797)
def q11EdgeS005G014082P07AtanDown : Rat := ((116815900929 : Rat) / 1099511627776)
def q11EdgeS005G014082P07AtanUp : Rat := ((58407950465 : Rat) / 549755813888)
def q11EdgeS005G014082P07AtanIndex : Nat := 1
theorem q11EdgeS005G014082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G014082P07AtanArgument = q11EdgeS005G014082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G014082P07AtanArgument = N3.frac (-11322853968159680797) (30939823421093750000) := by simp only [q11EdgeS005G014082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (30939823421093750000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-11322853968159680797 : Int) * 1 < (0 : Int) * 30939823421093750000 := by decide +kernel
  have hBridge6 : q11EdgeS005G014082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G014082P07AtanArgument) = N3.frac (11322853968159680797) (30939823421093750000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-11322853968159680797) (30939823421093750000))
  have hBridge8 : q11EdgeS005G014082P07AtanMagnitude = N3.frac (11322853968159680797) (30939823421093750000) := by simp only [q11EdgeS005G014082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (30939823421093750000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (30939823421093750000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (11322853968159680797 : Int) * 30939823421093750000 = (11322853968159680797 : Int) * 30939823421093750000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G014082P07AtanArgument) = q11EdgeS005G014082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G014082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G014082P07AtanMagnitude = q11EdgeS005G014082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G014082P07AtanMagnitude = N3.frac (11322853968159680797) (30939823421093750000) := by simp only [q11EdgeS005G014082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (30939823421093750000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (11322853968159680797 : Int) * 1 ≤ (1 : Int) * 30939823421093750000 := by decide +kernel
  have hBridge6 : q11EdgeS005G014082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082P07AtanReduced = N3.frac (11322853968159680797) (30939823421093750000) := by simp only [q11EdgeS005G014082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (30939823421093750000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30939823421093750000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11322853968159680797 : Int) * 30939823421093750000 = (11322853968159680797 : Int) * 30939823421093750000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082P07AtanMagnitude = q11EdgeS005G014082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082P07AtanIndex_exact : atIdx q11EdgeS005G014082P07AtanReduced = q11EdgeS005G014082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G014082P07AtanReduced = N3.frac (11322853968159680797) (30939823421093750000) := by simp only [q11EdgeS005G014082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (30939823421093750000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 30939823421093750000 ≤ (11322853968159680797 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (30939823421093750000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (11322853968159680797 : Int) * 8 < (3 : Int) * 30939823421093750000 := by decide +kernel
  have hBridge25 : q11EdgeS005G014082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G014082P07AtanIndex]
theorem q11EdgeS005G014082P07AtanRatio_exact : (q11EdgeS005G014082P07AtanReduced - (q11EdgeS005G014082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G014082P07AtanReduced * ((q11EdgeS005G014082P07AtanIndex : Rat) / 4)) = q11EdgeS005G014082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G014082P07AtanReduced = N3.frac (11322853968159680797) (30939823421093750000) := by simp only [q11EdgeS005G014082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G014082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G014082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G014082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G014082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30939823421093750000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30939823421093750000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((11322853968159680797 : Int) * 4 - (1 : Int) * 30939823421093750000) * (30939823421093750000 : Int) = (3587898112886243297 : Int) * 30939823421093750000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G014082P07AtanReduced - ((q11EdgeS005G014082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (3587898112886243297) (30939823421093750000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30939823421093750000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11322853968159680797 : Int) * (1 : Int) * (123759293684375000000 : Int) = (11322853968159680797 : Int) * 30939823421093750000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P07AtanReduced * ((q11EdgeS005G014082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (11322853968159680797) (123759293684375000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 123759293684375000000 + (11322853968159680797 : Int) * 1) * (123759293684375000000 : Int) = (135082147652534680797 : Int) * 1 * 123759293684375000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G014082P07AtanReduced * ((q11EdgeS005G014082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (135082147652534680797) (123759293684375000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30939823421093750000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (123759293684375000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (135082147652534680797 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (135082147652534680797 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (3587898112886243297 : Int) * 123759293684375000000 * (135082147652534680797 : Int) = (14351592451544973188 : Int) * 30939823421093750000 * (135082147652534680797 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G014082P07AtanReduced - ((q11EdgeS005G014082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082P07AtanReduced * ((q11EdgeS005G014082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14351592451544973188) (135082147652534680797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G014082P07AtanRatio = N3.frac (14351592451544973188) (135082147652534680797) := by simp only [q11EdgeS005G014082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (135082147652534680797 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (135082147652534680797 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (14351592451544973188 : Int) * 135082147652534680797 = (14351592451544973188 : Int) * 135082147652534680797 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G014082P07AtanReduced - ((q11EdgeS005G014082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082P07AtanReduced * ((q11EdgeS005G014082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G014082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G014082P07AtanDown_exact : rdn q11EdgeS005G014082P07AtanRatio = q11EdgeS005G014082P07AtanDown := by
  have hBridge1 : q11EdgeS005G014082P07AtanRatio = N3.frac (14351592451544973188) (135082147652534680797) := by simp only [q11EdgeS005G014082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (135082147652534680797 : Nat) := by decide +kernel
  have hInt3 : (116815900929 : Int) * 135082147652534680797 ≤ (14351592451544973188 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (14351592451544973188 : Int) * 1099511627776 < ((116815900929 : Int)+1) * 135082147652534680797 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G014082P07AtanRatio) = N3.frac (116815900929) 1099511627776 := root129_rdn_cert (116815900929 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082P07AtanDown = N3.frac (116815900929) (1099511627776) := by simp only [q11EdgeS005G014082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (116815900929 : Int) * 1099511627776 = (116815900929 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G014082P07AtanRatio) = q11EdgeS005G014082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G014082P07AtanUp_exact : rup q11EdgeS005G014082P07AtanRatio = q11EdgeS005G014082P07AtanUp := by
  have hBridge1 : q11EdgeS005G014082P07AtanRatio = N3.frac (14351592451544973188) (135082147652534680797) := by simp only [q11EdgeS005G014082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (135082147652534680797 : Nat) := by decide +kernel
  have hInt3 : ((116815900930 : Int)-1) * 135082147652534680797 < (14351592451544973188 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (14351592451544973188 : Int) * 1099511627776 ≤ (116815900930 : Int) * 135082147652534680797 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G014082P07AtanRatio) = N3.frac (116815900930) 1099511627776 := root129_rup_cert (116815900930 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082P07AtanUp = N3.frac (58407950465) (549755813888) := by simp only [q11EdgeS005G014082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (116815900930 : Int) * 549755813888 = (58407950465 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G014082P07AtanRatio) = q11EdgeS005G014082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G014082P07AtanH0 : Rat := ((141492961117027462114056312263995689229015095562858072781637382857271755288417427278814656712370302282501240901321606524411 : Rat) / (55 * 2 ^ 400))
def q11EdgeS005G014082P07AtanH1 : Rat := ((116690005728047322228588383256535172117468402253431527702706933546219361313791700325503049533683727 : Rat) / (165 * 2 ^ 320))
def q11EdgeS005G014082P07AtanH2 : Rat := ((19279981122238880910073391405734241448570132123975543671465115937062601211 : Rat) / (55 * 2 ^ 240))
def q11EdgeS005G014082P07AtanH3 : Rat := ((15936680948797686892272250804962311391487276571655 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G014082P07AtanH4 : Rat := ((13175370423372235434200567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G014082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082P07AtanP1 : Rat := ((13645954709853943063041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G014082P07AtanP2 : Rat := ((186212079943385011406373654375053845300167681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G014082P07AtanP3 : Rat := ((2541041609335133663722913040039131914009578836306490380584053777921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G014082P07AtanP4 : Rat := ((34674938716841610432814383810216194511157492773555289347484103555794858897667526716917761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G014082P07AtanP5 : Rat := ((473172643296981614871425655864193818446688559123210752372565866608800112610108236771621831218770004342835571201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G014082P07AtanP6 : Rat := ((6456892460372486049305386335416576923276462842064265754478893525062636811660080166021381442374280165686329488924004615463792787082241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G014082P07AtanH6_exact : hsum (-q11EdgeS005G014082P07AtanDown ^ 2) 6 0 = q11EdgeS005G014082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G014082P07AtanDown = N3.frac (116815900929) (1099511627776) := by simp only [q11EdgeS005G014082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116815900929 : Int) * (116815900929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13645954709853943063041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P07AtanDown ^ 2) = (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) := pow_two q11EdgeS005G014082P07AtanDown
  have hBridge8 : (q11EdgeS005G014082P07AtanDown ^ 2) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P07AtanDown ^ 2)) = N3.frac (-13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G014082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G014082P07AtanH5_exact : hsum (-q11EdgeS005G014082P07AtanDown ^ 2) 5 1 = q11EdgeS005G014082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G014082P07AtanDown = N3.frac (116815900929) (1099511627776) := by simp only [q11EdgeS005G014082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116815900929 : Int) * (116815900929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13645954709853943063041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P07AtanDown ^ 2) = (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) := pow_two q11EdgeS005G014082P07AtanDown
  have hBridge8 : (q11EdgeS005G014082P07AtanDown ^ 2) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P07AtanDown ^ 2)) = N3.frac (-13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-13645954709853943063041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P07AtanDown ^ 2)) * q11EdgeS005G014082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082P07AtanDown ^ 2)) * q11EdgeS005G014082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082P07AtanDown ^ 2)) * q11EdgeS005G014082P07AtanH6)) = q11EdgeS005G014082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P07AtanDown ^ 2) 5 0 q11EdgeS005G014082P07AtanH6 q11EdgeS005G014082P07AtanH5 q11EdgeS005G014082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7e4993dce7e62e92 : q11EdgeS005G014082P07AtanH4 = N3.frac (13175370423372235434200567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G014082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P07AtanH4_exact : hsum (-q11EdgeS005G014082P07AtanDown ^ 2) 4 2 = q11EdgeS005G014082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G014082P07AtanDown = N3.frac (116815900929) (1099511627776) := by simp only [q11EdgeS005G014082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116815900929 : Int) * (116815900929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13645954709853943063041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P07AtanDown ^ 2) = (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) := pow_two q11EdgeS005G014082P07AtanDown
  have hBridge8 : (q11EdgeS005G014082P07AtanDown ^ 2) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P07AtanDown ^ 2)) = N3.frac (-13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P07AtanH4 = N3.frac (13175370423372235434200567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e4993dce7e62e92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13645954709853943063041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13645954709853943063041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P07AtanDown ^ 2)) * q11EdgeS005G014082P07AtanH5) = N3.frac (-13645954709853943063041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13645954709853943063041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13175370423372235434200567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082P07AtanDown ^ 2)) * q11EdgeS005G014082P07AtanH5)) = N3.frac (13175370423372235434200567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13175370423372235434200567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13175370423372235434200567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082P07AtanDown ^ 2)) * q11EdgeS005G014082P07AtanH5)) = q11EdgeS005G014082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P07AtanDown ^ 2) 4 1 q11EdgeS005G014082P07AtanH5 q11EdgeS005G014082P07AtanH4 q11EdgeS005G014082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9bbf02b2237f910b : q11EdgeS005G014082P07AtanH3 = N3.frac (15936680948797686892272250804962311391487276571655) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G014082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P07AtanH3_exact : hsum (-q11EdgeS005G014082P07AtanDown ^ 2) 3 3 = q11EdgeS005G014082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G014082P07AtanDown = N3.frac (116815900929) (1099511627776) := by simp only [q11EdgeS005G014082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116815900929 : Int) * (116815900929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13645954709853943063041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P07AtanDown ^ 2) = (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) := pow_two q11EdgeS005G014082P07AtanDown
  have hBridge8 : (q11EdgeS005G014082P07AtanDown ^ 2) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P07AtanDown ^ 2)) = N3.frac (-13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P07AtanH3 = N3.frac (15936680948797686892272250804962311391487276571655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9bbf02b2237f910b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P07AtanH4 = N3.frac (13175370423372235434200567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e4993dce7e62e92
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13645954709853943063041 : Int) * (13175370423372235434200567 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-19976723120320743995468907845257403532568771583 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P07AtanDown ^ 2)) * q11EdgeS005G014082P07AtanH4) = N3.frac (-19976723120320743995468907845257403532568771583) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-19976723120320743995468907845257403532568771583 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15936680948797686892272250804962311391487276571655 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082P07AtanDown ^ 2)) * q11EdgeS005G014082P07AtanH4)) = N3.frac (15936680948797686892272250804962311391487276571655) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15936680948797686892272250804962311391487276571655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15936680948797686892272250804962311391487276571655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082P07AtanDown ^ 2)) * q11EdgeS005G014082P07AtanH4)) = q11EdgeS005G014082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P07AtanDown ^ 2) 3 2 q11EdgeS005G014082P07AtanH4 q11EdgeS005G014082P07AtanH3 q11EdgeS005G014082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_82ae596206c7581e : q11EdgeS005G014082P07AtanH2 = N3.frac (19279981122238880910073391405734241448570132123975543671465115937062601211) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G014082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P07AtanH2_exact : hsum (-q11EdgeS005G014082P07AtanDown ^ 2) 2 4 = q11EdgeS005G014082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G014082P07AtanDown = N3.frac (116815900929) (1099511627776) := by simp only [q11EdgeS005G014082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116815900929 : Int) * (116815900929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13645954709853943063041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P07AtanDown ^ 2) = (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) := pow_two q11EdgeS005G014082P07AtanDown
  have hBridge8 : (q11EdgeS005G014082P07AtanDown ^ 2) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P07AtanDown ^ 2)) = N3.frac (-13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P07AtanH2 = N3.frac (19279981122238880910073391405734241448570132123975543671465115937062601211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82ae596206c7581e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P07AtanH3 = N3.frac (15936680948797686892272250804962311391487276571655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9bbf02b2237f910b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13645954709853943063041 : Int) * (15936680948797686892272250804962311391487276571655 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-31067318064669343068576220487572445106438148331252973574510455431243265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P07AtanDown ^ 2)) * q11EdgeS005G014082P07AtanH3) = N3.frac (-31067318064669343068576220487572445106438148331252973574510455431243265) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-31067318064669343068576220487572445106438148331252973574510455431243265 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19279981122238880910073391405734241448570132123975543671465115937062601211 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082P07AtanDown ^ 2)) * q11EdgeS005G014082P07AtanH3)) = N3.frac (19279981122238880910073391405734241448570132123975543671465115937062601211) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19279981122238880910073391405734241448570132123975543671465115937062601211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19279981122238880910073391405734241448570132123975543671465115937062601211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082P07AtanDown ^ 2)) * q11EdgeS005G014082P07AtanH3)) = q11EdgeS005G014082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P07AtanDown ^ 2) 2 3 q11EdgeS005G014082P07AtanH3 q11EdgeS005G014082P07AtanH2 q11EdgeS005G014082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c5a8327d4e516d45 : q11EdgeS005G014082P07AtanH1 = N3.frac (116690005728047322228588383256535172117468402253431527702706933546219361313791700325503049533683727) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G014082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P07AtanH1_exact : hsum (-q11EdgeS005G014082P07AtanDown ^ 2) 1 5 = q11EdgeS005G014082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G014082P07AtanDown = N3.frac (116815900929) (1099511627776) := by simp only [q11EdgeS005G014082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116815900929 : Int) * (116815900929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13645954709853943063041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P07AtanDown ^ 2) = (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) := pow_two q11EdgeS005G014082P07AtanDown
  have hBridge8 : (q11EdgeS005G014082P07AtanDown ^ 2) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P07AtanDown ^ 2)) = N3.frac (-13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P07AtanH1 = N3.frac (116690005728047322228588383256535172117468402253431527702706933546219361313791700325503049533683727) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5a8327d4e516d45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P07AtanH2 = N3.frac (19279981122238880910073391405734241448570132123975543671465115937062601211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82ae596206c7581e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-13645954709853943063041 : Int) * (19279981122238880910073391405734241448570132123975543671465115937062601211 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-263093749200910767712603527596731395226782158728124881460118294667574534714509975253288415942651 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P07AtanDown ^ 2)) * q11EdgeS005G014082P07AtanH2) = N3.frac (-263093749200910767712603527596731395226782158728124881460118294667574534714509975253288415942651) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-263093749200910767712603527596731395226782158728124881460118294667574534714509975253288415942651 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116690005728047322228588383256535172117468402253431527702706933546219361313791700325503049533683727 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082P07AtanDown ^ 2)) * q11EdgeS005G014082P07AtanH2)) = N3.frac (116690005728047322228588383256535172117468402253431527702706933546219361313791700325503049533683727) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116690005728047322228588383256535172117468402253431527702706933546219361313791700325503049533683727 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116690005728047322228588383256535172117468402253431527702706933546219361313791700325503049533683727 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082P07AtanDown ^ 2)) * q11EdgeS005G014082P07AtanH2)) = q11EdgeS005G014082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P07AtanDown ^ 2) 1 4 q11EdgeS005G014082P07AtanH2 q11EdgeS005G014082P07AtanH1 q11EdgeS005G014082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_01c8e63ced89e041 : q11EdgeS005G014082P07AtanH0 = N3.frac (141492961117027462114056312263995689229015095562858072781637382857271755288417427278814656712370302282501240901321606524411) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G014082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P07AtanH0_exact : hsum (-q11EdgeS005G014082P07AtanDown ^ 2) 0 6 = q11EdgeS005G014082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G014082P07AtanDown = N3.frac (116815900929) (1099511627776) := by simp only [q11EdgeS005G014082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116815900929 : Int) * (116815900929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13645954709853943063041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P07AtanDown ^ 2) = (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) := pow_two q11EdgeS005G014082P07AtanDown
  have hBridge8 : (q11EdgeS005G014082P07AtanDown ^ 2) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P07AtanDown ^ 2)) = N3.frac (-13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P07AtanH0 = N3.frac (141492961117027462114056312263995689229015095562858072781637382857271755288417427278814656712370302282501240901321606524411) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01c8e63ced89e041
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P07AtanH1 = N3.frac (116690005728047322228588383256535172117468402253431527702706933546219361313791700325503049533683727) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5a8327d4e516d45
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-13645954709853943063041 : Int) * (116690005728047322228588383256535172117468402253431527702706933546219361313791700325503049533683727 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-530782177752510317019242196169963859118723042749220424048881752463863922508838425815837718037278446473433557179505611269 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P07AtanDown ^ 2)) * q11EdgeS005G014082P07AtanH1) = N3.frac (-530782177752510317019242196169963859118723042749220424048881752463863922508838425815837718037278446473433557179505611269) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-530782177752510317019242196169963859118723042749220424048881752463863922508838425815837718037278446473433557179505611269 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141492961117027462114056312263995689229015095562858072781637382857271755288417427278814656712370302282501240901321606524411 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082P07AtanDown ^ 2)) * q11EdgeS005G014082P07AtanH1)) = N3.frac (141492961117027462114056312263995689229015095562858072781637382857271755288417427278814656712370302282501240901321606524411) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141492961117027462114056312263995689229015095562858072781637382857271755288417427278814656712370302282501240901321606524411 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141492961117027462114056312263995689229015095562858072781637382857271755288417427278814656712370302282501240901321606524411 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082P07AtanDown ^ 2)) * q11EdgeS005G014082P07AtanH1)) = q11EdgeS005G014082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P07AtanDown ^ 2) 0 5 q11EdgeS005G014082P07AtanH1 q11EdgeS005G014082P07AtanH0 q11EdgeS005G014082P07AtanH1_exact hBridge33
theorem q11EdgeS005G014082P07AtanP0_exact : (q11EdgeS005G014082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G014082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G014082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6845872cacd44cc0 : q11EdgeS005G014082P07AtanP1 = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G014082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P07AtanP1_exact : (q11EdgeS005G014082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G014082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G014082P07AtanP1 = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6845872cacd44cc0
  have hBridge2 : q11EdgeS005G014082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P07AtanDown = N3.frac (116815900929) (1099511627776) := by simp only [q11EdgeS005G014082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116815900929 : Int) * (116815900929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13645954709853943063041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P07AtanDown ^ 2) = (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) := pow_two q11EdgeS005G014082P07AtanDown
  have hBridge10 : (q11EdgeS005G014082P07AtanDown ^ 2) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13645954709853943063041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13645954709853943063041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P07AtanP0 * (q11EdgeS005G014082P07AtanDown ^ 2)) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13645954709853943063041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13645954709853943063041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P07AtanP0 * (q11EdgeS005G014082P07AtanDown ^ 2)) = q11EdgeS005G014082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P07AtanDown ^ 2) 0 q11EdgeS005G014082P07AtanP0 q11EdgeS005G014082P07AtanP1 q11EdgeS005G014082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_000cea4554600094 : q11EdgeS005G014082P07AtanP2 = N3.frac (186212079943385011406373654375053845300167681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G014082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P07AtanP2_exact : (q11EdgeS005G014082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G014082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G014082P07AtanP2 = N3.frac (186212079943385011406373654375053845300167681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_000cea4554600094
  have hBridge2 : q11EdgeS005G014082P07AtanP1 = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6845872cacd44cc0
  have hBridge3 : q11EdgeS005G014082P07AtanDown = N3.frac (116815900929) (1099511627776) := by simp only [q11EdgeS005G014082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116815900929 : Int) * (116815900929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13645954709853943063041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P07AtanDown ^ 2) = (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) := pow_two q11EdgeS005G014082P07AtanDown
  have hBridge10 : (q11EdgeS005G014082P07AtanDown ^ 2) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13645954709853943063041 : Int) * (13645954709853943063041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (186212079943385011406373654375053845300167681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P07AtanP1 * (q11EdgeS005G014082P07AtanDown ^ 2)) = N3.frac (186212079943385011406373654375053845300167681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (186212079943385011406373654375053845300167681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (186212079943385011406373654375053845300167681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P07AtanP1 * (q11EdgeS005G014082P07AtanDown ^ 2)) = q11EdgeS005G014082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P07AtanDown ^ 2) 1 q11EdgeS005G014082P07AtanP1 q11EdgeS005G014082P07AtanP2 q11EdgeS005G014082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_906cfc65755e9d0b : q11EdgeS005G014082P07AtanP3 = N3.frac (2541041609335133663722913040039131914009578836306490380584053777921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G014082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P07AtanP3_exact : (q11EdgeS005G014082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G014082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G014082P07AtanP3 = N3.frac (2541041609335133663722913040039131914009578836306490380584053777921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_906cfc65755e9d0b
  have hBridge2 : q11EdgeS005G014082P07AtanP2 = N3.frac (186212079943385011406373654375053845300167681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_000cea4554600094
  have hBridge3 : q11EdgeS005G014082P07AtanDown = N3.frac (116815900929) (1099511627776) := by simp only [q11EdgeS005G014082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116815900929 : Int) * (116815900929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13645954709853943063041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P07AtanDown ^ 2) = (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) := pow_two q11EdgeS005G014082P07AtanDown
  have hBridge10 : (q11EdgeS005G014082P07AtanDown ^ 2) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (186212079943385011406373654375053845300167681 : Int) * (13645954709853943063041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2541041609335133663722913040039131914009578836306490380584053777921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P07AtanP2 * (q11EdgeS005G014082P07AtanDown ^ 2)) = N3.frac (2541041609335133663722913040039131914009578836306490380584053777921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2541041609335133663722913040039131914009578836306490380584053777921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2541041609335133663722913040039131914009578836306490380584053777921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P07AtanP2 * (q11EdgeS005G014082P07AtanDown ^ 2)) = q11EdgeS005G014082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P07AtanDown ^ 2) 2 q11EdgeS005G014082P07AtanP2 q11EdgeS005G014082P07AtanP3 q11EdgeS005G014082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_644842f7372bfb6b : q11EdgeS005G014082P07AtanP4 = N3.frac (34674938716841610432814383810216194511157492773555289347484103555794858897667526716917761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G014082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P07AtanP4_exact : (q11EdgeS005G014082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G014082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G014082P07AtanP4 = N3.frac (34674938716841610432814383810216194511157492773555289347484103555794858897667526716917761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_644842f7372bfb6b
  have hBridge2 : q11EdgeS005G014082P07AtanP3 = N3.frac (2541041609335133663722913040039131914009578836306490380584053777921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_906cfc65755e9d0b
  have hBridge3 : q11EdgeS005G014082P07AtanDown = N3.frac (116815900929) (1099511627776) := by simp only [q11EdgeS005G014082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116815900929 : Int) * (116815900929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13645954709853943063041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P07AtanDown ^ 2) = (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) := pow_two q11EdgeS005G014082P07AtanDown
  have hBridge10 : (q11EdgeS005G014082P07AtanDown ^ 2) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2541041609335133663722913040039131914009578836306490380584053777921 : Int) * (13645954709853943063041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (34674938716841610432814383810216194511157492773555289347484103555794858897667526716917761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P07AtanP3 * (q11EdgeS005G014082P07AtanDown ^ 2)) = N3.frac (34674938716841610432814383810216194511157492773555289347484103555794858897667526716917761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34674938716841610432814383810216194511157492773555289347484103555794858897667526716917761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (34674938716841610432814383810216194511157492773555289347484103555794858897667526716917761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P07AtanP3 * (q11EdgeS005G014082P07AtanDown ^ 2)) = q11EdgeS005G014082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P07AtanDown ^ 2) 3 q11EdgeS005G014082P07AtanP3 q11EdgeS005G014082P07AtanP4 q11EdgeS005G014082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_92a02540ffdeec31 : q11EdgeS005G014082P07AtanP5 = N3.frac (473172643296981614871425655864193818446688559123210752372565866608800112610108236771621831218770004342835571201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G014082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P07AtanP5_exact : (q11EdgeS005G014082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G014082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G014082P07AtanP5 = N3.frac (473172643296981614871425655864193818446688559123210752372565866608800112610108236771621831218770004342835571201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_92a02540ffdeec31
  have hBridge2 : q11EdgeS005G014082P07AtanP4 = N3.frac (34674938716841610432814383810216194511157492773555289347484103555794858897667526716917761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_644842f7372bfb6b
  have hBridge3 : q11EdgeS005G014082P07AtanDown = N3.frac (116815900929) (1099511627776) := by simp only [q11EdgeS005G014082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116815900929 : Int) * (116815900929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13645954709853943063041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P07AtanDown ^ 2) = (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) := pow_two q11EdgeS005G014082P07AtanDown
  have hBridge10 : (q11EdgeS005G014082P07AtanDown ^ 2) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34674938716841610432814383810216194511157492773555289347484103555794858897667526716917761 : Int) * (13645954709853943063041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (473172643296981614871425655864193818446688559123210752372565866608800112610108236771621831218770004342835571201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P07AtanP4 * (q11EdgeS005G014082P07AtanDown ^ 2)) = N3.frac (473172643296981614871425655864193818446688559123210752372565866608800112610108236771621831218770004342835571201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (473172643296981614871425655864193818446688559123210752372565866608800112610108236771621831218770004342835571201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (473172643296981614871425655864193818446688559123210752372565866608800112610108236771621831218770004342835571201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P07AtanP4 * (q11EdgeS005G014082P07AtanDown ^ 2)) = q11EdgeS005G014082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P07AtanDown ^ 2) 4 q11EdgeS005G014082P07AtanP4 q11EdgeS005G014082P07AtanP5 q11EdgeS005G014082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b037ef44c8425655 : q11EdgeS005G014082P07AtanP6 = N3.frac (6456892460372486049305386335416576923276462842064265754478893525062636811660080166021381442374280165686329488924004615463792787082241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G014082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P07AtanP6_exact : (q11EdgeS005G014082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G014082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G014082P07AtanP6 = N3.frac (6456892460372486049305386335416576923276462842064265754478893525062636811660080166021381442374280165686329488924004615463792787082241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b037ef44c8425655
  have hBridge2 : q11EdgeS005G014082P07AtanP5 = N3.frac (473172643296981614871425655864193818446688559123210752372565866608800112610108236771621831218770004342835571201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_92a02540ffdeec31
  have hBridge3 : q11EdgeS005G014082P07AtanDown = N3.frac (116815900929) (1099511627776) := by simp only [q11EdgeS005G014082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116815900929 : Int) * (116815900929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13645954709853943063041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P07AtanDown ^ 2) = (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanDown) := pow_two q11EdgeS005G014082P07AtanDown
  have hBridge10 : (q11EdgeS005G014082P07AtanDown ^ 2) = N3.frac (13645954709853943063041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (473172643296981614871425655864193818446688559123210752372565866608800112610108236771621831218770004342835571201 : Int) * (13645954709853943063041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6456892460372486049305386335416576923276462842064265754478893525062636811660080166021381442374280165686329488924004615463792787082241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P07AtanP5 * (q11EdgeS005G014082P07AtanDown ^ 2)) = N3.frac (6456892460372486049305386335416576923276462842064265754478893525062636811660080166021381442374280165686329488924004615463792787082241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6456892460372486049305386335416576923276462842064265754478893525062636811660080166021381442374280165686329488924004615463792787082241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6456892460372486049305386335416576923276462842064265754478893525062636811660080166021381442374280165686329488924004615463792787082241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P07AtanP5 * (q11EdgeS005G014082P07AtanDown ^ 2)) = q11EdgeS005G014082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P07AtanDown ^ 2) 5 q11EdgeS005G014082P07AtanP5 q11EdgeS005G014082P07AtanP6 q11EdgeS005G014082P07AtanP5_exact hBridge19
def q11EdgeS005G014082P07AtanSeries : QI := ⟨((19981884823171307892001960627579845499979046725290765136229031486719531474180857426218332428723172316959403292492772296463262040249516641123218190612177325229 : Rat) / (55 * 2 ^ 520)), ((19981884823349386327507463948980067208243567045454593018761602914989469470425251196594507473155696588961240922735868580505359231420819763443753063543980454739 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS005G014082P07AtanShifted : QI := ⟨((6316130737503996920471423259134654087253067894617556442884283584003411553284589599845878759251896438466757873972968371388114565993332086339543822479116607128305253726849821 : Rat) / (5245208740234375 * 2 ^ 520)), ((6316130737520979803532171091691131180242848784520940127946919994695418598435450315772180707753425689076020188815142547085998981457526819912749444415131502082957236182676707 : Rat) / (5245208740234375 * 2 ^ 520))⟩
def q11EdgeS005G014082P07AtanPositive : QI := ⟨((6316130737503996920471423259134654087253067894617556442884283584003411553284589599845878759251896438466757873972968371388114565993332086339543822479116607128305253726849821 : Rat) / (5245208740234375 * 2 ^ 520)), ((6316130737520979803532171091691131180242848784520940127946919994695418598435450315772180707753425689076020188815142547085998981457526819912749444415131502082957236182676707 : Rat) / (5245208740234375 * 2 ^ 520))⟩
def q11EdgeS005G014082P07AtanValue : QI := ⟨((-385736216127 : Rat) / 1099511627776), ((-96434054031 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_1dd0926ab51c3f09 : q11EdgeS005G014082P07AtanSeries.lo = N3.frac (19981884823171307892001960627579845499979046725290765136229031486719531474180857426218332428723172316959403292492772296463262040249516641123218190612177325229) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b76c5bdaf3bbc3f6 : q11EdgeS005G014082P07AtanSeries.hi = N3.frac (19981884823349386327507463948980067208243567045454593018761602914989469470425251196594507473155696588961240922735868580505359231420819763443753063543980454739) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P07AtanSeries_exact : atser q11EdgeS005G014082P07AtanRatio = q11EdgeS005G014082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G014082P07AtanRatio q11EdgeS005G014082P07AtanDown q11EdgeS005G014082P07AtanUp q11EdgeS005G014082P07AtanH0 q11EdgeS005G014082P07AtanP6 q11EdgeS005G014082P07AtanSeries
    q11EdgeS005G014082P07AtanDown_exact q11EdgeS005G014082P07AtanUp_exact q11EdgeS005G014082P07AtanH0_exact q11EdgeS005G014082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P07AtanDown = N3.frac (116815900929) (1099511627776) := by simp only [q11EdgeS005G014082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082P07AtanUp = N3.frac (58407950465) (549755813888) := by simp only [q11EdgeS005G014082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082P07AtanH0 = N3.frac (141492961117027462114056312263995689229015095562858072781637382857271755288417427278814656712370302282501240901321606524411) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01c8e63ced89e041
  have hBridge7 : q11EdgeS005G014082P07AtanP6 = N3.frac (6456892460372486049305386335416576923276462842064265754478893525062636811660080166021381442374280165686329488924004615463792787082241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b037ef44c8425655
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (116815900929 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G014082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (116815900929 : Int) * (141492961117027462114056312263995689229015095562858072781637382857271755288417427278814656712370302282501240901321606524411 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (16528627727997529189287903071758008126659699795516296122147623966257900313001702006199074999065394080194447527448347452922715396077819 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanH0) = N3.frac (16528627727997529189287903071758008126659699795516296122147623966257900313001702006199074999065394080194447527448347452922715396077819) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (116815900929 : Int) * (6456892460372486049305386335416576923276462842064265754478893525062636811660080166021381442374280165686329488924004615463792787082241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (754267709960079388773092619424093213813770917436129042226333864045256560310392356698151566668113034372503970867797725969957159602383855631301889 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanP6) = N3.frac (754267709960079388773092619424093213813770917436129042226333864045256560310392356698151566668113034372503970867797725969957159602383855631301889) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (754267709960079388773092619424093213813770917436129042226333864045256560310392356698151566668113034372503970867797725969957159602383855631301889 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (58020593073852260674853278417237939524136224418163772478948758772712043100799412053703966666777925720961843912907517382304396892491065817792453 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanP6) / (13 : Rat)) = N3.frac (58020593073852260674853278417237939524136224418163772478948758772712043100799412053703966666777925720961843912907517382304396892491065817792453) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : ((16528627727997529189287903071758008126659699795516296122147623966257900313001702006199074999065394080194447527448347452922715396077819 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (58020593073852260674853278417237939524136224418163772478948758772712043100799412053703966666777925720961843912907517382304396892491065817792453 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (19981884823171307892001960627579845499979046725290765136229031486719531474180857426218332428723172316959403292492772296463262040249516641123218190612177325229 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanH0) - ((q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanP6) / (13 : Rat))) = N3.frac (19981884823171307892001960627579845499979046725290765136229031486719531474180857426218332428723172316959403292492772296463262040249516641123218190612177325229) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt37 : ((16528627727997529189287903071758008126659699795516296122147623966257900313001702006199074999065394080194447527448347452922715396077819 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (58020593073852260674853278417237939524136224418163772478948758772712043100799412053703966666777925720961843912907517382304396892491065817792453 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (19981884823177690157240084376254079360604942898638420120915029501692215837645855750959420364049079753292748864322078099293681867161570124781392207852134495059 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanH0) + ((q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanP6) / (13 : Rat))) = N3.frac (19981884823177690157240084376254079360604942898638420120915029501692215837645855750959420364049079753292748864322078099293681867161570124781392207852134495059) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((58407950465 : Int) * 1099511627776 - (116815900929 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G014082P07AtanUp - q11EdgeS005G014082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt47 : ((19981884823177690157240084376254079360604942898638420120915029501692215837645855750959420364049079753292748864322078099293681867161570124781392207852134495059 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 520 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (19981884823349386327507463948980067208243567045454593018761602914989469470425251196594507473155696588961240922735868580505359231420819763443753063543980454739 : Int) * ((55 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanH0) + ((q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G014082P07AtanUp - q11EdgeS005G014082P07AtanDown)) = N3.frac (19981884823349386327507463948980067208243567045454593018761602914989469470425251196594507473155696588961240922735868580505359231420819763443753063543980454739) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G014082P07AtanSeries.lo = N3.frac (19981884823171307892001960627579845499979046725290765136229031486719531474180857426218332428723172316959403292492772296463262040249516641123218190612177325229) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dd0926ab51c3f09
  have hBridge52 : q11EdgeS005G014082P07AtanSeries.hi = N3.frac (19981884823349386327507463948980067208243567045454593018761602914989469470425251196594507473155696588961240922735868580505359231420819763443753063543980454739) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b76c5bdaf3bbc3f6
  have hInt53 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt54 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (19981884823171307892001960627579845499979046725290765136229031486719531474180857426218332428723172316959403292492772296463262040249516641123218190612177325229 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (19981884823171307892001960627579845499979046725290765136229031486719531474180857426218332428723172316959403292492772296463262040249516641123218190612177325229 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanH0) - ((q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanP6) / (13 : Rat))) = q11EdgeS005G014082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt58 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (19981884823349386327507463948980067208243567045454593018761602914989469470425251196594507473155696588961240922735868580505359231420819763443753063543980454739 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (19981884823349386327507463948980067208243567045454593018761602914989469470425251196594507473155696588961240922735868580505359231420819763443753063543980454739 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanH0) + ((q11EdgeS005G014082P07AtanDown * q11EdgeS005G014082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G014082P07AtanUp - q11EdgeS005G014082P07AtanDown)) = q11EdgeS005G014082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e1a3f09d87f6ee6c : q11EdgeS005G014082P07AtanShifted.lo = N3.frac (6316130737503996920471423259134654087253067894617556442884283584003411553284589599845878759251896438466757873972968371388114565993332086339543822479116607128305253726849821) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4433a3a61f101d2 : q11EdgeS005G014082P07AtanShifted.hi = N3.frac (6316130737520979803532171091691131180242848784520940127946919994695418598435450315772180707753425689076020188815142547085998981457526819912749444415131502082957236182676707) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P07AtanShifted_exact : atanS q11EdgeS005G014082P07AtanReduced = q11EdgeS005G014082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G014082P07AtanReduced q11EdgeS005G014082P07AtanRatio q11EdgeS005G014082P07AtanIndex q11EdgeS005G014082P07AtanSeries q11EdgeS005G014082P07AtanShifted
    q11EdgeS005G014082P07AtanIndex_exact q11EdgeS005G014082P07AtanRatio_exact q11EdgeS005G014082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082P07AtanSeries.lo = N3.frac (19981884823171307892001960627579845499979046725290765136229031486719531474180857426218332428723172316959403292492772296463262040249516641123218190612177325229) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dd0926ab51c3f09
  have hBridge9 : q11EdgeS005G014082P07AtanSeries.hi = N3.frac (19981884823349386327507463948980067208243567045454593018761602914989469470425251196594507473155696588961240922735868580505359231420819763443753063543980454739) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b76c5bdaf3bbc3f6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt12 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt13 : ((244978663126864154172 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (19981884823171307892001960627579845499979046725290765136229031486719531474180857426218332428723172316959403292492772296463262040249516641123218190612177325229 : Int) * 1000000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (6316130737503996920471423259134654087253067894617556442884283584003411553284589599845878759251896438466757873972968371388114565993332086339543822479116607128305253726849821 : Int) * 1000000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G014082P07AtanSeries.lo) = N3.frac (6316130737503996920471423259134654087253067894617556442884283584003411553284589599845878759251896438466757873972968371388114565993332086339543822479116607128305253726849821) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt17 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt18 : ((244978663126864154174 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (19981884823349386327507463948980067208243567045454593018761602914989469470425251196594507473155696588961240922735868580505359231420819763443753063543980454739 : Int) * 1000000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (6316130737520979803532171091691131180242848784520940127946919994695418598435450315772180707753425689076020188815142547085998981457526819912749444415131502082957236182676707 : Int) * 1000000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G014082P07AtanSeries.hi) = N3.frac (6316130737520979803532171091691131180242848784520940127946919994695418598435450315772180707753425689076020188815142547085998981457526819912749444415131502082957236182676707) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G014082P07AtanShifted.lo = N3.frac (6316130737503996920471423259134654087253067894617556442884283584003411553284589599845878759251896438466757873972968371388114565993332086339543822479116607128305253726849821) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1a3f09d87f6ee6c
  have hBridge21 : q11EdgeS005G014082P07AtanShifted.hi = N3.frac (6316130737520979803532171091691131180242848784520940127946919994695418598435450315772180707753425689076020188815142547085998981457526819912749444415131502082957236182676707) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4433a3a61f101d2
  have hInt22 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt23 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt24 : (6316130737503996920471423259134654087253067894617556442884283584003411553284589599845878759251896438466757873972968371388114565993332086339543822479116607128305253726849821 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (6316130737503996920471423259134654087253067894617556442884283584003411553284589599845878759251896438466757873972968371388114565993332086339543822479116607128305253726849821 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G014082P07AtanSeries.lo) = q11EdgeS005G014082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt27 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt28 : (6316130737520979803532171091691131180242848784520940127946919994695418598435450315772180707753425689076020188815142547085998981457526819912749444415131502082957236182676707 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (6316130737520979803532171091691131180242848784520940127946919994695418598435450315772180707753425689076020188815142547085998981457526819912749444415131502082957236182676707 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G014082P07AtanSeries.hi) = q11EdgeS005G014082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G014082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ff23c022f84fe177 : q11EdgeS005G014082P07AtanPositive.lo = N3.frac (6316130737503996920471423259134654087253067894617556442884283584003411553284589599845878759251896438466757873972968371388114565993332086339543822479116607128305253726849821) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d5831dfd1097b46 : q11EdgeS005G014082P07AtanPositive.hi = N3.frac (6316130737520979803532171091691131180242848784520940127946919994695418598435450315772180707753425689076020188815142547085998981457526819912749444415131502082957236182676707) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P07AtanPositive_exact : atanP q11EdgeS005G014082P07AtanMagnitude = q11EdgeS005G014082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G014082P07AtanMagnitude q11EdgeS005G014082P07AtanReduced q11EdgeS005G014082P07AtanShifted q11EdgeS005G014082P07AtanPositive
    q11EdgeS005G014082P07AtanReduced_exact q11EdgeS005G014082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P07AtanMagnitude = N3.frac (11322853968159680797) (30939823421093750000) := by simp only [q11EdgeS005G014082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (30939823421093750000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (11322853968159680797 : Int) * 1 ≤ (1 : Int) * 30939823421093750000 := by decide +kernel
  have hBridge8 : q11EdgeS005G014082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P07AtanShifted.lo = N3.frac (6316130737503996920471423259134654087253067894617556442884283584003411553284589599845878759251896438466757873972968371388114565993332086339543822479116607128305253726849821) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1a3f09d87f6ee6c
  have hBridge10 : q11EdgeS005G014082P07AtanShifted.hi = N3.frac (6316130737520979803532171091691131180242848784520940127946919994695418598435450315772180707753425689076020188815142547085998981457526819912749444415131502082957236182676707) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4433a3a61f101d2
  have hBridge11 : q11EdgeS005G014082P07AtanPositive.lo = N3.frac (6316130737503996920471423259134654087253067894617556442884283584003411553284589599845878759251896438466757873972968371388114565993332086339543822479116607128305253726849821) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff23c022f84fe177
  have hBridge12 : q11EdgeS005G014082P07AtanPositive.hi = N3.frac (6316130737520979803532171091691131180242848784520940127946919994695418598435450315772180707753425689076020188815142547085998981457526819912749444415131502082957236182676707) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d5831dfd1097b46
  have hInt13 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt14 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt15 : (6316130737503996920471423259134654087253067894617556442884283584003411553284589599845878759251896438466757873972968371388114565993332086339543822479116607128305253726849821 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (6316130737503996920471423259134654087253067894617556442884283584003411553284589599845878759251896438466757873972968371388114565993332086339543822479116607128305253726849821 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G014082P07AtanShifted.lo = q11EdgeS005G014082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt18 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt19 : (6316130737520979803532171091691131180242848784520940127946919994695418598435450315772180707753425689076020188815142547085998981457526819912749444415131502082957236182676707 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (6316130737520979803532171091691131180242848784520940127946919994695418598435450315772180707753425689076020188815142547085998981457526819912749444415131502082957236182676707 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G014082P07AtanShifted.hi = q11EdgeS005G014082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G014082P07AtanValue_exact : atanI q11EdgeS005G014082P07AtanArgument = q11EdgeS005G014082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G014082P07AtanArgument q11EdgeS005G014082P07AtanMagnitude q11EdgeS005G014082P07AtanPositive q11EdgeS005G014082P07AtanValue
    q11EdgeS005G014082P07AtanMagnitude_exact q11EdgeS005G014082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P07AtanArgument = N3.frac (-11322853968159680797) (30939823421093750000) := by simp only [q11EdgeS005G014082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (30939823421093750000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-11322853968159680797 : Int) * 1 < (0 : Int) * 30939823421093750000 := by decide +kernel
  have hBridge8 : q11EdgeS005G014082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P07AtanPositive.lo = N3.frac (6316130737503996920471423259134654087253067894617556442884283584003411553284589599845878759251896438466757873972968371388114565993332086339543822479116607128305253726849821) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff23c022f84fe177
  have hBridge10 : q11EdgeS005G014082P07AtanPositive.hi = N3.frac (6316130737520979803532171091691131180242848784520940127946919994695418598435450315772180707753425689076020188815142547085998981457526819912749444415131502082957236182676707) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d5831dfd1097b46
  have hBridge11 : (-q11EdgeS005G014082P07AtanPositive.hi) = N3.frac (-6316130737520979803532171091691131180242848784520940127946919994695418598435450315772180707753425689076020188815142547085998981457526819912749444415131502082957236182676707) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (6316130737520979803532171091691131180242848784520940127946919994695418598435450315772180707753425689076020188815142547085998981457526819912749444415131502082957236182676707) (((5245208740234375 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((5245208740234375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt13 : (-385736216127 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) ≤ (-6316130737520979803532171091691131180242848784520940127946919994695418598435450315772180707753425689076020188815142547085998981457526819912749444415131502082957236182676707 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17629609542661135390125567997220622640605233883992784712639793821377614547284659385478332022702672748755655229926455179005739301206973527705356607538890656987049393670586368 rfl
  have hInt14 : (-6316130737520979803532171091691131180242848784520940127946919994695418598435450315772180707753425689076020188815142547085998981457526819912749444415131502082957236182676707 : Int) * 1099511627776 < ((-385736216127 : Int)+1) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 374038800767644894946975335331172696586297369244071629518308703151121332941050666379653485089800115574221532775125211544955609795396134087950294202677343012950606329413631 rfl
  have hBridge15 : (rdn (-q11EdgeS005G014082P07AtanPositive.hi)) = N3.frac (-385736216127) 1099511627776 := root129_rdn_cert (-385736216127 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G014082P07AtanPositive.lo) = N3.frac (-6316130737503996920471423259134654087253067894617556442884283584003411553284589599845878759251896438466757873972968371388114565993332086339543822479116607128305253726849821) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (6316130737503996920471423259134654087253067894617556442884283584003411553284589599845878759251896438466757873972968371388114565993332086339543822479116607128305253726849821) (((5245208740234375 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((5245208740234375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt18 : ((-385736216124 : Int)-1) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) < (-6316130737503996920471423259134654087253067894617556442884283584003411553284589599845878759251896438466757873972968371388114565993332086339543822479116607128305253726849821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 295190254255881286016497297367536757469410311019768466338305578602936042414222330759311369785174554788634161015208844443367635324184437340932474226805590578662835595771903 rfl
  have hInt19 : (-6316130737503996920471423259134654087253067894617556442884283584003411553284589599845878759251896438466757873972968371388114565993332086339543822479116607128305253726849821 : Int) * 1099511627776 ≤ (-385736216124 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17708458089172898999056046035184258579722120942217087875819796945925799837811487721098674138007298309541242601686371546107327275678185224452374427514762409421337164404228096 rfl
  have hBridge20 : (rup (-q11EdgeS005G014082P07AtanPositive.lo)) = N3.frac (-385736216124) 1099511627776 := root129_rup_cert (-385736216124 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G014082P07AtanValue.lo = N3.frac (-385736216127) (1099511627776) := by simp only [q11EdgeS005G014082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G014082P07AtanValue.hi = N3.frac (-96434054031) (274877906944) := by simp only [q11EdgeS005G014082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-385736216127 : Int) * 1099511627776 = (-385736216127 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G014082P07AtanPositive.hi)) = q11EdgeS005G014082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-385736216124 : Int) * 274877906944 = (-96434054031 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G014082P07AtanPositive.lo)) = q11EdgeS005G014082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G014082P07 : EV := ⟨⟨((-45975077293 : Rat) / 1099511627776), ((-2873442291 : Rat) / 68719476736)⟩, ⟨((161033450883 : Rat) / 1099511627776), ((80516726237 : Rat) / 549755813888)⟩, ⟨((-385736216127 : Rat) / 1099511627776), ((-96434054031 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G014082P07AtU_exact : edge q11EdgeS005G014082P07U q11EdgeS005G014082Y = q11EdgeS005G014082P07 := by
  refine q11Edge082_exact q11EdgeS005G014082P07U q11EdgeS005G014082Y q11EdgeS005G014082P07LogArgument q11EdgeS005G014082P07AtanArgument q11EdgeS005G014082P07LogValue q11EdgeS005G014082P07AtanValue q11EdgeS005G014082P07
    q11EdgeS005G014082P07LogArgument_exact q11EdgeS005G014082P07AtanArgument_exact q11EdgeS005G014082P07LogValue_exact q11EdgeS005G014082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P07U = N3.frac (-11322853968159680797) (28458007248400000625) := by simp only [q11EdgeS005G014082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (28458007248400000625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-11322853968159680797 : Int) * 1 < (0 : Int) * 28458007248400000625 := by decide +kernel
  have hBridge19 : q11EdgeS005G014082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (45532811597440001 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 45532811597440001 ≤ (49503717473750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G014082P07LogValue.lo = N3.frac (161033450883) (549755813888) := by simp only [q11EdgeS005G014082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G014082P07LogValue.hi = N3.frac (80516726237) (274877906944) := by simp only [q11EdgeS005G014082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (161033450883 : Int) * (1099511627776 : Int) = (161033450883 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P07LogValue.lo) = N3.frac (161033450883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (80516726237 : Int) * (549755813888 : Int) = (80516726237 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P07LogValue.hi) = N3.frac (80516726237) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G014082P07AtanValue.lo = N3.frac (-385736216127) (1099511627776) := by simp only [q11EdgeS005G014082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G014082P07AtanValue.hi = N3.frac (-96434054031) (274877906944) := by simp only [q11EdgeS005G014082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((80516726237 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-469239087651 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P07LogValue.hi) - (1 : Rat)) = N3.frac (-469239087651) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (28458007248400000625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (15644954936474745729376583680000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-11322853968159680797 : Int) * (-469239087651 : Int) * (15644954936474745729376583680000 : Int) = (5313125665624753620667664537847 : Int) * 28458007248400000625 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P07LogValue.hi) - (1 : Rat))) = N3.frac (5313125665624753620667664537847) (15644954936474745729376583680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (49503717473750000 : Int) * (-385736216127 : Int) * (3128990987294949145875316736 : Int) = (-1193461041409023528072890625 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G014082Y * q11EdgeS005G014082P07AtanValue.lo) = N3.frac (-1193461041409023528072890625) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15644954936474745729376583680000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (15644954936474745729376583680000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((5313125665624753620667664537847 : Int) * 3128990987294949145875316736 + (-1193461041409023528072890625 : Int) * 15644954936474745729376583680000) * (15644954936474745729376583680000 : Int) = (-654179541420364019696788587153 : Int) * 15644954936474745729376583680000 * 3128990987294949145875316736 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P07AtanValue.lo)) = N3.frac (-654179541420364019696788587153) (15644954936474745729376583680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((161033450883 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-938478176893 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P07LogValue.lo) - (1 : Rat)) = N3.frac (-938478176893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (28458007248400000625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (31289909872949491458753167360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-11322853968159680797 : Int) * (-938478176893 : Int) * (31289909872949491458753167360000 : Int) = (10626251349264167904677381223721 : Int) * 28458007248400000625 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P07LogValue.lo) - (1 : Rat))) = N3.frac (10626251349264167904677381223721) (31289909872949491458753167360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (782247746823737286468829184 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (49503717473750000 : Int) * (-96434054031 : Int) * (782247746823737286468829184 : Int) = (-298365260349935395261640625 : Int) * 45532811597440001 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G014082Y * q11EdgeS005G014082P07AtanValue.hi) = N3.frac (-298365260349935395261640625) (782247746823737286468829184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (31289909872949491458753167360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (782247746823737286468829184 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (31289909872949491458753167360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((10626251349264167904677381223721 : Int) * 782247746823737286468829184 + (-298365260349935395261640625 : Int) * 31289909872949491458753167360000) * (31289909872949491458753167360000 : Int) = (-1308359064733247905788243776279 : Int) * 31289909872949491458753167360000 * 782247746823737286468829184 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P07AtanValue.hi)) = N3.frac (-1308359064733247905788243776279) (31289909872949491458753167360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15644954936474745729376583680000 : Nat) := by decide +kernel
  have hInt79 : (-45975077293 : Int) * 15644954936474745729376583680000 ≤ (-654179541420364019696788587153 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-654179541420364019696788587153 : Int) * 1099511627776 < ((-45975077293 : Int)+1) * 15644954936474745729376583680000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P07AtanValue.lo))) = N3.frac (-45975077293) 1099511627776 := root129_rdn_cert (-45975077293 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (31289909872949491458753167360000 : Nat) := by decide +kernel
  have hInt83 : ((-45975076656 : Int)-1) * 31289909872949491458753167360000 < (-1308359064733247905788243776279 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-1308359064733247905788243776279 : Int) * 1099511627776 ≤ (-45975076656 : Int) * 31289909872949491458753167360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P07AtanValue.hi))) = N3.frac (-45975076656) 1099511627776 := root129_rup_cert (-45975076656 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G014082P07.g.lo = N3.frac (-45975077293) (1099511627776) := by simp only [q11EdgeS005G014082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-45975077293 : Int) * 1099511627776 = (-45975077293 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P07AtanValue.lo))) = q11EdgeS005G014082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G014082P07.g.hi = N3.frac (-2873442291) (68719476736) := by simp only [q11EdgeS005G014082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-45975076656 : Int) * 68719476736 = (-2873442291 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P07AtanValue.hi))) = q11EdgeS005G014082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G014082P07.l.lo = N3.frac (161033450883) (1099511627776) := by simp only [q11EdgeS005G014082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (161033450883 : Int) * 1099511627776 = (161033450883 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P07LogValue.lo) = q11EdgeS005G014082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G014082P07.l.hi = N3.frac (80516726237) (549755813888) := by simp only [q11EdgeS005G014082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (80516726237 : Int) * 549755813888 = (80516726237 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P07LogValue.hi) = q11EdgeS005G014082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G014082P07.a.lo = N3.frac (-385736216127) (1099511627776) := by simp only [q11EdgeS005G014082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-385736216127 : Int) * 1099511627776 = (-385736216127 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G014082P07AtanValue.lo = q11EdgeS005G014082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G014082P07.a.hi = N3.frac (-96434054031) (274877906944) := by simp only [q11EdgeS005G014082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-96434054031 : Int) * 274877906944 = (-96434054031 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G014082P07AtanValue.hi = q11EdgeS005G014082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G014082P07_exact : edge (q11EdgeS005G014082X - pinnedEdge 7) q11EdgeS005G014082Y = q11EdgeS005G014082P07 := by
  rw [q11EdgeS005G014082P07U_exact]
  exact q11EdgeS005G014082P07AtU_exact

end Li2Lean.P0.Q11Data
end
