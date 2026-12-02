/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G034.Coordinates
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

def q11EdgeS005G034082P06U : Rat := ((-304741869994859623610631 : Rat) / 276060572069952724405000)
def q11EdgeS005G034082P06LogArgument : Rat := ((99974951057924119583487411609364382277096218161 : Rat) / 76209439451589562229298702971681882604025000000)
def q11EdgeS005G034082P06AtanArgument : Rat := ((-304741869994859623610631 : Rat) / 84305063489450000000000)
theorem q11EdgeS005G034082P06U_exact : q11EdgeS005G034082X - pinnedEdge 6 = q11EdgeS005G034082P06U := by
  have hBridge1 : q11EdgeS005G034082X = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-28681297924906899205631 : Int) * 32 - (32 : Int) * 276060572069952724405000) * (276060572069952724405000 : Int) = (-304741869994859623610631 : Int) * 276060572069952724405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082X - pinnedEdge 6) = N3.frac (-304741869994859623610631) (276060572069952724405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G034082P06U = N3.frac (-304741869994859623610631) (276060572069952724405000) := by simp only [q11EdgeS005G034082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-304741869994859623610631 : Int) * 276060572069952724405000 = (-304741869994859623610631 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G034082X - pinnedEdge 6) = q11EdgeS005G034082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G034082P06LogArgument_exact : q11EdgeS005G034082P06U ^ 2 + q11EdgeS005G034082Y ^ 2 = q11EdgeS005G034082P06LogArgument := by
  have hBridge1 : q11EdgeS005G034082P06U = N3.frac (-304741869994859623610631) (276060572069952724405000) := by simp only [q11EdgeS005G034082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-304741869994859623610631 : Int) * (-304741869994859623610631 : Int) * (76209439451589562229298702971681882604025000000 : Int) = (92867607327963924173226109109364382277096218161 : Int) * 276060572069952724405000 * 276060572069952724405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P06U * q11EdgeS005G034082P06U) = N3.frac (92867607327963924173226109109364382277096218161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P06U ^ 2) = (q11EdgeS005G034082P06U * q11EdgeS005G034082P06U) := pow_two q11EdgeS005G034082P06U
  have hBridge8 : (q11EdgeS005G034082P06U ^ 2) = N3.frac (92867607327963924173226109109364382277096218161) (76209439451589562229298702971681882604025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3048377578063582489171948118867275304161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16861012697890000000 : Int) * (16861012697890000000 : Int) * (3048377578063582489171948118867275304161 : Int) = (284293749198407816410452100000000000000 : Int) * 55212114413990544881 * 55212114413990544881 := by decide +kernel
  have hBridge14 : (q11EdgeS005G034082Y * q11EdgeS005G034082Y) = N3.frac (284293749198407816410452100000000000000) (3048377578063582489171948118867275304161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G034082Y ^ 2) = (q11EdgeS005G034082Y * q11EdgeS005G034082Y) := pow_two q11EdgeS005G034082Y
  have hBridge16 : (q11EdgeS005G034082Y ^ 2) = N3.frac (284293749198407816410452100000000000000) (3048377578063582489171948118867275304161) := hBridge15.trans hBridge14
  have hInt17 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3048377578063582489171948118867275304161 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((92867607327963924173226109109364382277096218161 : Int) * 3048377578063582489171948118867275304161 + (284293749198407816410452100000000000000 : Int) * 76209439451589562229298702971681882604025000000) * (76209439451589562229298702971681882604025000000 : Int) = (99974951057924119583487411609364382277096218161 : Int) * 76209439451589562229298702971681882604025000000 * 3048377578063582489171948118867275304161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G034082P06U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = N3.frac (99974951057924119583487411609364382277096218161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082P06LogArgument = N3.frac (99974951057924119583487411609364382277096218161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (99974951057924119583487411609364382277096218161 : Int) * 76209439451589562229298702971681882604025000000 = (99974951057924119583487411609364382277096218161 : Int) * 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G034082P06U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = q11EdgeS005G034082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G034082P06AtanArgument_exact : q11EdgeS005G034082P06U / q11EdgeS005G034082Y = q11EdgeS005G034082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G034082P06U = N3.frac (-304741869994859623610631) (276060572069952724405000) := by simp only [q11EdgeS005G034082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16861012697890000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-304741869994859623610631 : Int) * 55212114413990544881 * (84305063489450000000000 : Int) = (-304741869994859623610631 : Int) * 276060572069952724405000 * (16861012697890000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P06U / q11EdgeS005G034082Y) = N3.frac (-304741869994859623610631) (84305063489450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G034082P06AtanArgument = N3.frac (-304741869994859623610631) (84305063489450000000000) := by simp only [q11EdgeS005G034082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-304741869994859623610631 : Int) * 84305063489450000000000 = (-304741869994859623610631 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082P06U / q11EdgeS005G034082Y) = q11EdgeS005G034082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G034082P06LogK : Int := 0
def q11EdgeS005G034082P06LogDown : Rat := ((1442388527793 : Rat) / 1099511627776)
def q11EdgeS005G034082P06LogUp : Rat := ((721194263897 : Rat) / 549755813888)
def q11EdgeS005G034082P06LogY : Rat := ((342876900017 : Rat) / 2541900155569)
theorem q11EdgeS005G034082P06LogK_exact : logRed q11EdgeS005G034082P06LogArgument = q11EdgeS005G034082P06LogK := by
  have hBridge1 : q11EdgeS005G034082P06LogArgument = N3.frac (99974951057924119583487411609364382277096218161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (76209439451589562229298702971681882604025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (21143550573735468520308045192794804526016831441 : Int) * 99974951057924119583487411609364382277096218161 + (-27737055265216980004054430069814729663191939412 : Int) * 76209439451589562229298702971681882604025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G034082P06LogArgument.num = (99974951057924119583487411609364382277096218161 : Int) ∧ q11EdgeS005G034082P06LogArgument.den = (76209439451589562229298702971681882604025000000 : Nat) := N3.canonical hInt2 (21143550573735468520308045192794804526016831441) (-27737055265216980004054430069814729663191939412) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 156 ≤ 99974951057924119583487411609364382277096218161 := by decide +kernel
  have hInt6 : (99974951057924119583487411609364382277096218161 : Nat) < 2 ^ (156 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 99974951057924119583487411609364382277096218161 = 156 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 155 ≤ 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hInt9 : (76209439451589562229298702971681882604025000000 : Nat) < 2 ^ (155 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 76209439451589562229298702971681882604025000000 = 155 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (152418878903179124458597405943363765208050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (99974951057924119583487411609364382277096218161 : Int) * 1 * (152418878903179124458597405943363765208050000000 : Int) = (99974951057924119583487411609364382277096218161 : Int) * 76209439451589562229298702971681882604025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P06LogArgument / pow2z (1 : Int)) = N3.frac (99974951057924119583487411609364382277096218161) (152418878903179124458597405943363765208050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (152418878903179124458597405943363765208050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (99974951057924119583487411609364382277096218161 : Int) * 3 ≤ (4 : Int) * 152418878903179124458597405943363765208050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G034082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (152418878903179124458597405943363765208050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (99974951057924119583487411609364382277096218161 : Int) * 3 < (2 : Int) * 152418878903179124458597405943363765208050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G034082P06LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (156 : Int) - 155 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G034082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G034082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 99974951057924119583487411609364382277096218161 : Int) - (Nat.log2 76209439451589562229298702971681882604025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G034082P06LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G034082P06LogDown_exact : rdn (q11EdgeS005G034082P06LogArgument / pow2z q11EdgeS005G034082P06LogK) = q11EdgeS005G034082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G034082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G034082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P06LogArgument = N3.frac (99974951057924119583487411609364382277096218161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (99974951057924119583487411609364382277096218161 : Int) * 1 * (76209439451589562229298702971681882604025000000 : Int) = (99974951057924119583487411609364382277096218161 : Int) * 76209439451589562229298702971681882604025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P06LogArgument / pow2z q11EdgeS005G034082P06LogK) = N3.frac (99974951057924119583487411609364382277096218161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (76209439451589562229298702971681882604025000000 : Nat) := by decide +kernel
  have hInt17 : (1442388527793 : Int) * 76209439451589562229298702971681882604025000000 ≤ (99974951057924119583487411609364382277096218161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (99974951057924119583487411609364382277096218161 : Int) * 1099511627776 < ((1442388527793 : Int)+1) * 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G034082P06LogArgument / pow2z q11EdgeS005G034082P06LogK)) = N3.frac (1442388527793) 1099511627776 := root129_rdn_cert (1442388527793 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082P06LogDown = N3.frac (1442388527793) (1099511627776) := by simp only [q11EdgeS005G034082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1442388527793 : Int) * 1099511627776 = (1442388527793 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G034082P06LogArgument / pow2z q11EdgeS005G034082P06LogK)) = q11EdgeS005G034082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082P06LogUp_exact : rup (q11EdgeS005G034082P06LogArgument / pow2z q11EdgeS005G034082P06LogK) = q11EdgeS005G034082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G034082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G034082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P06LogArgument = N3.frac (99974951057924119583487411609364382277096218161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (99974951057924119583487411609364382277096218161 : Int) * 1 * (76209439451589562229298702971681882604025000000 : Int) = (99974951057924119583487411609364382277096218161 : Int) * 76209439451589562229298702971681882604025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P06LogArgument / pow2z q11EdgeS005G034082P06LogK) = N3.frac (99974951057924119583487411609364382277096218161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (76209439451589562229298702971681882604025000000 : Nat) := by decide +kernel
  have hInt17 : ((1442388527794 : Int)-1) * 76209439451589562229298702971681882604025000000 < (99974951057924119583487411609364382277096218161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (99974951057924119583487411609364382277096218161 : Int) * 1099511627776 ≤ (1442388527794 : Int) * 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G034082P06LogArgument / pow2z q11EdgeS005G034082P06LogK)) = N3.frac (1442388527794) 1099511627776 := root129_rup_cert (1442388527794 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082P06LogUp = N3.frac (721194263897) (549755813888) := by simp only [q11EdgeS005G034082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1442388527794 : Int) * 549755813888 = (721194263897 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G034082P06LogArgument / pow2z q11EdgeS005G034082P06LogK)) = q11EdgeS005G034082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082P06LogY_exact : logCoordinate q11EdgeS005G034082P06LogDown = q11EdgeS005G034082P06LogY := by
  have hBridge1 : q11EdgeS005G034082P06LogDown = N3.frac (1442388527793) (1099511627776) := by simp only [q11EdgeS005G034082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1442388527793 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (342876900017 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082P06LogDown - (1 : Rat)) = N3.frac (342876900017) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1442388527793 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2541900155569 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082P06LogDown + (1 : Rat)) = N3.frac (2541900155569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (342876900017 : Int) * 1099511627776 * (2541900155569 : Int) = (342876900017 : Int) * 1099511627776 * (2541900155569 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G034082P06LogDown - (1 : Rat)) / (q11EdgeS005G034082P06LogDown + (1 : Rat))) = N3.frac (342876900017) (2541900155569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G034082P06LogDown = ((q11EdgeS005G034082P06LogDown - (1 : Rat)) / (q11EdgeS005G034082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G034082P06LogDown = N3.frac (342876900017) (2541900155569) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G034082P06LogY = N3.frac (342876900017) (2541900155569) := by simp only [q11EdgeS005G034082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (342876900017 : Int) * 2541900155569 = (342876900017 : Int) * 2541900155569 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G034082P06LogDown = q11EdgeS005G034082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G034082P06LogH0 : Rat := ((39259354993436724927285872107393332079741971597549669847942835885638242722025313763208339026871854633259916363491805056345320428 : Rat) / 39020076455364418021521690615449020163859858421397664207490312656711852532382000663660680443926806393499910647677874212293135465)
def q11EdgeS005G034082P06LogH1 : Rat := ((2035294655459630862632590080591688857897309008883806111548420274191144216195433409207056096563614650467 : Rat) / 6039084975801257188596374029825445689507517689652245866936130359743129134110178888527861653155431181065)
def q11EdgeS005G034082P06LogH2 : Rat := ((189396605323172947113810428082409712527102674483796008625540438021655424570208 : Rat) / 934661093928598858675031305383083939945351464944278409078565427485955886730665)
def q11EdgeS005G034082P06LogH3 : Rat := ((4192396684695070404764759424984192899036824801932335 : Rat) / 28931249154608831828096439273762432863929099298228853)
def q11EdgeS005G034082P06LogH4 : Rat := ((72131901526786180750253972 : Rat) / 639664383687288933769662339)
def q11EdgeS005G034082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082P06LogP1 : Rat := ((117564568565267814600289 : Rat) / 6461256400881706401713761)
def q11EdgeS005G034082P06LogP2 : Rat := ((13821427781937557175101840143290697956838883521 : Rat) / 41747834277934822262765424637463828086477776765121)
def q11EdgeS005G034082P06LogP3 : Rat := ((1624910194139495389217710883112375667974334105121095751929149643937569 : Rat) / 269743461451255081868695903429461454529682962465881214741288723661170530081)
def q11EdgeS005G034082P06LogP4 : Rat := ((191031865931315341534335923177983089538166582651514734822278691103588268392457291713805357441 : Rat) / 1742881666897909722538636083643707269699139304372942530140297362119229187333384960614101487202144641)
def q11EdgeS005G034082P06LogP5 : Rat := ((22458578900433171173266684997121597323655284742255608924064288770273080894064737192915031904099613695751208186900449 : Rat) / 11261205326223497264508424420043007262297217437632803523085227317954358595204040595573067949185225510389584602504437002104801)
def q11EdgeS005G034082P06LogP6 : Rat := ((2640333139018452595931171162241083990604096413208271840356651621892995731394415053770185410852491910076292084692814091167949253154769629761 : Rat) / 72761534995704736357831910007492846509353804592027812099271158122969258051378371738937488393759970607989354625890634101526841963101622973590525866561)
theorem q11EdgeS005G034082P06LogH6_exact : hsum (q11EdgeS005G034082P06LogY ^ 2) 6 0 = q11EdgeS005G034082P06LogH6 := by
  have hBridge1 : q11EdgeS005G034082P06LogY = N3.frac (342876900017) (2541900155569) := by simp only [q11EdgeS005G034082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (342876900017 : Int) * (342876900017 : Int) * (6461256400881706401713761 : Int) = (117564568565267814600289 : Int) * 2541900155569 * 2541900155569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) = N3.frac (117564568565267814600289) (6461256400881706401713761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P06LogY ^ 2) = (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) := pow_two q11EdgeS005G034082P06LogY
  have hBridge8 : (q11EdgeS005G034082P06LogY ^ 2) = N3.frac (117564568565267814600289) (6461256400881706401713761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G034082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G034082P06LogH5_exact : hsum (q11EdgeS005G034082P06LogY ^ 2) 5 1 = q11EdgeS005G034082P06LogH5 := by
  have hBridge1 : q11EdgeS005G034082P06LogY = N3.frac (342876900017) (2541900155569) := by simp only [q11EdgeS005G034082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (342876900017 : Int) * (342876900017 : Int) * (6461256400881706401713761 : Int) = (117564568565267814600289 : Int) * 2541900155569 * 2541900155569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) = N3.frac (117564568565267814600289) (6461256400881706401713761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P06LogY ^ 2) = (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) := pow_two q11EdgeS005G034082P06LogY
  have hBridge8 : (q11EdgeS005G034082P06LogY ^ 2) = N3.frac (117564568565267814600289) (6461256400881706401713761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117564568565267814600289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6461256400881706401713761 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P06LogY ^ 2) * q11EdgeS005G034082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082P06LogY ^ 2) * q11EdgeS005G034082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082P06LogY ^ 2) * q11EdgeS005G034082P06LogH6)) = q11EdgeS005G034082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P06LogY ^ 2) 5 0 q11EdgeS005G034082P06LogH6 q11EdgeS005G034082P06LogH5 q11EdgeS005G034082P06LogH6_exact hBridge32
theorem q11EdgeS005G034082P06LogH4_exact : hsum (q11EdgeS005G034082P06LogY ^ 2) 4 2 = q11EdgeS005G034082P06LogH4 := by
  have hBridge1 : q11EdgeS005G034082P06LogY = N3.frac (342876900017) (2541900155569) := by simp only [q11EdgeS005G034082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (342876900017 : Int) * (342876900017 : Int) * (6461256400881706401713761 : Int) = (117564568565267814600289 : Int) * 2541900155569 * 2541900155569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) = N3.frac (117564568565267814600289) (6461256400881706401713761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P06LogY ^ 2) = (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) := pow_two q11EdgeS005G034082P06LogY
  have hBridge8 : (q11EdgeS005G034082P06LogY ^ 2) = N3.frac (117564568565267814600289) (6461256400881706401713761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P06LogH4 = N3.frac (72131901526786180750253972) (639664383687288933769662339) := by simp only [q11EdgeS005G034082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71073820409698770418851371 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117564568565267814600289 : Int) * (1 : Int) * (71073820409698770418851371 : Int) = (117564568565267814600289 : Int) * 6461256400881706401713761 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P06LogY ^ 2) * q11EdgeS005G034082P06LogH5) = N3.frac (117564568565267814600289) (71073820409698770418851371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71073820409698770418851371 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (639664383687288933769662339 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71073820409698770418851371 + (117564568565267814600289 : Int) * 9) * (639664383687288933769662339 : Int) = (72131901526786180750253972 : Int) * 9 * 71073820409698770418851371 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082P06LogY ^ 2) * q11EdgeS005G034082P06LogH5)) = N3.frac (72131901526786180750253972) (639664383687288933769662339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (639664383687288933769662339 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (639664383687288933769662339 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72131901526786180750253972 : Int) * 639664383687288933769662339 = (72131901526786180750253972 : Int) * 639664383687288933769662339 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082P06LogY ^ 2) * q11EdgeS005G034082P06LogH5)) = q11EdgeS005G034082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P06LogY ^ 2) 4 1 q11EdgeS005G034082P06LogH5 q11EdgeS005G034082P06LogH4 q11EdgeS005G034082P06LogH5_exact hBridge32
theorem q11EdgeS005G034082P06LogH3_exact : hsum (q11EdgeS005G034082P06LogY ^ 2) 3 3 = q11EdgeS005G034082P06LogH3 := by
  have hBridge1 : q11EdgeS005G034082P06LogY = N3.frac (342876900017) (2541900155569) := by simp only [q11EdgeS005G034082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (342876900017 : Int) * (342876900017 : Int) * (6461256400881706401713761 : Int) = (117564568565267814600289 : Int) * 2541900155569 * 2541900155569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) = N3.frac (117564568565267814600289) (6461256400881706401713761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P06LogY ^ 2) = (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) := pow_two q11EdgeS005G034082P06LogY
  have hBridge8 : (q11EdgeS005G034082P06LogY ^ 2) = N3.frac (117564568565267814600289) (6461256400881706401713761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P06LogH3 = N3.frac (4192396684695070404764759424984192899036824801932335) (28931249154608831828096439273762432863929099298228853) := by simp only [q11EdgeS005G034082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P06LogH4 = N3.frac (72131901526786180750253972) (639664383687288933769662339) := by simp only [q11EdgeS005G034082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (639664383687288933769662339 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4133035593515547404013777039108918980561299899746979 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117564568565267814600289 : Int) * (72131901526786180750253972 : Int) * (4133035593515547404013777039108918980561299899746979 : Int) = (8480155882789000107283197982181988353646414597908 : Int) * 6461256400881706401713761 * 639664383687288933769662339 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P06LogY ^ 2) * q11EdgeS005G034082P06LogH4) = N3.frac (8480155882789000107283197982181988353646414597908) (4133035593515547404013777039108918980561299899746979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4133035593515547404013777039108918980561299899746979 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28931249154608831828096439273762432863929099298228853 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4133035593515547404013777039108918980561299899746979 + (8480155882789000107283197982181988353646414597908 : Int) * 7) * (28931249154608831828096439273762432863929099298228853 : Int) = (4192396684695070404764759424984192899036824801932335 : Int) * 7 * 4133035593515547404013777039108918980561299899746979 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082P06LogY ^ 2) * q11EdgeS005G034082P06LogH4)) = N3.frac (4192396684695070404764759424984192899036824801932335) (28931249154608831828096439273762432863929099298228853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28931249154608831828096439273762432863929099298228853 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28931249154608831828096439273762432863929099298228853 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4192396684695070404764759424984192899036824801932335 : Int) * 28931249154608831828096439273762432863929099298228853 = (4192396684695070404764759424984192899036824801932335 : Int) * 28931249154608831828096439273762432863929099298228853 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082P06LogY ^ 2) * q11EdgeS005G034082P06LogH4)) = q11EdgeS005G034082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P06LogY ^ 2) 3 2 q11EdgeS005G034082P06LogH4 q11EdgeS005G034082P06LogH3 q11EdgeS005G034082P06LogH4_exact hBridge32
theorem q11EdgeS005G034082P06LogH2_exact : hsum (q11EdgeS005G034082P06LogY ^ 2) 2 4 = q11EdgeS005G034082P06LogH2 := by
  have hBridge1 : q11EdgeS005G034082P06LogY = N3.frac (342876900017) (2541900155569) := by simp only [q11EdgeS005G034082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (342876900017 : Int) * (342876900017 : Int) * (6461256400881706401713761 : Int) = (117564568565267814600289 : Int) * 2541900155569 * 2541900155569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) = N3.frac (117564568565267814600289) (6461256400881706401713761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P06LogY ^ 2) = (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) := pow_two q11EdgeS005G034082P06LogY
  have hBridge8 : (q11EdgeS005G034082P06LogY ^ 2) = N3.frac (117564568565267814600289) (6461256400881706401713761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P06LogH2 = N3.frac (189396605323172947113810428082409712527102674483796008625540438021655424570208) (934661093928598858675031305383083939945351464944278409078565427485955886730665) := by simp only [q11EdgeS005G034082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P06LogH3 = N3.frac (4192396684695070404764759424984192899036824801932335) (28931249154608831828096439273762432863929099298228853) := by simp only [q11EdgeS005G034082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28931249154608831828096439273762432863929099298228853 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (186932218785719771735006261076616787989070292988855681815713085497191177346133 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117564568565267814600289 : Int) * (4192396684695070404764759424984192899036824801932335 : Int) * (186932218785719771735006261076616787989070292988855681815713085497191177346133 : Int) = (492877307490635075760833401158584907606476298988065361965470504892849444815 : Int) * 6461256400881706401713761 * 28931249154608831828096439273762432863929099298228853 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P06LogY ^ 2) * q11EdgeS005G034082P06LogH3) = N3.frac (492877307490635075760833401158584907606476298988065361965470504892849444815) (186932218785719771735006261076616787989070292988855681815713085497191177346133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (186932218785719771735006261076616787989070292988855681815713085497191177346133 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (934661093928598858675031305383083939945351464944278409078565427485955886730665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 186932218785719771735006261076616787989070292988855681815713085497191177346133 + (492877307490635075760833401158584907606476298988065361965470504892849444815 : Int) * 5) * (934661093928598858675031305383083939945351464944278409078565427485955886730665 : Int) = (189396605323172947113810428082409712527102674483796008625540438021655424570208 : Int) * 5 * 186932218785719771735006261076616787989070292988855681815713085497191177346133 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082P06LogY ^ 2) * q11EdgeS005G034082P06LogH3)) = N3.frac (189396605323172947113810428082409712527102674483796008625540438021655424570208) (934661093928598858675031305383083939945351464944278409078565427485955886730665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (934661093928598858675031305383083939945351464944278409078565427485955886730665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (934661093928598858675031305383083939945351464944278409078565427485955886730665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (189396605323172947113810428082409712527102674483796008625540438021655424570208 : Int) * 934661093928598858675031305383083939945351464944278409078565427485955886730665 = (189396605323172947113810428082409712527102674483796008625540438021655424570208 : Int) * 934661093928598858675031305383083939945351464944278409078565427485955886730665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082P06LogY ^ 2) * q11EdgeS005G034082P06LogH3)) = q11EdgeS005G034082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P06LogY ^ 2) 2 3 q11EdgeS005G034082P06LogH3 q11EdgeS005G034082P06LogH2 q11EdgeS005G034082P06LogH3_exact hBridge32
theorem q11EdgeS005G034082P06LogH1_exact : hsum (q11EdgeS005G034082P06LogY ^ 2) 1 5 = q11EdgeS005G034082P06LogH1 := by
  have hBridge1 : q11EdgeS005G034082P06LogY = N3.frac (342876900017) (2541900155569) := by simp only [q11EdgeS005G034082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (342876900017 : Int) * (342876900017 : Int) * (6461256400881706401713761 : Int) = (117564568565267814600289 : Int) * 2541900155569 * 2541900155569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) = N3.frac (117564568565267814600289) (6461256400881706401713761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P06LogY ^ 2) = (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) := pow_two q11EdgeS005G034082P06LogY
  have hBridge8 : (q11EdgeS005G034082P06LogY ^ 2) = N3.frac (117564568565267814600289) (6461256400881706401713761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P06LogH1 = N3.frac (2035294655459630862632590080591688857897309008883806111548420274191144216195433409207056096563614650467) (6039084975801257188596374029825445689507517689652245866936130359743129134110178888527861653155431181065) := by simp only [q11EdgeS005G034082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P06LogH2 = N3.frac (189396605323172947113810428082409712527102674483796008625540438021655424570208) (934661093928598858675031305383083939945351464944278409078565427485955886730665) := by simp only [q11EdgeS005G034082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (934661093928598858675031305383083939945351464944278409078565427485955886730665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6039084975801257188596374029825445689507517689652245866936130359743129134110178888527861653155431181065 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117564568565267814600289 : Int) * (189396605323172947113810428082409712527102674483796008625540438021655424570208 : Int) * (6039084975801257188596374029825445689507517689652245866936130359743129134110178888527861653155431181065 : Int) = (22266330192545133100465403983206961394803112333057489236376820943434504825373779697768878845137590112 : Int) * 6461256400881706401713761 * 934661093928598858675031305383083939945351464944278409078565427485955886730665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P06LogY ^ 2) * q11EdgeS005G034082P06LogH2) = N3.frac (22266330192545133100465403983206961394803112333057489236376820943434504825373779697768878845137590112) (6039084975801257188596374029825445689507517689652245866936130359743129134110178888527861653155431181065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6039084975801257188596374029825445689507517689652245866936130359743129134110178888527861653155431181065 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6039084975801257188596374029825445689507517689652245866936130359743129134110178888527861653155431181065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6039084975801257188596374029825445689507517689652245866936130359743129134110178888527861653155431181065 + (22266330192545133100465403983206961394803112333057489236376820943434504825373779697768878845137590112 : Int) * 3) * (6039084975801257188596374029825445689507517689652245866936130359743129134110178888527861653155431181065 : Int) = (2035294655459630862632590080591688857897309008883806111548420274191144216195433409207056096563614650467 : Int) * 3 * 6039084975801257188596374029825445689507517689652245866936130359743129134110178888527861653155431181065 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082P06LogY ^ 2) * q11EdgeS005G034082P06LogH2)) = N3.frac (2035294655459630862632590080591688857897309008883806111548420274191144216195433409207056096563614650467) (6039084975801257188596374029825445689507517689652245866936130359743129134110178888527861653155431181065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6039084975801257188596374029825445689507517689652245866936130359743129134110178888527861653155431181065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6039084975801257188596374029825445689507517689652245866936130359743129134110178888527861653155431181065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2035294655459630862632590080591688857897309008883806111548420274191144216195433409207056096563614650467 : Int) * 6039084975801257188596374029825445689507517689652245866936130359743129134110178888527861653155431181065 = (2035294655459630862632590080591688857897309008883806111548420274191144216195433409207056096563614650467 : Int) * 6039084975801257188596374029825445689507517689652245866936130359743129134110178888527861653155431181065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082P06LogY ^ 2) * q11EdgeS005G034082P06LogH2)) = q11EdgeS005G034082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P06LogY ^ 2) 1 4 q11EdgeS005G034082P06LogH2 q11EdgeS005G034082P06LogH1 q11EdgeS005G034082P06LogH2_exact hBridge32
theorem q11EdgeS005G034082P06LogH0_exact : hsum (q11EdgeS005G034082P06LogY ^ 2) 0 6 = q11EdgeS005G034082P06LogH0 := by
  have hBridge1 : q11EdgeS005G034082P06LogY = N3.frac (342876900017) (2541900155569) := by simp only [q11EdgeS005G034082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (342876900017 : Int) * (342876900017 : Int) * (6461256400881706401713761 : Int) = (117564568565267814600289 : Int) * 2541900155569 * 2541900155569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) = N3.frac (117564568565267814600289) (6461256400881706401713761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P06LogY ^ 2) = (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) := pow_two q11EdgeS005G034082P06LogY
  have hBridge8 : (q11EdgeS005G034082P06LogY ^ 2) = N3.frac (117564568565267814600289) (6461256400881706401713761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P06LogH0 = N3.frac (39259354993436724927285872107393332079741971597549669847942835885638242722025313763208339026871854633259916363491805056345320428) (39020076455364418021521690615449020163859858421397664207490312656711852532382000663660680443926806393499910647677874212293135465) := by simp only [q11EdgeS005G034082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P06LogH1 = N3.frac (2035294655459630862632590080591688857897309008883806111548420274191144216195433409207056096563614650467) (6039084975801257188596374029825445689507517689652245866936130359743129134110178888527861653155431181065) := by simp only [q11EdgeS005G034082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6039084975801257188596374029825445689507517689652245866936130359743129134110178888527861653155431181065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39020076455364418021521690615449020163859858421397664207490312656711852532382000663660680443926806393499910647677874212293135465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117564568565267814600289 : Int) * (2035294655459630862632590080591688857897309008883806111548420274191144216195433409207056096563614650467 : Int) * (39020076455364418021521690615449020163859858421397664207490312656711852532382000663660680443926806393499910647677874212293135465 : Int) = (239278538072306905764181491944311915882113176152005640452523228926390189643313099547658582945048239760005715813930844052184963 : Int) * 6461256400881706401713761 * 6039084975801257188596374029825445689507517689652245866936130359743129134110178888527861653155431181065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P06LogY ^ 2) * q11EdgeS005G034082P06LogH1) = N3.frac (239278538072306905764181491944311915882113176152005640452523228926390189643313099547658582945048239760005715813930844052184963) (39020076455364418021521690615449020163859858421397664207490312656711852532382000663660680443926806393499910647677874212293135465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39020076455364418021521690615449020163859858421397664207490312656711852532382000663660680443926806393499910647677874212293135465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (39020076455364418021521690615449020163859858421397664207490312656711852532382000663660680443926806393499910647677874212293135465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39020076455364418021521690615449020163859858421397664207490312656711852532382000663660680443926806393499910647677874212293135465 + (239278538072306905764181491944311915882113176152005640452523228926390189643313099547658582945048239760005715813930844052184963 : Int) * 1) * (39020076455364418021521690615449020163859858421397664207490312656711852532382000663660680443926806393499910647677874212293135465 : Int) = (39259354993436724927285872107393332079741971597549669847942835885638242722025313763208339026871854633259916363491805056345320428 : Int) * 1 * 39020076455364418021521690615449020163859858421397664207490312656711852532382000663660680443926806393499910647677874212293135465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082P06LogY ^ 2) * q11EdgeS005G034082P06LogH1)) = N3.frac (39259354993436724927285872107393332079741971597549669847942835885638242722025313763208339026871854633259916363491805056345320428) (39020076455364418021521690615449020163859858421397664207490312656711852532382000663660680443926806393499910647677874212293135465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39020076455364418021521690615449020163859858421397664207490312656711852532382000663660680443926806393499910647677874212293135465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (39020076455364418021521690615449020163859858421397664207490312656711852532382000663660680443926806393499910647677874212293135465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (39259354993436724927285872107393332079741971597549669847942835885638242722025313763208339026871854633259916363491805056345320428 : Int) * 39020076455364418021521690615449020163859858421397664207490312656711852532382000663660680443926806393499910647677874212293135465 = (39259354993436724927285872107393332079741971597549669847942835885638242722025313763208339026871854633259916363491805056345320428 : Int) * 39020076455364418021521690615449020163859858421397664207490312656711852532382000663660680443926806393499910647677874212293135465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082P06LogY ^ 2) * q11EdgeS005G034082P06LogH1)) = q11EdgeS005G034082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P06LogY ^ 2) 0 5 q11EdgeS005G034082P06LogH1 q11EdgeS005G034082P06LogH0 q11EdgeS005G034082P06LogH1_exact hBridge32
theorem q11EdgeS005G034082P06LogP0_exact : (q11EdgeS005G034082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G034082P06LogP0 := by
  have hBridge1 : q11EdgeS005G034082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G034082P06LogP1_exact : (q11EdgeS005G034082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G034082P06LogP1 := by
  have hBridge1 : q11EdgeS005G034082P06LogP1 = N3.frac (117564568565267814600289) (6461256400881706401713761) := by simp only [q11EdgeS005G034082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P06LogY = N3.frac (342876900017) (2541900155569) := by simp only [q11EdgeS005G034082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (342876900017 : Int) * (342876900017 : Int) * (6461256400881706401713761 : Int) = (117564568565267814600289 : Int) * 2541900155569 * 2541900155569 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) = N3.frac (117564568565267814600289) (6461256400881706401713761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P06LogY ^ 2) = (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) := pow_two q11EdgeS005G034082P06LogY
  have hBridge10 : (q11EdgeS005G034082P06LogY ^ 2) = N3.frac (117564568565267814600289) (6461256400881706401713761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (117564568565267814600289 : Int) * (6461256400881706401713761 : Int) = (117564568565267814600289 : Int) * 1 * 6461256400881706401713761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P06LogP0 * (q11EdgeS005G034082P06LogY ^ 2)) = N3.frac (117564568565267814600289) (6461256400881706401713761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (117564568565267814600289 : Int) * 6461256400881706401713761 = (117564568565267814600289 : Int) * 6461256400881706401713761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P06LogP0 * (q11EdgeS005G034082P06LogY ^ 2)) = q11EdgeS005G034082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P06LogY ^ 2) 0 q11EdgeS005G034082P06LogP0 q11EdgeS005G034082P06LogP1 q11EdgeS005G034082P06LogP0_exact hBridge19
theorem q11EdgeS005G034082P06LogP2_exact : (q11EdgeS005G034082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G034082P06LogP2 := by
  have hBridge1 : q11EdgeS005G034082P06LogP2 = N3.frac (13821427781937557175101840143290697956838883521) (41747834277934822262765424637463828086477776765121) := by simp only [q11EdgeS005G034082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P06LogP1 = N3.frac (117564568565267814600289) (6461256400881706401713761) := by simp only [q11EdgeS005G034082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P06LogY = N3.frac (342876900017) (2541900155569) := by simp only [q11EdgeS005G034082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (342876900017 : Int) * (342876900017 : Int) * (6461256400881706401713761 : Int) = (117564568565267814600289 : Int) * 2541900155569 * 2541900155569 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) = N3.frac (117564568565267814600289) (6461256400881706401713761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P06LogY ^ 2) = (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) := pow_two q11EdgeS005G034082P06LogY
  have hBridge10 : (q11EdgeS005G034082P06LogY ^ 2) = N3.frac (117564568565267814600289) (6461256400881706401713761) := hBridge9.trans hBridge8
  have hInt11 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (41747834277934822262765424637463828086477776765121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (117564568565267814600289 : Int) * (117564568565267814600289 : Int) * (41747834277934822262765424637463828086477776765121 : Int) = (13821427781937557175101840143290697956838883521 : Int) * 6461256400881706401713761 * 6461256400881706401713761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P06LogP1 * (q11EdgeS005G034082P06LogY ^ 2)) = N3.frac (13821427781937557175101840143290697956838883521) (41747834277934822262765424637463828086477776765121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41747834277934822262765424637463828086477776765121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (41747834277934822262765424637463828086477776765121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13821427781937557175101840143290697956838883521 : Int) * 41747834277934822262765424637463828086477776765121 = (13821427781937557175101840143290697956838883521 : Int) * 41747834277934822262765424637463828086477776765121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P06LogP1 * (q11EdgeS005G034082P06LogY ^ 2)) = q11EdgeS005G034082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P06LogY ^ 2) 1 q11EdgeS005G034082P06LogP1 q11EdgeS005G034082P06LogP2 q11EdgeS005G034082P06LogP1_exact hBridge19
theorem q11EdgeS005G034082P06LogP3_exact : (q11EdgeS005G034082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G034082P06LogP3 := by
  have hBridge1 : q11EdgeS005G034082P06LogP3 = N3.frac (1624910194139495389217710883112375667974334105121095751929149643937569) (269743461451255081868695903429461454529682962465881214741288723661170530081) := by simp only [q11EdgeS005G034082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P06LogP2 = N3.frac (13821427781937557175101840143290697956838883521) (41747834277934822262765424637463828086477776765121) := by simp only [q11EdgeS005G034082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P06LogY = N3.frac (342876900017) (2541900155569) := by simp only [q11EdgeS005G034082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (342876900017 : Int) * (342876900017 : Int) * (6461256400881706401713761 : Int) = (117564568565267814600289 : Int) * 2541900155569 * 2541900155569 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) = N3.frac (117564568565267814600289) (6461256400881706401713761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P06LogY ^ 2) = (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) := pow_two q11EdgeS005G034082P06LogY
  have hBridge10 : (q11EdgeS005G034082P06LogY ^ 2) = N3.frac (117564568565267814600289) (6461256400881706401713761) := hBridge9.trans hBridge8
  have hInt11 : (41747834277934822262765424637463828086477776765121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (269743461451255081868695903429461454529682962465881214741288723661170530081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13821427781937557175101840143290697956838883521 : Int) * (117564568565267814600289 : Int) * (269743461451255081868695903429461454529682962465881214741288723661170530081 : Int) = (1624910194139495389217710883112375667974334105121095751929149643937569 : Int) * 41747834277934822262765424637463828086477776765121 * 6461256400881706401713761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P06LogP2 * (q11EdgeS005G034082P06LogY ^ 2)) = N3.frac (1624910194139495389217710883112375667974334105121095751929149643937569) (269743461451255081868695903429461454529682962465881214741288723661170530081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (269743461451255081868695903429461454529682962465881214741288723661170530081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (269743461451255081868695903429461454529682962465881214741288723661170530081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1624910194139495389217710883112375667974334105121095751929149643937569 : Int) * 269743461451255081868695903429461454529682962465881214741288723661170530081 = (1624910194139495389217710883112375667974334105121095751929149643937569 : Int) * 269743461451255081868695903429461454529682962465881214741288723661170530081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P06LogP2 * (q11EdgeS005G034082P06LogY ^ 2)) = q11EdgeS005G034082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P06LogY ^ 2) 2 q11EdgeS005G034082P06LogP2 q11EdgeS005G034082P06LogP3 q11EdgeS005G034082P06LogP2_exact hBridge19
theorem q11EdgeS005G034082P06LogP4_exact : (q11EdgeS005G034082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G034082P06LogP4 := by
  have hBridge1 : q11EdgeS005G034082P06LogP4 = N3.frac (191031865931315341534335923177983089538166582651514734822278691103588268392457291713805357441) (1742881666897909722538636083643707269699139304372942530140297362119229187333384960614101487202144641) := by simp only [q11EdgeS005G034082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P06LogP3 = N3.frac (1624910194139495389217710883112375667974334105121095751929149643937569) (269743461451255081868695903429461454529682962465881214741288723661170530081) := by simp only [q11EdgeS005G034082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P06LogY = N3.frac (342876900017) (2541900155569) := by simp only [q11EdgeS005G034082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (342876900017 : Int) * (342876900017 : Int) * (6461256400881706401713761 : Int) = (117564568565267814600289 : Int) * 2541900155569 * 2541900155569 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) = N3.frac (117564568565267814600289) (6461256400881706401713761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P06LogY ^ 2) = (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) := pow_two q11EdgeS005G034082P06LogY
  have hBridge10 : (q11EdgeS005G034082P06LogY ^ 2) = N3.frac (117564568565267814600289) (6461256400881706401713761) := hBridge9.trans hBridge8
  have hInt11 : (269743461451255081868695903429461454529682962465881214741288723661170530081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1742881666897909722538636083643707269699139304372942530140297362119229187333384960614101487202144641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1624910194139495389217710883112375667974334105121095751929149643937569 : Int) * (117564568565267814600289 : Int) * (1742881666897909722538636083643707269699139304372942530140297362119229187333384960614101487202144641 : Int) = (191031865931315341534335923177983089538166582651514734822278691103588268392457291713805357441 : Int) * 269743461451255081868695903429461454529682962465881214741288723661170530081 * 6461256400881706401713761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P06LogP3 * (q11EdgeS005G034082P06LogY ^ 2)) = N3.frac (191031865931315341534335923177983089538166582651514734822278691103588268392457291713805357441) (1742881666897909722538636083643707269699139304372942530140297362119229187333384960614101487202144641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1742881666897909722538636083643707269699139304372942530140297362119229187333384960614101487202144641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1742881666897909722538636083643707269699139304372942530140297362119229187333384960614101487202144641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (191031865931315341534335923177983089538166582651514734822278691103588268392457291713805357441 : Int) * 1742881666897909722538636083643707269699139304372942530140297362119229187333384960614101487202144641 = (191031865931315341534335923177983089538166582651514734822278691103588268392457291713805357441 : Int) * 1742881666897909722538636083643707269699139304372942530140297362119229187333384960614101487202144641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P06LogP3 * (q11EdgeS005G034082P06LogY ^ 2)) = q11EdgeS005G034082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P06LogY ^ 2) 3 q11EdgeS005G034082P06LogP3 q11EdgeS005G034082P06LogP4 q11EdgeS005G034082P06LogP3_exact hBridge19
theorem q11EdgeS005G034082P06LogP5_exact : (q11EdgeS005G034082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G034082P06LogP5 := by
  have hBridge1 : q11EdgeS005G034082P06LogP5 = N3.frac (22458578900433171173266684997121597323655284742255608924064288770273080894064737192915031904099613695751208186900449) (11261205326223497264508424420043007262297217437632803523085227317954358595204040595573067949185225510389584602504437002104801) := by simp only [q11EdgeS005G034082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P06LogP4 = N3.frac (191031865931315341534335923177983089538166582651514734822278691103588268392457291713805357441) (1742881666897909722538636083643707269699139304372942530140297362119229187333384960614101487202144641) := by simp only [q11EdgeS005G034082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P06LogY = N3.frac (342876900017) (2541900155569) := by simp only [q11EdgeS005G034082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (342876900017 : Int) * (342876900017 : Int) * (6461256400881706401713761 : Int) = (117564568565267814600289 : Int) * 2541900155569 * 2541900155569 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) = N3.frac (117564568565267814600289) (6461256400881706401713761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P06LogY ^ 2) = (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) := pow_two q11EdgeS005G034082P06LogY
  have hBridge10 : (q11EdgeS005G034082P06LogY ^ 2) = N3.frac (117564568565267814600289) (6461256400881706401713761) := hBridge9.trans hBridge8
  have hInt11 : (1742881666897909722538636083643707269699139304372942530140297362119229187333384960614101487202144641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11261205326223497264508424420043007262297217437632803523085227317954358595204040595573067949185225510389584602504437002104801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (191031865931315341534335923177983089538166582651514734822278691103588268392457291713805357441 : Int) * (117564568565267814600289 : Int) * (11261205326223497264508424420043007262297217437632803523085227317954358595204040595573067949185225510389584602504437002104801 : Int) = (22458578900433171173266684997121597323655284742255608924064288770273080894064737192915031904099613695751208186900449 : Int) * 1742881666897909722538636083643707269699139304372942530140297362119229187333384960614101487202144641 * 6461256400881706401713761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P06LogP4 * (q11EdgeS005G034082P06LogY ^ 2)) = N3.frac (22458578900433171173266684997121597323655284742255608924064288770273080894064737192915031904099613695751208186900449) (11261205326223497264508424420043007262297217437632803523085227317954358595204040595573067949185225510389584602504437002104801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11261205326223497264508424420043007262297217437632803523085227317954358595204040595573067949185225510389584602504437002104801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11261205326223497264508424420043007262297217437632803523085227317954358595204040595573067949185225510389584602504437002104801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22458578900433171173266684997121597323655284742255608924064288770273080894064737192915031904099613695751208186900449 : Int) * 11261205326223497264508424420043007262297217437632803523085227317954358595204040595573067949185225510389584602504437002104801 = (22458578900433171173266684997121597323655284742255608924064288770273080894064737192915031904099613695751208186900449 : Int) * 11261205326223497264508424420043007262297217437632803523085227317954358595204040595573067949185225510389584602504437002104801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P06LogP4 * (q11EdgeS005G034082P06LogY ^ 2)) = q11EdgeS005G034082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P06LogY ^ 2) 4 q11EdgeS005G034082P06LogP4 q11EdgeS005G034082P06LogP5 q11EdgeS005G034082P06LogP4_exact hBridge19
theorem q11EdgeS005G034082P06LogP6_exact : (q11EdgeS005G034082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G034082P06LogP6 := by
  have hBridge1 : q11EdgeS005G034082P06LogP6 = N3.frac (2640333139018452595931171162241083990604096413208271840356651621892995731394415053770185410852491910076292084692814091167949253154769629761) (72761534995704736357831910007492846509353804592027812099271158122969258051378371738937488393759970607989354625890634101526841963101622973590525866561) := by simp only [q11EdgeS005G034082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P06LogP5 = N3.frac (22458578900433171173266684997121597323655284742255608924064288770273080894064737192915031904099613695751208186900449) (11261205326223497264508424420043007262297217437632803523085227317954358595204040595573067949185225510389584602504437002104801) := by simp only [q11EdgeS005G034082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P06LogY = N3.frac (342876900017) (2541900155569) := by simp only [q11EdgeS005G034082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (342876900017 : Int) * (342876900017 : Int) * (6461256400881706401713761 : Int) = (117564568565267814600289 : Int) * 2541900155569 * 2541900155569 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) = N3.frac (117564568565267814600289) (6461256400881706401713761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P06LogY ^ 2) = (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) := pow_two q11EdgeS005G034082P06LogY
  have hBridge10 : (q11EdgeS005G034082P06LogY ^ 2) = N3.frac (117564568565267814600289) (6461256400881706401713761) := hBridge9.trans hBridge8
  have hInt11 : (11261205326223497264508424420043007262297217437632803523085227317954358595204040595573067949185225510389584602504437002104801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (72761534995704736357831910007492846509353804592027812099271158122969258051378371738937488393759970607989354625890634101526841963101622973590525866561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22458578900433171173266684997121597323655284742255608924064288770273080894064737192915031904099613695751208186900449 : Int) * (117564568565267814600289 : Int) * (72761534995704736357831910007492846509353804592027812099271158122969258051378371738937488393759970607989354625890634101526841963101622973590525866561 : Int) = (2640333139018452595931171162241083990604096413208271840356651621892995731394415053770185410852491910076292084692814091167949253154769629761 : Int) * 11261205326223497264508424420043007262297217437632803523085227317954358595204040595573067949185225510389584602504437002104801 * 6461256400881706401713761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P06LogP5 * (q11EdgeS005G034082P06LogY ^ 2)) = N3.frac (2640333139018452595931171162241083990604096413208271840356651621892995731394415053770185410852491910076292084692814091167949253154769629761) (72761534995704736357831910007492846509353804592027812099271158122969258051378371738937488393759970607989354625890634101526841963101622973590525866561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72761534995704736357831910007492846509353804592027812099271158122969258051378371738937488393759970607989354625890634101526841963101622973590525866561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (72761534995704736357831910007492846509353804592027812099271158122969258051378371738937488393759970607989354625890634101526841963101622973590525866561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2640333139018452595931171162241083990604096413208271840356651621892995731394415053770185410852491910076292084692814091167949253154769629761 : Int) * 72761534995704736357831910007492846509353804592027812099271158122969258051378371738937488393759970607989354625890634101526841963101622973590525866561 = (2640333139018452595931171162241083990604096413208271840356651621892995731394415053770185410852491910076292084692814091167949253154769629761 : Int) * 72761534995704736357831910007492846509353804592027812099271158122969258051378371738937488393759970607989354625890634101526841963101622973590525866561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P06LogP5 * (q11EdgeS005G034082P06LogY ^ 2)) = q11EdgeS005G034082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P06LogY ^ 2) 5 q11EdgeS005G034082P06LogP5 q11EdgeS005G034082P06LogP6 q11EdgeS005G034082P06LogP5_exact hBridge19
def q11EdgeS005G034082P06LogPositive : QI := ⟨((18652825321 : Rat) / 68719476736), ((298445205159 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082P06LogPositive_exact : logPos q11EdgeS005G034082P06LogArgument q11EdgeS005G034082P06LogK = q11EdgeS005G034082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G034082P06LogArgument q11EdgeS005G034082P06LogK q11EdgeS005G034082P06LogDown q11EdgeS005G034082P06LogUp q11EdgeS005G034082P06LogY q11EdgeS005G034082P06LogH0 q11EdgeS005G034082P06LogP6 q11EdgeS005G034082P06LogPositive
    q11EdgeS005G034082P06LogDown_exact q11EdgeS005G034082P06LogUp_exact q11EdgeS005G034082P06LogY_exact q11EdgeS005G034082P06LogH0_exact q11EdgeS005G034082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P06LogDown = N3.frac (1442388527793) (1099511627776) := by simp only [q11EdgeS005G034082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082P06LogUp = N3.frac (721194263897) (549755813888) := by simp only [q11EdgeS005G034082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082P06LogY = N3.frac (342876900017) (2541900155569) := by simp only [q11EdgeS005G034082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G034082P06LogH0 = N3.frac (39259354993436724927285872107393332079741971597549669847942835885638242722025313763208339026871854633259916363491805056345320428) (39020076455364418021521690615449020163859858421397664207490312656711852532382000663660680443926806393499910647677874212293135465) := by simp only [q11EdgeS005G034082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082P06LogP6 = N3.frac (2640333139018452595931171162241083990604096413208271840356651621892995731394415053770185410852491910076292084692814091167949253154769629761) (72761534995704736357831910007492846509353804592027812099271158122969258051378371738937488393759970607989354625890634101526841963101622973590525866561) := by simp only [q11EdgeS005G034082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1442388527793 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G034082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2541900155569 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2541900155569 ≤ (342876900017 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G034082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (39020076455364418021521690615449020163859858421397664207490312656711852532382000663660680443926806393499910647677874212293135465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (99185138412205088253493132565517751709303991992865037407432848837156307644067994097094544865445945152886766705719988008827134370714291154585 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (342876900017 : Int) * (39259354993436724927285872107393332079741971597549669847942835885638242722025313763208339026871854633259916363491805056345320428 : Int) * (99185138412205088253493132565517751709303991992865037407432848837156307644067994097094544865445945152886766705719988008827134370714291154585 : Int) = (13461125936816513624108929565743352609998166666611491910644455333091423396031451430930639673657379977359618545738761871303369483817183647276 : Int) * 2541900155569 * 39020076455364418021521690615449020163859858421397664207490312656711852532382000663660680443926806393499910647677874212293135465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogH0) = N3.frac (13461125936816513624108929565743352609998166666611491910644455333091423396031451430930639673657379977359618545738761871303369483817183647276) (99185138412205088253493132565517751709303991992865037407432848837156307644067994097094544865445945152886766705719988008827134370714291154585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (99185138412205088253493132565517751709303991992865037407432848837156307644067994097094544865445945152886766705719988008827134370714291154585 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (99185138412205088253493132565517751709303991992865037407432848837156307644067994097094544865445945152886766705719988008827134370714291154585 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (13461125936816513624108929565743352609998166666611491910644455333091423396031451430930639673657379977359618545738761871303369483817183647276 : Int) * (99185138412205088253493132565517751709303991992865037407432848837156307644067994097094544865445945152886766705719988008827134370714291154585 : Int) = (26922251873633027248217859131486705219996333333222983821288910666182846792062902861861279347314759954719237091477523742606738967634367294552 : Int) * 1 * 99185138412205088253493132565517751709303991992865037407432848837156307644067994097094544865445945152886766705719988008827134370714291154585 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogH0)) = N3.frac (26922251873633027248217859131486705219996333333222983821288910666182846792062902861861279347314759954719237091477523742606738967634367294552) (99185138412205088253493132565517751709303991992865037407432848837156307644067994097094544865445945152886766705719988008827134370714291154585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (72761534995704736357831910007492846509353804592027812099271158122969258051378371738937488393759970607989354625890634101526841963101622973590525866561 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (184952557125021107094763062499598474497781074506137522152312057304290355073003188918087114802864601217293008037847312617851136126437292794326142078715924435028209 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (342876900017 : Int) * (2640333139018452595931171162241083990604096413208271840356651621892995731394415053770185410852491910076292084692814091167949253154769629761 : Int) * (184952557125021107094763062499598474497781074506137522152312057304290355073003188918087114802864601217293008037847312617851136126437292794326142078715924435028209 : Int) = (905309241718801732253146275609449841096060133302240942003324223780705585665930638383759542012421935386530155965306513295761658828877768170230504605937 : Int) * 2541900155569 * 72761534995704736357831910007492846509353804592027812099271158122969258051378371738937488393759970607989354625890634101526841963101622973590525866561 := by decide +kernel
  have hBridge31 : (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogP6) = N3.frac (905309241718801732253146275609449841096060133302240942003324223780705585665930638383759542012421935386530155965306513295761658828877768170230504605937) (184952557125021107094763062499598474497781074506137522152312057304290355073003188918087114802864601217293008037847312617851136126437292794326142078715924435028209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2541900155569 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (342876900017 : Int) * (342876900017 : Int) * (6461256400881706401713761 : Int) = (117564568565267814600289 : Int) * 2541900155569 * 2541900155569 := by decide +kernel
  have hBridge36 : (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) = N3.frac (117564568565267814600289) (6461256400881706401713761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G034082P06LogY ^ 2) = (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogY) := pow_two q11EdgeS005G034082P06LogY
  have hBridge38 : (q11EdgeS005G034082P06LogY ^ 2) = N3.frac (117564568565267814600289) (6461256400881706401713761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6461256400881706401713761 - (117564568565267814600289 : Int) * 1) * (6461256400881706401713761 : Int) = (6343691832316438587113472 : Int) * 1 * 6461256400881706401713761 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G034082P06LogY ^ 2)) = N3.frac (6343691832316438587113472) (6461256400881706401713761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (184952557125021107094763062499598474497781074506137522152312057304290355073003188918087114802864601217293008037847312617851136126437292794326142078715924435028209 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6461256400881706401713761 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (181587287859359559170082501653975055361284925663178863024977168356445524507089134983734157206257894173940290151802685519907555908302559656529959859941462631251968 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6343691832316438587113472 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (905309241718801732253146275609449841096060133302240942003324223780705585665930638383759542012421935386530155965306513295761658828877768170230504605937 : Int) * 6461256400881706401713761 * (181587287859359559170082501653975055361284925663178863024977168356445524507089134983734157206257894173940290151802685519907555908302559656529959859941462631251968 : Int) = (905309241718801732253146275609449841096060133302240942003324223780705585665930638383759542012421935386530155965306513295761658828877768170230504605937 : Int) * 184952557125021107094763062499598474497781074506137522152312057304290355073003188918087114802864601217293008037847312617851136126437292794326142078715924435028209 * (6343691832316438587113472 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogP6) / ((1 : Rat) - (q11EdgeS005G034082P06LogY ^ 2))) = N3.frac (905309241718801732253146275609449841096060133302240942003324223780705585665930638383759542012421935386530155965306513295761658828877768170230504605937) (181587287859359559170082501653975055361284925663178863024977168356445524507089134983734157206257894173940290151802685519907555908302559656529959859941462631251968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (181587287859359559170082501653975055361284925663178863024977168356445524507089134983734157206257894173940290151802685519907555908302559656529959859941462631251968 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (90793643929679779585041250826987527680642462831589431512488584178222762253544567491867078603128947086970145075901342759953777954151279828264979929970731315625984 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (905309241718801732253146275609449841096060133302240942003324223780705585665930638383759542012421935386530155965306513295761658828877768170230504605937 : Int) * (90793643929679779585041250826987527680642462831589431512488584178222762253544567491867078603128947086970145075901342759953777954151279828264979929970731315625984 : Int) = (905309241718801732253146275609449841096060133302240942003324223780705585665930638383759542012421935386530155965306513295761658828877768170230504605937 : Int) * 1 * 181587287859359559170082501653975055361284925663178863024977168356445524507089134983734157206257894173940290151802685519907555908302559656529959859941462631251968 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogP6) / ((1 : Rat) - (q11EdgeS005G034082P06LogY ^ 2)))) = N3.frac (905309241718801732253146275609449841096060133302240942003324223780705585665930638383759542012421935386530155965306513295761658828877768170230504605937) (90793643929679779585041250826987527680642462831589431512488584178222762253544567491867078603128947086970145075901342759953777954151279828264979929970731315625984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G034082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G034082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G034082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G034082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((721194263897 : Int) * 1099511627776 - (1442388527793 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G034082P06LogUp - q11EdgeS005G034082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1442388527793 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1442388527793 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1442388527793 : Int) = (1 : Int) * 1099511627776 * (1442388527793 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G034082P06LogUp - q11EdgeS005G034082P06LogDown) / q11EdgeS005G034082P06LogDown) = N3.frac (1) (1442388527793) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (99185138412205088253493132565517751709303991992865037407432848837156307644067994097094544865445945152886766705719988008827134370714291154585 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (90793643929679779585041250826987527680642462831589431512488584178222762253544567491867078603128947086970145075901342759953777954151279828264979929970731315625984 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((26922251873633027248217859131486705219996333333222983821288910666182846792062902861861279347314759954719237091477523742606738967634367294552 : Int) * 90793643929679779585041250826987527680642462831589431512488584178222762253544567491867078603128947086970145075901342759953777954151279828264979929970731315625984 - (905309241718801732253146275609449841096060133302240942003324223780705585665930638383759542012421935386530155965306513295761658828877768170230504605937 : Int) * 99185138412205088253493132565517751709303991992865037407432848837156307644067994097094544865445945152886766705719988008827134370714291154585) * (34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840 : Int) = (9488137184003220967758179610443775928352860697643861292103532537193264931814554088886938365363671187325817675147932778069328048145121423498359298294819844819570063 : Int) * 99185138412205088253493132565517751709303991992865037407432848837156307644067994097094544865445945152886766705719988008827134370714291154585 * 90793643929679779585041250826987527680642462831589431512488584178222762253544567491867078603128947086970145075901342759953777954151279828264979929970731315625984 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogP6) / ((1 : Rat) - (q11EdgeS005G034082P06LogY ^ 2))))) = N3.frac (9488137184003220967758179610443775928352860697643861292103532537193264931814554088886938365363671187325817675147932778069328048145121423498359298294819844819570063) (34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G034082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((9488137184003220967758179610443775928352860697643861292103532537193264931814554088886938365363671187325817675147932778069328048145121423498359298294819844819570063 : Int) * 1 + (0 : Int) * 34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840) * (34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840 : Int) = (9488137184003220967758179610443775928352860697643861292103532537193264931814554088886938365363671187325817675147932778069328048145121423498359298294819844819570063 : Int) * 34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogP6) / ((1 : Rat) - (q11EdgeS005G034082P06LogY ^ 2))))) + ((q11EdgeS005G034082P06LogK : Rat) * L2.lo)) = N3.frac (9488137184003220967758179610443775928352860697643861292103532537193264931814554088886938365363671187325817675147932778069328048145121423498359298294819844819570063) (34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (99185138412205088253493132565517751709303991992865037407432848837156307644067994097094544865445945152886766705719988008827134370714291154585 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (90793643929679779585041250826987527680642462831589431512488584178222762253544567491867078603128947086970145075901342759953777954151279828264979929970731315625984 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (11651850970975571713413627189463399385682449396720643710769368302871921155871552828122941754068214876161168618074005654194068170782747577960672424346243852172001280 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((26922251873633027248217859131486705219996333333222983821288910666182846792062902861861279347314759954719237091477523742606738967634367294552 : Int) * 90793643929679779585041250826987527680642462831589431512488584178222762253544567491867078603128947086970145075901342759953777954151279828264979929970731315625984 + (905309241718801732253146275609449841096060133302240942003324223780705585665930638383759542012421935386530155965306513295761658828877768170230504605937 : Int) * 99185138412205088253493132565517751709303991992865037407432848837156307644067994097094544865445945152886766705719988008827134370714291154585) * (11651850970975571713413627189463399385682449396720643710769368302871921155871552828122941754068214876161168618074005654194068170782747577960672424346243852172001280 : Int) = (3162712394900103027960552314759566186857379025095942531582086020845274861375232463283234985639722011558460855131853666054204687794285966932198393261965777788713851 : Int) * 99185138412205088253493132565517751709303991992865037407432848837156307644067994097094544865445945152886766705719988008827134370714291154585 * 90793643929679779585041250826987527680642462831589431512488584178222762253544567491867078603128947086970145075901342759953777954151279828264979929970731315625984 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogP6) / ((1 : Rat) - (q11EdgeS005G034082P06LogY ^ 2))))) = N3.frac (3162712394900103027960552314759566186857379025095942531582086020845274861375232463283234985639722011558460855131853666054204687794285966932198393261965777788713851) (11651850970975571713413627189463399385682449396720643710769368302871921155871552828122941754068214876161168618074005654194068170782747577960672424346243852172001280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (11651850970975571713413627189463399385682449396720643710769368302871921155871552828122941754068214876161168618074005654194068170782747577960672424346243852172001280 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1442388527793 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((3162712394900103027960552314759566186857379025095942531582086020845274861375232463283234985639722011558460855131853666054204687794285966932198393261965777788713851 : Int) * 1442388527793 + (1 : Int) * 11651850970975571713413627189463399385682449396720643710769368302871921155871552828122941754068214876161168618074005654194068170782747577960672424346243852172001280) * (34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840 : Int) = (9488137184724543575656499495534509220817725914876743292212944708637541389135998429976077186212525941879199528518047519506173117868556728256271079272831500431864433 : Int) * 11651850970975571713413627189463399385682449396720643710769368302871921155871552828122941754068214876161168618074005654194068170782747577960672424346243852172001280 * 1442388527793 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogP6) / ((1 : Rat) - (q11EdgeS005G034082P06LogY ^ 2))))) + ((q11EdgeS005G034082P06LogUp - q11EdgeS005G034082P06LogDown) / q11EdgeS005G034082P06LogDown)) = N3.frac (9488137184724543575656499495534509220817725914876743292212944708637541389135998429976077186212525941879199528518047519506173117868556728256271079272831500431864433) (34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G034082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((9488137184724543575656499495534509220817725914876743292212944708637541389135998429976077186212525941879199528518047519506173117868556728256271079272831500431864433 : Int) * 1 + (0 : Int) * 34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840) * (34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840 : Int) = (9488137184724543575656499495534509220817725914876743292212944708637541389135998429976077186212525941879199528518047519506173117868556728256271079272831500431864433 : Int) * 34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogP6) / ((1 : Rat) - (q11EdgeS005G034082P06LogY ^ 2))))) + ((q11EdgeS005G034082P06LogUp - q11EdgeS005G034082P06LogDown) / q11EdgeS005G034082P06LogDown)) + ((q11EdgeS005G034082P06LogK : Rat) * L2.hi)) = N3.frac (9488137184724543575656499495534509220817725914876743292212944708637541389135998429976077186212525941879199528518047519506173117868556728256271079272831500431864433) (34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840 : Nat) := by decide +kernel
  have hInt113 : (298445205136 : Int) * 34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840 ≤ (9488137184003220967758179610443775928352860697643861292103532537193264931814554088886938365363671187325817675147932778069328048145121423498359298294819844819570063 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (9488137184003220967758179610443775928352860697643861292103532537193264931814554088886938365363671187325817675147932778069328048145121423498359298294819844819570063 : Int) * 1099511627776 < ((298445205136 : Int)+1) * 34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogP6) / ((1 : Rat) - (q11EdgeS005G034082P06LogY ^ 2))))) + ((q11EdgeS005G034082P06LogK : Rat) * L2.lo))) = N3.frac (298445205136) 1099511627776 := root129_rdn_cert (298445205136 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840 : Nat) := by decide +kernel
  have hInt117 : ((298445205159 : Int)-1) * 34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840 < (9488137184724543575656499495534509220817725914876743292212944708637541389135998429976077186212525941879199528518047519506173117868556728256271079272831500431864433 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (9488137184724543575656499495534509220817725914876743292212944708637541389135998429976077186212525941879199528518047519506173117868556728256271079272831500431864433 : Int) * 1099511627776 ≤ (298445205159 : Int) * 34955552912926715140240881568390198157047348190161931132308104908615763467614658484368825262204644628483505854222016962582204512348242733882017273038731556516003840 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogP6) / ((1 : Rat) - (q11EdgeS005G034082P06LogY ^ 2))))) + ((q11EdgeS005G034082P06LogUp - q11EdgeS005G034082P06LogDown) / q11EdgeS005G034082P06LogDown)) + ((q11EdgeS005G034082P06LogK : Rat) * L2.hi))) = N3.frac (298445205159) 1099511627776 := root129_rup_cert (298445205159 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G034082P06LogPositive.lo = N3.frac (18652825321) (68719476736) := by simp only [q11EdgeS005G034082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G034082P06LogPositive.hi = N3.frac (298445205159) (1099511627776) := by simp only [q11EdgeS005G034082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (298445205136 : Int) * 68719476736 = (18652825321 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogP6) / ((1 : Rat) - (q11EdgeS005G034082P06LogY ^ 2))))) + ((q11EdgeS005G034082P06LogK : Rat) * L2.lo))) = q11EdgeS005G034082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (298445205159 : Int) * 1099511627776 = (298445205159 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P06LogY * q11EdgeS005G034082P06LogP6) / ((1 : Rat) - (q11EdgeS005G034082P06LogY ^ 2))))) + ((q11EdgeS005G034082P06LogUp - q11EdgeS005G034082P06LogDown) / q11EdgeS005G034082P06LogDown)) + ((q11EdgeS005G034082P06LogK : Rat) * L2.hi))) = q11EdgeS005G034082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G034082P06LogValue : QI := ⟨((18652825321 : Rat) / 68719476736), ((298445205159 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082P06LogValue_exact : logI q11EdgeS005G034082P06LogArgument = q11EdgeS005G034082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G034082P06LogArgument q11EdgeS005G034082P06LogK q11EdgeS005G034082P06LogPositive q11EdgeS005G034082P06LogValue q11EdgeS005G034082P06LogK_exact q11EdgeS005G034082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P06LogArgument = N3.frac (99974951057924119583487411609364382277096218161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (76209439451589562229298702971681882604025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 76209439451589562229298702971681882604025000000 < (99974951057924119583487411609364382277096218161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G034082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082P06LogPositive.lo = N3.frac (18652825321) (68719476736) := by simp only [q11EdgeS005G034082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G034082P06LogPositive.hi = N3.frac (298445205159) (1099511627776) := by simp only [q11EdgeS005G034082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G034082P06LogValue.lo = N3.frac (18652825321) (68719476736) := by simp only [q11EdgeS005G034082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G034082P06LogValue.hi = N3.frac (298445205159) (1099511627776) := by simp only [q11EdgeS005G034082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (18652825321 : Int) * 68719476736 = (18652825321 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082P06LogPositive.lo = q11EdgeS005G034082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (298445205159 : Int) * 1099511627776 = (298445205159 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G034082P06LogPositive.hi = q11EdgeS005G034082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G034082P06AtanMagnitude : Rat := ((304741869994859623610631 : Rat) / 84305063489450000000000)
def q11EdgeS005G034082P06AtanReduced : Rat := ((84305063489450000000000 : Rat) / 304741869994859623610631)
def q11EdgeS005G034082P06AtanRatio : Rat := ((32478383962940376389369 : Rat) / 1303272543468888494442524)
def q11EdgeS005G034082P06AtanDown : Rat := ((6850132959 : Rat) / 274877906944)
def q11EdgeS005G034082P06AtanUp : Rat := ((27400531837 : Rat) / 1099511627776)
def q11EdgeS005G034082P06AtanIndex : Nat := 1
theorem q11EdgeS005G034082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G034082P06AtanArgument = q11EdgeS005G034082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G034082P06AtanArgument = N3.frac (-304741869994859623610631) (84305063489450000000000) := by simp only [q11EdgeS005G034082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-304741869994859623610631 : Int) * 1 < (0 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G034082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G034082P06AtanArgument) = N3.frac (304741869994859623610631) (84305063489450000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-304741869994859623610631) (84305063489450000000000))
  have hBridge8 : q11EdgeS005G034082P06AtanMagnitude = N3.frac (304741869994859623610631) (84305063489450000000000) := by simp only [q11EdgeS005G034082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (304741869994859623610631 : Int) * 84305063489450000000000 = (304741869994859623610631 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G034082P06AtanArgument) = q11EdgeS005G034082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G034082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G034082P06AtanMagnitude = q11EdgeS005G034082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G034082P06AtanMagnitude = N3.frac (304741869994859623610631) (84305063489450000000000) := by simp only [q11EdgeS005G034082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 84305063489450000000000 < (304741869994859623610631 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G034082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (304741869994859623610631 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (304741869994859623610631 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 84305063489450000000000 * (304741869994859623610631 : Int) = (84305063489450000000000 : Int) * 1 * (304741869994859623610631 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G034082P06AtanMagnitude) = N3.frac (84305063489450000000000) (304741869994859623610631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G034082P06AtanReduced = N3.frac (84305063489450000000000) (304741869994859623610631) := by simp only [q11EdgeS005G034082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (304741869994859623610631 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (304741869994859623610631 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (84305063489450000000000 : Int) * 304741869994859623610631 = (84305063489450000000000 : Int) * 304741869994859623610631 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G034082P06AtanMagnitude) = q11EdgeS005G034082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G034082P06AtanIndex_exact : atIdx q11EdgeS005G034082P06AtanReduced = q11EdgeS005G034082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G034082P06AtanReduced = N3.frac (84305063489450000000000) (304741869994859623610631) := by simp only [q11EdgeS005G034082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (304741869994859623610631 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 304741869994859623610631 ≤ (84305063489450000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (304741869994859623610631 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (84305063489450000000000 : Int) * 8 < (3 : Int) * 304741869994859623610631 := by decide +kernel
  have hBridge25 : q11EdgeS005G034082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G034082P06AtanIndex]
theorem q11EdgeS005G034082P06AtanRatio_exact : (q11EdgeS005G034082P06AtanReduced - (q11EdgeS005G034082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G034082P06AtanReduced * ((q11EdgeS005G034082P06AtanIndex : Rat) / 4)) = q11EdgeS005G034082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G034082P06AtanReduced = N3.frac (84305063489450000000000) (304741869994859623610631) := by simp only [q11EdgeS005G034082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G034082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G034082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G034082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G034082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (304741869994859623610631 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1218967479979438494442524 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((84305063489450000000000 : Int) * 4 - (1 : Int) * 304741869994859623610631) * (1218967479979438494442524 : Int) = (32478383962940376389369 : Int) * 304741869994859623610631 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082P06AtanReduced - ((q11EdgeS005G034082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (32478383962940376389369) (1218967479979438494442524) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (304741869994859623610631 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (304741869994859623610631 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84305063489450000000000 : Int) * (1 : Int) * (304741869994859623610631 : Int) = (21076265872362500000000 : Int) * 304741869994859623610631 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P06AtanReduced * ((q11EdgeS005G034082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (21076265872362500000000) (304741869994859623610631) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (304741869994859623610631 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (304741869994859623610631 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 304741869994859623610631 + (21076265872362500000000 : Int) * 1) * (304741869994859623610631 : Int) = (325818135867222123610631 : Int) * 1 * 304741869994859623610631 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G034082P06AtanReduced * ((q11EdgeS005G034082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (325818135867222123610631) (304741869994859623610631) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1218967479979438494442524 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (304741869994859623610631 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1303272543468888494442524 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (325818135867222123610631 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (32478383962940376389369 : Int) * 304741869994859623610631 * (1303272543468888494442524 : Int) = (32478383962940376389369 : Int) * 1218967479979438494442524 * (325818135867222123610631 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G034082P06AtanReduced - ((q11EdgeS005G034082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082P06AtanReduced * ((q11EdgeS005G034082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32478383962940376389369) (1303272543468888494442524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G034082P06AtanRatio = N3.frac (32478383962940376389369) (1303272543468888494442524) := by simp only [q11EdgeS005G034082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1303272543468888494442524 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1303272543468888494442524 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (32478383962940376389369 : Int) * 1303272543468888494442524 = (32478383962940376389369 : Int) * 1303272543468888494442524 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G034082P06AtanReduced - ((q11EdgeS005G034082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082P06AtanReduced * ((q11EdgeS005G034082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G034082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G034082P06AtanDown_exact : rdn q11EdgeS005G034082P06AtanRatio = q11EdgeS005G034082P06AtanDown := by
  have hBridge1 : q11EdgeS005G034082P06AtanRatio = N3.frac (32478383962940376389369) (1303272543468888494442524) := by simp only [q11EdgeS005G034082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1303272543468888494442524 : Nat) := by decide +kernel
  have hInt3 : (27400531836 : Int) * 1303272543468888494442524 ≤ (32478383962940376389369 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (32478383962940376389369 : Int) * 1099511627776 < ((27400531836 : Int)+1) * 1303272543468888494442524 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G034082P06AtanRatio) = N3.frac (27400531836) 1099511627776 := root129_rdn_cert (27400531836 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082P06AtanDown = N3.frac (6850132959) (274877906944) := by simp only [q11EdgeS005G034082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (27400531836 : Int) * 274877906944 = (6850132959 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G034082P06AtanRatio) = q11EdgeS005G034082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G034082P06AtanUp_exact : rup q11EdgeS005G034082P06AtanRatio = q11EdgeS005G034082P06AtanUp := by
  have hBridge1 : q11EdgeS005G034082P06AtanRatio = N3.frac (32478383962940376389369) (1303272543468888494442524) := by simp only [q11EdgeS005G034082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1303272543468888494442524 : Nat) := by decide +kernel
  have hInt3 : ((27400531837 : Int)-1) * 1303272543468888494442524 < (32478383962940376389369 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (32478383962940376389369 : Int) * 1099511627776 ≤ (27400531837 : Int) * 1303272543468888494442524 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G034082P06AtanRatio) = N3.frac (27400531837) 1099511627776 := root129_rup_cert (27400531837 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082P06AtanUp = N3.frac (27400531837) (1099511627776) := by simp only [q11EdgeS005G034082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (27400531837 : Int) * 1099511627776 = (27400531837 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G034082P06AtanRatio) = q11EdgeS005G034082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G034082P06AtanH0 : Rat := ((947914576192716674556072844126868752747460355791794226198020925585588690345737850385050709712241904576517182565203997 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G034082P06AtanH1 : Rat := ((12543467962009530993980323178373452792542137044442770637751712576881193378386373574105702955369 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G034082P06AtanH2 : Rat := ((33199927428735020286358368230292864702420660257570921796451147740801437 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G034082P06AtanH3 : Rat := ((62768580157305472141407684123625702209874041735 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G034082P06AtanH4 : Rat := ((830714182091053754749367 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G034082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082P06AtanP1 : Rat := ((46924321555978095681 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G034082P06AtanP2 : Rat := ((2201891953488830570519558079071190853761 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G034082P06AtanP3 : Rat := ((103322286057030650801709924781600621041824333383945336706241 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G034082P06AtanP4 : Rat := ((4848328174838858408453783253520462354197982559239698354989938307897220087845121 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G034082P06AtanP5 : Rat := ((227504510285046981115281356024747440569036930015809580890858079554140214750060524001710908447022401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G034082P06AtanP6 : Rat := ((10675494796050870429053299405512630696352369881468259210950370497656014888484452933683524731133915102974772582728350081 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G034082P06AtanH6_exact : hsum (-q11EdgeS005G034082P06AtanDown ^ 2) 6 0 = q11EdgeS005G034082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G034082P06AtanDown = N3.frac (6850132959) (274877906944) := by simp only [q11EdgeS005G034082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6850132959 : Int) * (6850132959 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46924321555978095681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P06AtanDown ^ 2) = (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) := pow_two q11EdgeS005G034082P06AtanDown
  have hBridge8 : (q11EdgeS005G034082P06AtanDown ^ 2) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P06AtanDown ^ 2)) = N3.frac (-46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G034082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G034082P06AtanH5_exact : hsum (-q11EdgeS005G034082P06AtanDown ^ 2) 5 1 = q11EdgeS005G034082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G034082P06AtanDown = N3.frac (6850132959) (274877906944) := by simp only [q11EdgeS005G034082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6850132959 : Int) * (6850132959 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46924321555978095681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P06AtanDown ^ 2) = (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) := pow_two q11EdgeS005G034082P06AtanDown
  have hBridge8 : (q11EdgeS005G034082P06AtanDown ^ 2) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P06AtanDown ^ 2)) = N3.frac (-46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-46924321555978095681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P06AtanDown ^ 2)) * q11EdgeS005G034082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082P06AtanDown ^ 2)) * q11EdgeS005G034082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082P06AtanDown ^ 2)) * q11EdgeS005G034082P06AtanH6)) = q11EdgeS005G034082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P06AtanDown ^ 2) 5 0 q11EdgeS005G034082P06AtanH6 q11EdgeS005G034082P06AtanH5 q11EdgeS005G034082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9afeb2a84ab79469 : q11EdgeS005G034082P06AtanH4 = N3.frac (830714182091053754749367) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G034082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P06AtanH4_exact : hsum (-q11EdgeS005G034082P06AtanDown ^ 2) 4 2 = q11EdgeS005G034082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G034082P06AtanDown = N3.frac (6850132959) (274877906944) := by simp only [q11EdgeS005G034082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6850132959 : Int) * (6850132959 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46924321555978095681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P06AtanDown ^ 2) = (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) := pow_two q11EdgeS005G034082P06AtanDown
  have hBridge8 : (q11EdgeS005G034082P06AtanDown ^ 2) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P06AtanDown ^ 2)) = N3.frac (-46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P06AtanH4 = N3.frac (830714182091053754749367) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9afeb2a84ab79469
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-46924321555978095681 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-46924321555978095681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P06AtanDown ^ 2)) * q11EdgeS005G034082P06AtanH5) = N3.frac (-46924321555978095681) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-46924321555978095681 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830714182091053754749367 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082P06AtanDown ^ 2)) * q11EdgeS005G034082P06AtanH5)) = N3.frac (830714182091053754749367) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830714182091053754749367 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830714182091053754749367 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082P06AtanDown ^ 2)) * q11EdgeS005G034082P06AtanH5)) = q11EdgeS005G034082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P06AtanDown ^ 2) 4 1 q11EdgeS005G034082P06AtanH5 q11EdgeS005G034082P06AtanH4 q11EdgeS005G034082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0372c59d81f0f8d4 : q11EdgeS005G034082P06AtanH3 = N3.frac (62768580157305472141407684123625702209874041735) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G034082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P06AtanH3_exact : hsum (-q11EdgeS005G034082P06AtanDown ^ 2) 3 3 = q11EdgeS005G034082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G034082P06AtanDown = N3.frac (6850132959) (274877906944) := by simp only [q11EdgeS005G034082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6850132959 : Int) * (6850132959 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46924321555978095681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P06AtanDown ^ 2) = (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) := pow_two q11EdgeS005G034082P06AtanDown
  have hBridge8 : (q11EdgeS005G034082P06AtanDown ^ 2) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P06AtanDown ^ 2)) = N3.frac (-46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P06AtanH3 = N3.frac (62768580157305472141407684123625702209874041735) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0372c59d81f0f8d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P06AtanH4 = N3.frac (830714182091053754749367) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9afeb2a84ab79469
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-46924321555978095681 : Int) * (830714182091053754749367 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-4331188822394660736699790307440541566687103 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P06AtanDown ^ 2)) * q11EdgeS005G034082P06AtanH4) = N3.frac (-4331188822394660736699790307440541566687103) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-4331188822394660736699790307440541566687103 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62768580157305472141407684123625702209874041735 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082P06AtanDown ^ 2)) * q11EdgeS005G034082P06AtanH4)) = N3.frac (62768580157305472141407684123625702209874041735) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62768580157305472141407684123625702209874041735 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62768580157305472141407684123625702209874041735 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082P06AtanDown ^ 2)) * q11EdgeS005G034082P06AtanH4)) = q11EdgeS005G034082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P06AtanDown ^ 2) 3 2 q11EdgeS005G034082P06AtanH4 q11EdgeS005G034082P06AtanH3 q11EdgeS005G034082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e610209482b62d72 : q11EdgeS005G034082P06AtanH2 = N3.frac (33199927428735020286358368230292864702420660257570921796451147740801437) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G034082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P06AtanH2_exact : hsum (-q11EdgeS005G034082P06AtanDown ^ 2) 2 4 = q11EdgeS005G034082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G034082P06AtanDown = N3.frac (6850132959) (274877906944) := by simp only [q11EdgeS005G034082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6850132959 : Int) * (6850132959 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46924321555978095681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P06AtanDown ^ 2) = (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) := pow_two q11EdgeS005G034082P06AtanDown
  have hBridge8 : (q11EdgeS005G034082P06AtanDown ^ 2) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P06AtanDown ^ 2)) = N3.frac (-46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P06AtanH2 = N3.frac (33199927428735020286358368230292864702420660257570921796451147740801437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e610209482b62d72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P06AtanH3 = N3.frac (62768580157305472141407684123625702209874041735) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0372c59d81f0f8d4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-46924321555978095681 : Int) * (62768580157305472141407684123625702209874041735 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-2945373038913588134278871383064057500060334199812700053700017246535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P06AtanDown ^ 2)) * q11EdgeS005G034082P06AtanH3) = N3.frac (-2945373038913588134278871383064057500060334199812700053700017246535) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-2945373038913588134278871383064057500060334199812700053700017246535 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33199927428735020286358368230292864702420660257570921796451147740801437 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082P06AtanDown ^ 2)) * q11EdgeS005G034082P06AtanH3)) = N3.frac (33199927428735020286358368230292864702420660257570921796451147740801437) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33199927428735020286358368230292864702420660257570921796451147740801437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33199927428735020286358368230292864702420660257570921796451147740801437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082P06AtanDown ^ 2)) * q11EdgeS005G034082P06AtanH3)) = q11EdgeS005G034082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P06AtanDown ^ 2) 2 3 q11EdgeS005G034082P06AtanH3 q11EdgeS005G034082P06AtanH2 q11EdgeS005G034082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9476fdf5474bf5cf : q11EdgeS005G034082P06AtanH1 = N3.frac (12543467962009530993980323178373452792542137044442770637751712576881193378386373574105702955369) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G034082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P06AtanH1_exact : hsum (-q11EdgeS005G034082P06AtanDown ^ 2) 1 5 = q11EdgeS005G034082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G034082P06AtanDown = N3.frac (6850132959) (274877906944) := by simp only [q11EdgeS005G034082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6850132959 : Int) * (6850132959 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46924321555978095681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P06AtanDown ^ 2) = (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) := pow_two q11EdgeS005G034082P06AtanDown
  have hBridge8 : (q11EdgeS005G034082P06AtanDown ^ 2) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P06AtanDown ^ 2)) = N3.frac (-46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P06AtanH1 = N3.frac (12543467962009530993980323178373452792542137044442770637751712576881193378386373574105702955369) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9476fdf5474bf5cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P06AtanH2 = N3.frac (33199927428735020286358368230292864702420660257570921796451147740801437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e610209482b62d72
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-46924321555978095681 : Int) * (33199927428735020286358368230292864702420660257570921796451147740801437 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-1557884070301099144434087409438893178302753513132222055637530380598476051926845328008293597 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P06AtanDown ^ 2)) * q11EdgeS005G034082P06AtanH2) = N3.frac (-1557884070301099144434087409438893178302753513132222055637530380598476051926845328008293597) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-1557884070301099144434087409438893178302753513132222055637530380598476051926845328008293597 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12543467962009530993980323178373452792542137044442770637751712576881193378386373574105702955369 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082P06AtanDown ^ 2)) * q11EdgeS005G034082P06AtanH2)) = N3.frac (12543467962009530993980323178373452792542137044442770637751712576881193378386373574105702955369) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12543467962009530993980323178373452792542137044442770637751712576881193378386373574105702955369 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12543467962009530993980323178373452792542137044442770637751712576881193378386373574105702955369 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082P06AtanDown ^ 2)) * q11EdgeS005G034082P06AtanH2)) = q11EdgeS005G034082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P06AtanDown ^ 2) 1 4 q11EdgeS005G034082P06AtanH2 q11EdgeS005G034082P06AtanH1 q11EdgeS005G034082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ba7e5dcd047f4347 : q11EdgeS005G034082P06AtanH0 = N3.frac (947914576192716674556072844126868752747460355791794226198020925585588690345737850385050709712241904576517182565203997) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G034082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P06AtanH0_exact : hsum (-q11EdgeS005G034082P06AtanDown ^ 2) 0 6 = q11EdgeS005G034082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G034082P06AtanDown = N3.frac (6850132959) (274877906944) := by simp only [q11EdgeS005G034082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6850132959 : Int) * (6850132959 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46924321555978095681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P06AtanDown ^ 2) = (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) := pow_two q11EdgeS005G034082P06AtanDown
  have hBridge8 : (q11EdgeS005G034082P06AtanDown ^ 2) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P06AtanDown ^ 2)) = N3.frac (-46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P06AtanH0 = N3.frac (947914576192716674556072844126868752747460355791794226198020925585588690345737850385050709712241904576517182565203997) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ba7e5dcd047f4347
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P06AtanH1 = N3.frac (12543467962009530993980323178373452792542137044442770637751712576881193378386373574105702955369) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9476fdf5474bf5cf
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-46924321555978095681 : Int) * (12543467962009530993980323178373452792542137044442770637751712576881193378386373574105702955369 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-196197908025481489391558282836954437270870403780584249484884454073989780913779952105072045926378030392303451553763 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P06AtanDown ^ 2)) * q11EdgeS005G034082P06AtanH1) = N3.frac (-196197908025481489391558282836954437270870403780584249484884454073989780913779952105072045926378030392303451553763) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-196197908025481489391558282836954437270870403780584249484884454073989780913779952105072045926378030392303451553763 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947914576192716674556072844126868752747460355791794226198020925585588690345737850385050709712241904576517182565203997 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082P06AtanDown ^ 2)) * q11EdgeS005G034082P06AtanH1)) = N3.frac (947914576192716674556072844126868752747460355791794226198020925585588690345737850385050709712241904576517182565203997) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947914576192716674556072844126868752747460355791794226198020925585588690345737850385050709712241904576517182565203997 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947914576192716674556072844126868752747460355791794226198020925585588690345737850385050709712241904576517182565203997 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082P06AtanDown ^ 2)) * q11EdgeS005G034082P06AtanH1)) = q11EdgeS005G034082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P06AtanDown ^ 2) 0 5 q11EdgeS005G034082P06AtanH1 q11EdgeS005G034082P06AtanH0 q11EdgeS005G034082P06AtanH1_exact hBridge33
theorem q11EdgeS005G034082P06AtanP0_exact : (q11EdgeS005G034082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G034082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G034082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ac5a141f31b5701e : q11EdgeS005G034082P06AtanP1 = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G034082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P06AtanP1_exact : (q11EdgeS005G034082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G034082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G034082P06AtanP1 = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ac5a141f31b5701e
  have hBridge2 : q11EdgeS005G034082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P06AtanDown = N3.frac (6850132959) (274877906944) := by simp only [q11EdgeS005G034082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6850132959 : Int) * (6850132959 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46924321555978095681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P06AtanDown ^ 2) = (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) := pow_two q11EdgeS005G034082P06AtanDown
  have hBridge10 : (q11EdgeS005G034082P06AtanDown ^ 2) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (46924321555978095681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46924321555978095681 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P06AtanP0 * (q11EdgeS005G034082P06AtanDown ^ 2)) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46924321555978095681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (46924321555978095681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P06AtanP0 * (q11EdgeS005G034082P06AtanDown ^ 2)) = q11EdgeS005G034082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P06AtanDown ^ 2) 0 q11EdgeS005G034082P06AtanP0 q11EdgeS005G034082P06AtanP1 q11EdgeS005G034082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d42c7ba40222572a : q11EdgeS005G034082P06AtanP2 = N3.frac (2201891953488830570519558079071190853761) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G034082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P06AtanP2_exact : (q11EdgeS005G034082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G034082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G034082P06AtanP2 = N3.frac (2201891953488830570519558079071190853761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d42c7ba40222572a
  have hBridge2 : q11EdgeS005G034082P06AtanP1 = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ac5a141f31b5701e
  have hBridge3 : q11EdgeS005G034082P06AtanDown = N3.frac (6850132959) (274877906944) := by simp only [q11EdgeS005G034082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6850132959 : Int) * (6850132959 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46924321555978095681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P06AtanDown ^ 2) = (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) := pow_two q11EdgeS005G034082P06AtanDown
  have hBridge10 : (q11EdgeS005G034082P06AtanDown ^ 2) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46924321555978095681 : Int) * (46924321555978095681 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2201891953488830570519558079071190853761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P06AtanP1 * (q11EdgeS005G034082P06AtanDown ^ 2)) = N3.frac (2201891953488830570519558079071190853761) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2201891953488830570519558079071190853761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2201891953488830570519558079071190853761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P06AtanP1 * (q11EdgeS005G034082P06AtanDown ^ 2)) = q11EdgeS005G034082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P06AtanDown ^ 2) 1 q11EdgeS005G034082P06AtanP1 q11EdgeS005G034082P06AtanP2 q11EdgeS005G034082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_286507e1c295fef7 : q11EdgeS005G034082P06AtanP3 = N3.frac (103322286057030650801709924781600621041824333383945336706241) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G034082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P06AtanP3_exact : (q11EdgeS005G034082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G034082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G034082P06AtanP3 = N3.frac (103322286057030650801709924781600621041824333383945336706241) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_286507e1c295fef7
  have hBridge2 : q11EdgeS005G034082P06AtanP2 = N3.frac (2201891953488830570519558079071190853761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d42c7ba40222572a
  have hBridge3 : q11EdgeS005G034082P06AtanDown = N3.frac (6850132959) (274877906944) := by simp only [q11EdgeS005G034082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6850132959 : Int) * (6850132959 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46924321555978095681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P06AtanDown ^ 2) = (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) := pow_two q11EdgeS005G034082P06AtanDown
  have hBridge10 : (q11EdgeS005G034082P06AtanDown ^ 2) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2201891953488830570519558079071190853761 : Int) * (46924321555978095681 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (103322286057030650801709924781600621041824333383945336706241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P06AtanP2 * (q11EdgeS005G034082P06AtanDown ^ 2)) = N3.frac (103322286057030650801709924781600621041824333383945336706241) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103322286057030650801709924781600621041824333383945336706241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (103322286057030650801709924781600621041824333383945336706241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P06AtanP2 * (q11EdgeS005G034082P06AtanDown ^ 2)) = q11EdgeS005G034082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P06AtanDown ^ 2) 2 q11EdgeS005G034082P06AtanP2 q11EdgeS005G034082P06AtanP3 q11EdgeS005G034082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5f29ade7a04a4274 : q11EdgeS005G034082P06AtanP4 = N3.frac (4848328174838858408453783253520462354197982559239698354989938307897220087845121) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G034082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P06AtanP4_exact : (q11EdgeS005G034082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G034082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G034082P06AtanP4 = N3.frac (4848328174838858408453783253520462354197982559239698354989938307897220087845121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5f29ade7a04a4274
  have hBridge2 : q11EdgeS005G034082P06AtanP3 = N3.frac (103322286057030650801709924781600621041824333383945336706241) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_286507e1c295fef7
  have hBridge3 : q11EdgeS005G034082P06AtanDown = N3.frac (6850132959) (274877906944) := by simp only [q11EdgeS005G034082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6850132959 : Int) * (6850132959 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46924321555978095681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P06AtanDown ^ 2) = (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) := pow_two q11EdgeS005G034082P06AtanDown
  have hBridge10 : (q11EdgeS005G034082P06AtanDown ^ 2) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103322286057030650801709924781600621041824333383945336706241 : Int) * (46924321555978095681 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4848328174838858408453783253520462354197982559239698354989938307897220087845121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P06AtanP3 * (q11EdgeS005G034082P06AtanDown ^ 2)) = N3.frac (4848328174838858408453783253520462354197982559239698354989938307897220087845121) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4848328174838858408453783253520462354197982559239698354989938307897220087845121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4848328174838858408453783253520462354197982559239698354989938307897220087845121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P06AtanP3 * (q11EdgeS005G034082P06AtanDown ^ 2)) = q11EdgeS005G034082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P06AtanDown ^ 2) 3 q11EdgeS005G034082P06AtanP3 q11EdgeS005G034082P06AtanP4 q11EdgeS005G034082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_822b70542f969443 : q11EdgeS005G034082P06AtanP5 = N3.frac (227504510285046981115281356024747440569036930015809580890858079554140214750060524001710908447022401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G034082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P06AtanP5_exact : (q11EdgeS005G034082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G034082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G034082P06AtanP5 = N3.frac (227504510285046981115281356024747440569036930015809580890858079554140214750060524001710908447022401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_822b70542f969443
  have hBridge2 : q11EdgeS005G034082P06AtanP4 = N3.frac (4848328174838858408453783253520462354197982559239698354989938307897220087845121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5f29ade7a04a4274
  have hBridge3 : q11EdgeS005G034082P06AtanDown = N3.frac (6850132959) (274877906944) := by simp only [q11EdgeS005G034082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6850132959 : Int) * (6850132959 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46924321555978095681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P06AtanDown ^ 2) = (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) := pow_two q11EdgeS005G034082P06AtanDown
  have hBridge10 : (q11EdgeS005G034082P06AtanDown ^ 2) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4848328174838858408453783253520462354197982559239698354989938307897220087845121 : Int) * (46924321555978095681 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (227504510285046981115281356024747440569036930015809580890858079554140214750060524001710908447022401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P06AtanP4 * (q11EdgeS005G034082P06AtanDown ^ 2)) = N3.frac (227504510285046981115281356024747440569036930015809580890858079554140214750060524001710908447022401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (227504510285046981115281356024747440569036930015809580890858079554140214750060524001710908447022401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (227504510285046981115281356024747440569036930015809580890858079554140214750060524001710908447022401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P06AtanP4 * (q11EdgeS005G034082P06AtanDown ^ 2)) = q11EdgeS005G034082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P06AtanDown ^ 2) 4 q11EdgeS005G034082P06AtanP4 q11EdgeS005G034082P06AtanP5 q11EdgeS005G034082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_039c945087026e4e : q11EdgeS005G034082P06AtanP6 = N3.frac (10675494796050870429053299405512630696352369881468259210950370497656014888484452933683524731133915102974772582728350081) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G034082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P06AtanP6_exact : (q11EdgeS005G034082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G034082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G034082P06AtanP6 = N3.frac (10675494796050870429053299405512630696352369881468259210950370497656014888484452933683524731133915102974772582728350081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_039c945087026e4e
  have hBridge2 : q11EdgeS005G034082P06AtanP5 = N3.frac (227504510285046981115281356024747440569036930015809580890858079554140214750060524001710908447022401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_822b70542f969443
  have hBridge3 : q11EdgeS005G034082P06AtanDown = N3.frac (6850132959) (274877906944) := by simp only [q11EdgeS005G034082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6850132959 : Int) * (6850132959 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (46924321555978095681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P06AtanDown ^ 2) = (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanDown) := pow_two q11EdgeS005G034082P06AtanDown
  have hBridge10 : (q11EdgeS005G034082P06AtanDown ^ 2) = N3.frac (46924321555978095681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (227504510285046981115281356024747440569036930015809580890858079554140214750060524001710908447022401 : Int) * (46924321555978095681 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (10675494796050870429053299405512630696352369881468259210950370497656014888484452933683524731133915102974772582728350081 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P06AtanP5 * (q11EdgeS005G034082P06AtanDown ^ 2)) = N3.frac (10675494796050870429053299405512630696352369881468259210950370497656014888484452933683524731133915102974772582728350081) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10675494796050870429053299405512630696352369881468259210950370497656014888484452933683524731133915102974772582728350081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (10675494796050870429053299405512630696352369881468259210950370497656014888484452933683524731133915102974772582728350081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P06AtanP5 * (q11EdgeS005G034082P06AtanDown ^ 2)) = q11EdgeS005G034082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P06AtanDown ^ 2) 5 q11EdgeS005G034082P06AtanP5 q11EdgeS005G034082P06AtanP6 q11EdgeS005G034082P06AtanP5_exact hBridge19
def q11EdgeS005G034082P06AtanSeries : QI := ⟨((6378098550062255613634947928930316929991363207277099861554625297107220111600139821799285357847399341454725659084235991842512209363966150195326707638049 : Rat) / (5005 * 2 ^ 494)), ((6378098550295076593857625718353243341070405107338814089134373455478746629416312777895395099518040445481442915012404117636419825312783263064836837400799 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G034082P06AtanShifted : QI := ⟨((6588939035760174026957979384756847159183443836321909322409783423522093559758442381681102654478311597742722130780228761564773249462621046146922461196902581004638260049 : Rat) / (477313995361328125 * 2 ^ 494)), ((6588939035782377565922695012349809648353117026541898708728098197881362665674112204053290809487062487866702530751810847448227427928287178618559759427491483216518673583 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G034082P06AtanPositive : QI := ⟨((31758988988980651800764193238467049585240546900926968324806121210605283672273305513139620543392222250777719937456550311999318735371942422789656551409073587703148874577 : Rat) / (477313995361328125 * 2 ^ 494)), ((31758988989002855339850974112109477239395102076577542065501558904527351064204991590065910148032167882532185744036200970661327084074035431414354139626184660758451025071 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G034082P06AtanValue : QI := ⟨((-1430357075825 : Rat) / 1099511627776), ((-1430357075823 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e93d7a2c3f2af146 : q11EdgeS005G034082P06AtanSeries.lo = N3.frac (6378098550062255613634947928930316929991363207277099861554625297107220111600139821799285357847399341454725659084235991842512209363966150195326707638049) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d11b30016604b34 : q11EdgeS005G034082P06AtanSeries.hi = N3.frac (6378098550295076593857625718353243341070405107338814089134373455478746629416312777895395099518040445481442915012404117636419825312783263064836837400799) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P06AtanSeries_exact : atser q11EdgeS005G034082P06AtanRatio = q11EdgeS005G034082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G034082P06AtanRatio q11EdgeS005G034082P06AtanDown q11EdgeS005G034082P06AtanUp q11EdgeS005G034082P06AtanH0 q11EdgeS005G034082P06AtanP6 q11EdgeS005G034082P06AtanSeries
    q11EdgeS005G034082P06AtanDown_exact q11EdgeS005G034082P06AtanUp_exact q11EdgeS005G034082P06AtanH0_exact q11EdgeS005G034082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P06AtanDown = N3.frac (6850132959) (274877906944) := by simp only [q11EdgeS005G034082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082P06AtanUp = N3.frac (27400531837) (1099511627776) := by simp only [q11EdgeS005G034082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082P06AtanH0 = N3.frac (947914576192716674556072844126868752747460355791794226198020925585588690345737850385050709712241904576517182565203997) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ba7e5dcd047f4347
  have hBridge7 : q11EdgeS005G034082P06AtanP6 = N3.frac (10675494796050870429053299405512630696352369881468259210950370497656014888484452933683524731133915102974772582728350081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_039c945087026e4e
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (6850132959 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G034082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (6850132959 : Int) * (947914576192716674556072844126868752747460355791794226198020925585588690345737850385050709712241904576517182565203997 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (6493340880694245228125431283158333220662599986755236170624964402925527463154983954096446707486169676320533289719724066408237123 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanH0) = N3.frac (6493340880694245228125431283158333220662599986755236170624964402925527463154983954096446707486169676320533289719724066408237123) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6850132959 : Int) * (10675494796050870429053299405512630696352369881468259210950370497656014888484452933683524731133915102974772582728350081 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (73128558756061050566696477425397177823878490002804645733286466659254699832202060600109754036032045289595368614477025033548419679 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanP6) = N3.frac (73128558756061050566696477425397177823878490002804645733286466659254699832202060600109754036032045289595368614477025033548419679) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (73128558756061050566696477425397177823878490002804645733286466659254699832202060600109754036032045289595368614477025033548419679 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (73128558756061050566696477425397177823878490002804645733286466659254699832202060600109754036032045289595368614477025033548419679 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanP6) / (13 : Rat)) = N3.frac (73128558756061050566696477425397177823878490002804645733286466659254699832202060600109754036032045289595368614477025033548419679) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6493340880694245228125431283158333220662599986755236170624964402925527463154983954096446707486169676320533289719724066408237123 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (73128558756061050566696477425397177823878490002804645733286466659254699832202060600109754036032045289595368614477025033548419679 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6378098550062255613634947928930316929991363207277099861554625297107220111600139821799285357847399341454725659084235991842512209363966150195326707638049 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanH0) - ((q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanP6) / (13 : Rat))) = N3.frac (6378098550062255613634947928930316929991363207277099861554625297107220111600139821799285357847399341454725659084235991842512209363966150195326707638049) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6493340880694245228125431283158333220662599986755236170624964402925527463154983954096446707486169676320533289719724066408237123 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (73128558756061050566696477425397177823878490002804645733286466659254699832202060600109754036032045289595368614477025033548419679 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6378098550062255613691256919172483938927719494894655688479011734409379688814770401126911476718194928116810169691980666715500643197113459471158990790879 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanH0) + ((q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanP6) / (13 : Rat))) = N3.frac (6378098550062255613691256919172483938927719494894655688479011734409379688814770401126911476718194928116810169691980666715500643197113459471158990790879) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((27400531837 : Int) * 274877906944 - (6850132959 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G034082P06AtanUp - q11EdgeS005G034082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((6378098550062255613691256919172483938927719494894655688479011734409379688814770401126911476718194928116810169691980666715500643197113459471158990790879 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6378098550295076593857625718353243341070405107338814089134373455478746629416312777895395099518040445481442915012404117636419825312783263064836837400799 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanH0) + ((q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G034082P06AtanUp - q11EdgeS005G034082P06AtanDown)) = N3.frac (6378098550295076593857625718353243341070405107338814089134373455478746629416312777895395099518040445481442915012404117636419825312783263064836837400799) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G034082P06AtanSeries.lo = N3.frac (6378098550062255613634947928930316929991363207277099861554625297107220111600139821799285357847399341454725659084235991842512209363966150195326707638049) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e93d7a2c3f2af146
  have hBridge52 : q11EdgeS005G034082P06AtanSeries.hi = N3.frac (6378098550295076593857625718353243341070405107338814089134373455478746629416312777895395099518040445481442915012404117636419825312783263064836837400799) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6d11b30016604b34
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (6378098550062255613634947928930316929991363207277099861554625297107220111600139821799285357847399341454725659084235991842512209363966150195326707638049 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6378098550062255613634947928930316929991363207277099861554625297107220111600139821799285357847399341454725659084235991842512209363966150195326707638049 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanH0) - ((q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanP6) / (13 : Rat))) = q11EdgeS005G034082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (6378098550295076593857625718353243341070405107338814089134373455478746629416312777895395099518040445481442915012404117636419825312783263064836837400799 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6378098550295076593857625718353243341070405107338814089134373455478746629416312777895395099518040445481442915012404117636419825312783263064836837400799 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanH0) + ((q11EdgeS005G034082P06AtanDown * q11EdgeS005G034082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G034082P06AtanUp - q11EdgeS005G034082P06AtanDown)) = q11EdgeS005G034082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f37958c0f063a52e : q11EdgeS005G034082P06AtanShifted.lo = N3.frac (6588939035760174026957979384756847159183443836321909322409783423522093559758442381681102654478311597742722130780228761564773249462621046146922461196902581004638260049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10fbbbb2079d826c : q11EdgeS005G034082P06AtanShifted.hi = N3.frac (6588939035782377565922695012349809648353117026541898708728098197881362665674112204053290809487062487866702530751810847448227427928287178618559759427491483216518673583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P06AtanShifted_exact : atanS q11EdgeS005G034082P06AtanReduced = q11EdgeS005G034082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G034082P06AtanReduced q11EdgeS005G034082P06AtanRatio q11EdgeS005G034082P06AtanIndex q11EdgeS005G034082P06AtanSeries q11EdgeS005G034082P06AtanShifted
    q11EdgeS005G034082P06AtanIndex_exact q11EdgeS005G034082P06AtanRatio_exact q11EdgeS005G034082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082P06AtanSeries.lo = N3.frac (6378098550062255613634947928930316929991363207277099861554625297107220111600139821799285357847399341454725659084235991842512209363966150195326707638049) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e93d7a2c3f2af146
  have hBridge9 : q11EdgeS005G034082P06AtanSeries.hi = N3.frac (6378098550295076593857625718353243341070405107338814089134373455478746629416312777895395099518040445481442915012404117636419825312783263064836837400799) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6d11b30016604b34
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (6378098550062255613634947928930316929991363207277099861554625297107220111600139821799285357847399341454725659084235991842512209363966150195326707638049 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (6588939035760174026957979384756847159183443836321909322409783423522093559758442381681102654478311597742722130780228761564773249462621046146922461196902581004638260049 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G034082P06AtanSeries.lo) = N3.frac (6588939035760174026957979384756847159183443836321909322409783423522093559758442381681102654478311597742722130780228761564773249462621046146922461196902581004638260049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (6378098550295076593857625718353243341070405107338814089134373455478746629416312777895395099518040445481442915012404117636419825312783263064836837400799 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (6588939035782377565922695012349809648353117026541898708728098197881362665674112204053290809487062487866702530751810847448227427928287178618559759427491483216518673583 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G034082P06AtanSeries.hi) = N3.frac (6588939035782377565922695012349809648353117026541898708728098197881362665674112204053290809487062487866702530751810847448227427928287178618559759427491483216518673583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G034082P06AtanShifted.lo = N3.frac (6588939035760174026957979384756847159183443836321909322409783423522093559758442381681102654478311597742722130780228761564773249462621046146922461196902581004638260049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f37958c0f063a52e
  have hBridge21 : q11EdgeS005G034082P06AtanShifted.hi = N3.frac (6588939035782377565922695012349809648353117026541898708728098197881362665674112204053290809487062487866702530751810847448227427928287178618559759427491483216518673583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_10fbbbb2079d826c
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (6588939035760174026957979384756847159183443836321909322409783423522093559758442381681102654478311597742722130780228761564773249462621046146922461196902581004638260049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (6588939035760174026957979384756847159183443836321909322409783423522093559758442381681102654478311597742722130780228761564773249462621046146922461196902581004638260049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G034082P06AtanSeries.lo) = q11EdgeS005G034082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (6588939035782377565922695012349809648353117026541898708728098197881362665674112204053290809487062487866702530751810847448227427928287178618559759427491483216518673583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (6588939035782377565922695012349809648353117026541898708728098197881362665674112204053290809487062487866702530751810847448227427928287178618559759427491483216518673583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G034082P06AtanSeries.hi) = q11EdgeS005G034082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G034082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0a3375ef1fae14ec : q11EdgeS005G034082P06AtanPositive.lo = N3.frac (31758988988980651800764193238467049585240546900926968324806121210605283672273305513139620543392222250777719937456550311999318735371942422789656551409073587703148874577) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53202059b2150642 : q11EdgeS005G034082P06AtanPositive.hi = N3.frac (31758988989002855339850974112109477239395102076577542065501558904527351064204991590065910148032167882532185744036200970661327084074035431414354139626184660758451025071) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P06AtanPositive_exact : atanP q11EdgeS005G034082P06AtanMagnitude = q11EdgeS005G034082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G034082P06AtanMagnitude q11EdgeS005G034082P06AtanReduced q11EdgeS005G034082P06AtanShifted q11EdgeS005G034082P06AtanPositive
    q11EdgeS005G034082P06AtanReduced_exact q11EdgeS005G034082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P06AtanMagnitude = N3.frac (304741869994859623610631) (84305063489450000000000) := by simp only [q11EdgeS005G034082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 84305063489450000000000 < (304741869994859623610631 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G034082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G034082P06AtanShifted.lo = N3.frac (6588939035760174026957979384756847159183443836321909322409783423522093559758442381681102654478311597742722130780228761564773249462621046146922461196902581004638260049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f37958c0f063a52e
  have hBridge24 : q11EdgeS005G034082P06AtanShifted.hi = N3.frac (6588939035782377565922695012349809648353117026541898708728098197881362665674112204053290809487062487866702530751810847448227427928287178618559759427491483216518673583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_10fbbbb2079d826c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (6588939035782377565922695012349809648353117026541898708728098197881362665674112204053290809487062487866702530751810847448227427928287178618559759427491483216518673583 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (31758988988980651800764193238467049585240546900926968324806121210605283672273305513139620543392222250777719937456550311999318735371942422789656551409073587703148874577 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082P06AtanShifted.hi) = N3.frac (31758988988980651800764193238467049585240546900926968324806121210605283672273305513139620543392222250777719937456550311999318735371942422789656551409073587703148874577) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (6588939035760174026957979384756847159183443836321909322409783423522093559758442381681102654478311597742722130780228761564773249462621046146922461196902581004638260049 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (31758988989002855339850974112109477239395102076577542065501558904527351064204991590065910148032167882532185744036200970661327084074035431414354139626184660758451025071 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082P06AtanShifted.lo) = N3.frac (31758988989002855339850974112109477239395102076577542065501558904527351064204991590065910148032167882532185744036200970661327084074035431414354139626184660758451025071) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G034082P06AtanPositive.lo = N3.frac (31758988988980651800764193238467049585240546900926968324806121210605283672273305513139620543392222250777719937456550311999318735371942422789656551409073587703148874577) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a3375ef1fae14ec
  have hBridge46 : q11EdgeS005G034082P06AtanPositive.hi = N3.frac (31758988989002855339850974112109477239395102076577542065501558904527351064204991590065910148032167882532185744036200970661327084074035431414354139626184660758451025071) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_53202059b2150642
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (31758988988980651800764193238467049585240546900926968324806121210605283672273305513139620543392222250777719937456550311999318735371942422789656551409073587703148874577 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (31758988988980651800764193238467049585240546900926968324806121210605283672273305513139620543392222250777719937456550311999318735371942422789656551409073587703148874577 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082P06AtanShifted.hi) = q11EdgeS005G034082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (31758988989002855339850974112109477239395102076577542065501558904527351064204991590065910148032167882532185744036200970661327084074035431414354139626184660758451025071 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (31758988989002855339850974112109477239395102076577542065501558904527351064204991590065910148032167882532185744036200970661327084074035431414354139626184660758451025071 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082P06AtanShifted.lo) = q11EdgeS005G034082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G034082P06AtanValue_exact : atanI q11EdgeS005G034082P06AtanArgument = q11EdgeS005G034082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G034082P06AtanArgument q11EdgeS005G034082P06AtanMagnitude q11EdgeS005G034082P06AtanPositive q11EdgeS005G034082P06AtanValue
    q11EdgeS005G034082P06AtanMagnitude_exact q11EdgeS005G034082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P06AtanArgument = N3.frac (-304741869994859623610631) (84305063489450000000000) := by simp only [q11EdgeS005G034082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-304741869994859623610631 : Int) * 1 < (0 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G034082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082P06AtanPositive.lo = N3.frac (31758988988980651800764193238467049585240546900926968324806121210605283672273305513139620543392222250777719937456550311999318735371942422789656551409073587703148874577) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a3375ef1fae14ec
  have hBridge10 : q11EdgeS005G034082P06AtanPositive.hi = N3.frac (31758988989002855339850974112109477239395102076577542065501558904527351064204991590065910148032167882532185744036200970661327084074035431414354139626184660758451025071) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_53202059b2150642
  have hBridge11 : (-q11EdgeS005G034082P06AtanPositive.hi) = N3.frac (-31758988989002855339850974112109477239395102076577542065501558904527351064204991590065910148032167882532185744036200970661327084074035431414354139626184660758451025071) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (31758988989002855339850974112109477239395102076577542065501558904527351064204991590065910148032167882532185744036200970661327084074035431414354139626184660758451025071) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1430357075825 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (-31758988989002855339850974112109477239395102076577542065501558904527351064204991590065910148032167882532185744036200970661327084074035431414354139626184660758451025071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15835300763997175377450496967684182666717688513467550952262606456410877401740396260813090389716938010534080623241340587077886934062997077474717897113162675809004027904 rfl
  have hInt14 : (-31758988989002855339850974112109477239395102076577542065501558904527351064204991590065910148032167882532185744036200970661327084074035431414354139626184660758451025071 : Int) * 1099511627776 < ((-1430357075825 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8577748445895857619525900118432688208706895399092106250940644454409412524498552065283990931896776545176753424044034643534171063241437091209629494886837324190995972095 rfl
  have hBridge15 : (rdn (-q11EdgeS005G034082P06AtanPositive.hi)) = N3.frac (-1430357075825) 1099511627776 := root129_rdn_cert (-1430357075825 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G034082P06AtanPositive.lo) = N3.frac (-31758988988980651800764193238467049585240546900926968324806121210605283672273305513139620543392222250777719937456550311999318735371942422789656551409073587703148874577) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (31758988988980651800764193238467049585240546900926968324806121210605283672273305513139620543392222250777719937456550311999318735371942422789656551409073587703148874577) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-1430357075823 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (-31758988988980651800764193238467049585240546900926968324806121210605283672273305513139620543392222250777719937456550311999318735371942422789656551409073587703148874577 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15835300957798621282883104077359442056061038021269926850099335335569714908961685900370113030596597204547713278851319047205929747849015205127524136342483832980266549247 rfl
  have hInt19 : (-31758988988980651800764193238467049585240546900926968324806121210605283672273305513139620543392222250777719937456550311999318735371942422789656551409073587703148874577 : Int) * 1099511627776 ≤ (-1430357075823 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8577748252094411714093293008757428819363545891289730353103915575250575017277262425726968291017117351163120768434056183406128249455418963556823255657516167019733450752 rfl
  have hBridge20 : (rup (-q11EdgeS005G034082P06AtanPositive.lo)) = N3.frac (-1430357075823) 1099511627776 := root129_rup_cert (-1430357075823 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G034082P06AtanValue.lo = N3.frac (-1430357075825) (1099511627776) := by simp only [q11EdgeS005G034082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G034082P06AtanValue.hi = N3.frac (-1430357075823) (1099511627776) := by simp only [q11EdgeS005G034082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1430357075825 : Int) * 1099511627776 = (-1430357075825 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G034082P06AtanPositive.hi)) = q11EdgeS005G034082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1430357075823 : Int) * 1099511627776 = (-1430357075823 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G034082P06AtanPositive.lo)) = q11EdgeS005G034082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G034082P06 : EV := ⟨⟨((153052017911 : Rat) / 274877906944), ((306104035829 : Rat) / 549755813888)⟩, ⟨((18652825321 : Rat) / 137438953472), ((298445205159 : Rat) / 2199023255552)⟩, ⟨((-1430357075825 : Rat) / 1099511627776), ((-1430357075823 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G034082P06AtU_exact : edge q11EdgeS005G034082P06U q11EdgeS005G034082Y = q11EdgeS005G034082P06 := by
  refine q11Edge082_exact q11EdgeS005G034082P06U q11EdgeS005G034082Y q11EdgeS005G034082P06LogArgument q11EdgeS005G034082P06AtanArgument q11EdgeS005G034082P06LogValue q11EdgeS005G034082P06AtanValue q11EdgeS005G034082P06
    q11EdgeS005G034082P06LogArgument_exact q11EdgeS005G034082P06AtanArgument_exact q11EdgeS005G034082P06LogValue_exact q11EdgeS005G034082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P06U = N3.frac (-304741869994859623610631) (276060572069952724405000) := by simp only [q11EdgeS005G034082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (276060572069952724405000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-304741869994859623610631 : Int) * 1 < (0 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G034082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (55212114413990544881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 55212114413990544881 ≤ (16861012697890000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G034082P06LogValue.lo = N3.frac (18652825321) (68719476736) := by simp only [q11EdgeS005G034082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G034082P06LogValue.hi = N3.frac (298445205159) (1099511627776) := by simp only [q11EdgeS005G034082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (18652825321 : Int) * (137438953472 : Int) = (18652825321 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P06LogValue.lo) = N3.frac (18652825321) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (298445205159 : Int) * (2199023255552 : Int) = (298445205159 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P06LogValue.hi) = N3.frac (298445205159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G034082P06AtanValue.lo = N3.frac (-1430357075825) (1099511627776) := by simp only [q11EdgeS005G034082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G034082P06AtanValue.hi = N3.frac (-1430357075823) (1099511627776) := by simp only [q11EdgeS005G034082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((298445205159 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1900578050393 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1900578050393) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-304741869994859623610631 : Int) * (-1900578050393 : Int) * (607063617922814963499814942146560000 : Int) = (579185709147947368373606857328527983 : Int) * 276060572069952724405000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P06LogValue.hi) - (1 : Rat))) = N3.frac (579185709147947368373606857328527983) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16861012697890000000 : Int) * (-1430357075825 : Int) * (474268451502199190234230423552 : Int) = (-188416162640641676152416015625 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G034082Y * q11EdgeS005G034082P06AtanValue.lo) = N3.frac (-188416162640641676152416015625) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((579185709147947368373606857328527983 : Int) * 474268451502199190234230423552 + (-188416162640641676152416015625 : Int) * 607063617922814963499814942146560000) * (607063617922814963499814942146560000 : Int) = (338013020967926022898514357328527983 : Int) * 607063617922814963499814942146560000 * 474268451502199190234230423552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P06AtanValue.lo)) = N3.frac (338013020967926022898514357328527983) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((18652825321 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-118786128151 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P06LogValue.lo) - (1 : Rat)) = N3.frac (-118786128151) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (37941476120175935218738433884160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-304741869994859623610631 : Int) * (-118786128151 : Int) * (37941476120175935218738433884160000 : Int) = (36199106822184776961468039291973281 : Int) * 276060572069952724405000 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeS005G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P06LogValue.lo) - (1 : Rat))) = N3.frac (36199106822184776961468039291973281) (37941476120175935218738433884160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (36482188577092245402633109504 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (16861012697890000000 : Int) * (-1430357075823 : Int) * (36482188577092245402633109504 : Int) = (-14493550972336786371462421875 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G034082Y * q11EdgeS005G034082P06AtanValue.hi) = N3.frac (-14493550972336786371462421875) (36482188577092245402633109504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (37941476120175935218738433884160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (36482188577092245402633109504 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (37941476120175935218738433884160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((36199106822184776961468039291973281 : Int) * 36482188577092245402633109504 + (-14493550972336786371462421875 : Int) * 37941476120175935218738433884160000) * (37941476120175935218738433884160000 : Int) = (21125813810954519135147120541973281 : Int) * 37941476120175935218738433884160000 * 36482188577092245402633109504 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P06AtanValue.hi)) = N3.frac (21125813810954519135147120541973281) (37941476120175935218738433884160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (607063617922814963499814942146560000 : Nat) := by decide +kernel
  have hInt79 : (612208071644 : Int) * 607063617922814963499814942146560000 ≤ (338013020967926022898514357328527983 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (338013020967926022898514357328527983 : Int) * 1099511627776 < ((612208071644 : Int)+1) * 607063617922814963499814942146560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P06AtanValue.lo))) = N3.frac (612208071644) 1099511627776 := root129_rdn_cert (612208071644 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (37941476120175935218738433884160000 : Nat) := by decide +kernel
  have hInt83 : ((612208071658 : Int)-1) * 37941476120175935218738433884160000 < (21125813810954519135147120541973281 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (21125813810954519135147120541973281 : Int) * 1099511627776 ≤ (612208071658 : Int) * 37941476120175935218738433884160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P06AtanValue.hi))) = N3.frac (612208071658) 1099511627776 := root129_rup_cert (612208071658 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G034082P06.g.lo = N3.frac (153052017911) (274877906944) := by simp only [q11EdgeS005G034082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (612208071644 : Int) * 274877906944 = (153052017911 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P06AtanValue.lo))) = q11EdgeS005G034082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G034082P06.g.hi = N3.frac (306104035829) (549755813888) := by simp only [q11EdgeS005G034082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (612208071658 : Int) * 549755813888 = (306104035829 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P06AtanValue.hi))) = q11EdgeS005G034082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G034082P06.l.lo = N3.frac (18652825321) (137438953472) := by simp only [q11EdgeS005G034082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (18652825321 : Int) * 137438953472 = (18652825321 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P06LogValue.lo) = q11EdgeS005G034082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G034082P06.l.hi = N3.frac (298445205159) (2199023255552) := by simp only [q11EdgeS005G034082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (298445205159 : Int) * 2199023255552 = (298445205159 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P06LogValue.hi) = q11EdgeS005G034082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G034082P06.a.lo = N3.frac (-1430357075825) (1099511627776) := by simp only [q11EdgeS005G034082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1430357075825 : Int) * 1099511627776 = (-1430357075825 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G034082P06AtanValue.lo = q11EdgeS005G034082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G034082P06.a.hi = N3.frac (-1430357075823) (1099511627776) := by simp only [q11EdgeS005G034082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1430357075823 : Int) * 1099511627776 = (-1430357075823 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G034082P06AtanValue.hi = q11EdgeS005G034082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G034082P06_exact : edge (q11EdgeS005G034082X - pinnedEdge 6) q11EdgeS005G034082Y = q11EdgeS005G034082P06 := by
  rw [q11EdgeS005G034082P06U_exact]
  exact q11EdgeS005G034082P06AtU_exact

end Li2Lean.P0.Q11Data
end
