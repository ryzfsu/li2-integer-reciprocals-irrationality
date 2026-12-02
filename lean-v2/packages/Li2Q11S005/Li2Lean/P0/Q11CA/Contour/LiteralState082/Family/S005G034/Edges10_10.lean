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

def q11EdgeS005G034082F01U : Rat := ((385409560180022187401869 : Rat) / 276060572069952724405000)
def q11EdgeS005G034082F01LogArgument : Rat := ((155647872808118339516253039392233641696504693161 : Rat) / 76209439451589562229298702971681882604025000000)
def q11EdgeS005G034082F01AtanArgument : Rat := ((385409560180022187401869 : Rat) / 84305063489450000000000)
theorem q11EdgeS005G034082F01U_exact : q11EdgeS005G034082X + frequencyEdge 1 = q11EdgeS005G034082F01U := by
  have hBridge1 : q11EdgeS005G034082X = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-28681297924906899205631 : Int) * 2 + (3 : Int) * 276060572069952724405000) * (276060572069952724405000 : Int) = (385409560180022187401869 : Int) * 276060572069952724405000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082X + frequencyEdge 1) = N3.frac (385409560180022187401869) (276060572069952724405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G034082F01U = N3.frac (385409560180022187401869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (385409560180022187401869 : Int) * 276060572069952724405000 = (385409560180022187401869 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G034082X + frequencyEdge 1) = q11EdgeS005G034082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G034082F01LogArgument_exact : q11EdgeS005G034082F01U ^ 2 + q11EdgeS005G034082Y ^ 2 = q11EdgeS005G034082F01LogArgument := by
  have hBridge1 : q11EdgeS005G034082F01U = N3.frac (385409560180022187401869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (385409560180022187401869 : Int) * (385409560180022187401869 : Int) * (76209439451589562229298702971681882604025000000 : Int) = (148540529078158144105991736892233641696504693161 : Int) * 276060572069952724405000 * 276060572069952724405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F01U * q11EdgeS005G034082F01U) = N3.frac (148540529078158144105991736892233641696504693161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F01U ^ 2) = (q11EdgeS005G034082F01U * q11EdgeS005G034082F01U) := pow_two q11EdgeS005G034082F01U
  have hBridge8 : (q11EdgeS005G034082F01U ^ 2) = N3.frac (148540529078158144105991736892233641696504693161) (76209439451589562229298702971681882604025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((148540529078158144105991736892233641696504693161 : Int) * 3048377578063582489171948118867275304161 + (284293749198407816410452100000000000000 : Int) * 76209439451589562229298702971681882604025000000) * (76209439451589562229298702971681882604025000000 : Int) = (155647872808118339516253039392233641696504693161 : Int) * 76209439451589562229298702971681882604025000000 * 3048377578063582489171948118867275304161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G034082F01U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = N3.frac (155647872808118339516253039392233641696504693161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082F01LogArgument = N3.frac (155647872808118339516253039392233641696504693161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (155647872808118339516253039392233641696504693161 : Int) * 76209439451589562229298702971681882604025000000 = (155647872808118339516253039392233641696504693161 : Int) * 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G034082F01U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = q11EdgeS005G034082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G034082F01AtanArgument_exact : q11EdgeS005G034082F01U / q11EdgeS005G034082Y = q11EdgeS005G034082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G034082F01U = N3.frac (385409560180022187401869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16861012697890000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (385409560180022187401869 : Int) * 55212114413990544881 * (84305063489450000000000 : Int) = (385409560180022187401869 : Int) * 276060572069952724405000 * (16861012697890000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F01U / q11EdgeS005G034082Y) = N3.frac (385409560180022187401869) (84305063489450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G034082F01AtanArgument = N3.frac (385409560180022187401869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (385409560180022187401869 : Int) * 84305063489450000000000 = (385409560180022187401869 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082F01U / q11EdgeS005G034082Y) = q11EdgeS005G034082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G034082F01LogK : Int := 1
def q11EdgeS005G034082F01LogDown : Rat := ((140350597661 : Rat) / 137438953472)
def q11EdgeS005G034082F01LogUp : Rat := ((1122804781289 : Rat) / 1099511627776)
def q11EdgeS005G034082F01LogY : Rat := ((2911644189 : Rat) / 277789551133)
theorem q11EdgeS005G034082F01LogK_exact : logRed q11EdgeS005G034082F01LogArgument = q11EdgeS005G034082F01LogK := by
  have hBridge1 : q11EdgeS005G034082F01LogArgument = N3.frac (155647872808118339516253039392233641696504693161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (76209439451589562229298702971681882604025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (34291394458291007404691522775204083843915356441 : Int) * 155647872808118339516253039392233641696504693161 + (-70035715279700389935054414659541850964083907626 : Int) * 76209439451589562229298702971681882604025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G034082F01LogArgument.num = (155647872808118339516253039392233641696504693161 : Int) ∧ q11EdgeS005G034082F01LogArgument.den = (76209439451589562229298702971681882604025000000 : Nat) := N3.canonical hInt2 (34291394458291007404691522775204083843915356441) (-70035715279700389935054414659541850964083907626) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 156 ≤ 155647872808118339516253039392233641696504693161 := by decide +kernel
  have hInt6 : (155647872808118339516253039392233641696504693161 : Nat) < 2 ^ (156 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 155647872808118339516253039392233641696504693161 = 156 := N3.log2 hInt5 hInt6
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
  have hInt21 : (155647872808118339516253039392233641696504693161 : Int) * 1 * (152418878903179124458597405943363765208050000000 : Int) = (155647872808118339516253039392233641696504693161 : Int) * 76209439451589562229298702971681882604025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082F01LogArgument / pow2z (1 : Int)) = N3.frac (155647872808118339516253039392233641696504693161) (152418878903179124458597405943363765208050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (155647872808118339516253039392233641696504693161 : Int) * 3 ≤ (4 : Int) * 152418878903179124458597405943363765208050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G034082F01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (152418878903179124458597405943363765208050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 152418878903179124458597405943363765208050000000 ≤ (155647872808118339516253039392233641696504693161 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G034082F01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (156 : Int) - 155 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G034082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G034082F01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 155647872808118339516253039392233641696504693161 : Int) - (Nat.log2 76209439451589562229298702971681882604025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G034082F01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G034082F01LogDown_exact : rdn (q11EdgeS005G034082F01LogArgument / pow2z q11EdgeS005G034082F01LogK) = q11EdgeS005G034082F01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G034082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G034082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F01LogArgument = N3.frac (155647872808118339516253039392233641696504693161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (152418878903179124458597405943363765208050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (155647872808118339516253039392233641696504693161 : Int) * 1 * (152418878903179124458597405943363765208050000000 : Int) = (155647872808118339516253039392233641696504693161 : Int) * 76209439451589562229298702971681882604025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F01LogArgument / pow2z q11EdgeS005G034082F01LogK) = N3.frac (155647872808118339516253039392233641696504693161) (152418878903179124458597405943363765208050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (152418878903179124458597405943363765208050000000 : Nat) := by decide +kernel
  have hInt17 : (1122804781288 : Int) * 152418878903179124458597405943363765208050000000 ≤ (155647872808118339516253039392233641696504693161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (155647872808118339516253039392233641696504693161 : Int) * 1099511627776 < ((1122804781288 : Int)+1) * 152418878903179124458597405943363765208050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G034082F01LogArgument / pow2z q11EdgeS005G034082F01LogK)) = N3.frac (1122804781288) 1099511627776 := root129_rdn_cert (1122804781288 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082F01LogDown = N3.frac (140350597661) (137438953472) := by simp only [q11EdgeS005G034082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1122804781288 : Int) * 137438953472 = (140350597661 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G034082F01LogArgument / pow2z q11EdgeS005G034082F01LogK)) = q11EdgeS005G034082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082F01LogUp_exact : rup (q11EdgeS005G034082F01LogArgument / pow2z q11EdgeS005G034082F01LogK) = q11EdgeS005G034082F01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G034082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G034082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F01LogArgument = N3.frac (155647872808118339516253039392233641696504693161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (152418878903179124458597405943363765208050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (155647872808118339516253039392233641696504693161 : Int) * 1 * (152418878903179124458597405943363765208050000000 : Int) = (155647872808118339516253039392233641696504693161 : Int) * 76209439451589562229298702971681882604025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F01LogArgument / pow2z q11EdgeS005G034082F01LogK) = N3.frac (155647872808118339516253039392233641696504693161) (152418878903179124458597405943363765208050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (152418878903179124458597405943363765208050000000 : Nat) := by decide +kernel
  have hInt17 : ((1122804781289 : Int)-1) * 152418878903179124458597405943363765208050000000 < (155647872808118339516253039392233641696504693161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (155647872808118339516253039392233641696504693161 : Int) * 1099511627776 ≤ (1122804781289 : Int) * 152418878903179124458597405943363765208050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G034082F01LogArgument / pow2z q11EdgeS005G034082F01LogK)) = N3.frac (1122804781289) 1099511627776 := root129_rup_cert (1122804781289 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082F01LogUp = N3.frac (1122804781289) (1099511627776) := by simp only [q11EdgeS005G034082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1122804781289 : Int) * 1099511627776 = (1122804781289 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G034082F01LogArgument / pow2z q11EdgeS005G034082F01LogK)) = q11EdgeS005G034082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082F01LogY_exact : logCoordinate q11EdgeS005G034082F01LogDown = q11EdgeS005G034082F01LogY := by
  have hBridge1 : q11EdgeS005G034082F01LogDown = N3.frac (140350597661) (137438953472) := by simp only [q11EdgeS005G034082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((140350597661 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (2911644189 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082F01LogDown - (1 : Rat)) = N3.frac (2911644189) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((140350597661 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (277789551133 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082F01LogDown + (1 : Rat)) = N3.frac (277789551133) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2911644189 : Int) * 137438953472 * (277789551133 : Int) = (2911644189 : Int) * 137438953472 * (277789551133 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G034082F01LogDown - (1 : Rat)) / (q11EdgeS005G034082F01LogDown + (1 : Rat))) = N3.frac (2911644189) (277789551133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G034082F01LogDown = ((q11EdgeS005G034082F01LogDown - (1 : Rat)) / (q11EdgeS005G034082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G034082F01LogDown = N3.frac (2911644189) (277789551133) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G034082F01LogY = N3.frac (2911644189) (277789551133) := by simp only [q11EdgeS005G034082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2911644189 : Int) * 277789551133 = (2911644189 : Int) * 277789551133 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G034082F01LogDown = q11EdgeS005G034082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G034082F01LogH0 : Rat := ((1053502800601878302421186921401001326623399068103871721312589736187356461883518445145127472008418738003876714847525868 : Rat) / 1053464219737340476421809754519835042089560095980260329574257920779640690933563851595584964073492993054408243318517865)
def q11EdgeS005G034082F01LogH1 : Rat := ((13652638979926262047019726948519017060141318260279878820147761033572595990092802718901057528129 : Rat) / 40955217091518474577598110632958869032051488973522593122221298416316183925236088781307372896355)
def q11EdgeS005G034082F01LogH2 : Rat := ((35385084981199058085218200836563871192091992479080613969628960991477088 : Rat) / 176911541052160956252701364084738131286511796062206153036045744043031065)
def q11EdgeS005G034082F01LogH3 : Rat := ((65507861240170640247141457295024360117557363175 : Rat) / 458515846040019467684222713634191007085175351517)
def q11EdgeS005G034082F01LogH4 : Rat := ((848913680952359874630068 : Rat) / 7639536437148688536785211)
def q11EdgeS005G034082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082F01LogP1 : Rat := ((8477671883337467721 : Rat) / 77167034718673621583689)
def q11EdgeS005G034082F01LogP2 : Rat := ((71870920561530646908597461748716933841 : Rat) / 5954751247272980099795100177067415676430848721)
def q11EdgeS005G034082F01LogP3 : Rat := ((609298082474069052507889360116165642072541070940430046361 : Rat) / 459510496239379107149873672947371769575355314447288709184534400111769)
def q11EdgeS005G034082F01LogP4 : Rat := ((5165429222361848718348778388678145834447573997963114323852202422268371013281 : Rat) / 35459062416899112188396632582648371456321635474911336036555236724083276125745531412387335841)
def q11EdgeS005G034082F01LogP5 : Rat := ((43790814083786765359102280057422695603231036997350459665507843555821920711778140094357399802601 : Rat) / 2736270700616468769926778583168402706726130119429247609283786807219845950476789224923597309281799981959501930697449)
def q11EdgeS005G034082F01LogP6 : Rat := ((371244153306577453081970020519702005018461672524269835695363972890775592445704645076415162054761764638552609342321 : Rat) / 211149896154160440574253552526647868476304402074471606593668688150595687087164580341198332685128927302905964399150168257052450719692309361)
theorem q11EdgeS005G034082F01LogH6_exact : hsum (q11EdgeS005G034082F01LogY ^ 2) 6 0 = q11EdgeS005G034082F01LogH6 := by
  have hBridge1 : q11EdgeS005G034082F01LogY = N3.frac (2911644189) (277789551133) := by simp only [q11EdgeS005G034082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2911644189 : Int) * (2911644189 : Int) * (77167034718673621583689 : Int) = (8477671883337467721 : Int) * 277789551133 * 277789551133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) = N3.frac (8477671883337467721) (77167034718673621583689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F01LogY ^ 2) = (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) := pow_two q11EdgeS005G034082F01LogY
  have hBridge8 : (q11EdgeS005G034082F01LogY ^ 2) = N3.frac (8477671883337467721) (77167034718673621583689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G034082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G034082F01LogH5_exact : hsum (q11EdgeS005G034082F01LogY ^ 2) 5 1 = q11EdgeS005G034082F01LogH5 := by
  have hBridge1 : q11EdgeS005G034082F01LogY = N3.frac (2911644189) (277789551133) := by simp only [q11EdgeS005G034082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2911644189 : Int) * (2911644189 : Int) * (77167034718673621583689 : Int) = (8477671883337467721 : Int) * 277789551133 * 277789551133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) = N3.frac (8477671883337467721) (77167034718673621583689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F01LogY ^ 2) = (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) := pow_two q11EdgeS005G034082F01LogY
  have hBridge8 : (q11EdgeS005G034082F01LogY ^ 2) = N3.frac (8477671883337467721) (77167034718673621583689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8477671883337467721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 77167034718673621583689 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F01LogY ^ 2) * q11EdgeS005G034082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082F01LogY ^ 2) * q11EdgeS005G034082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082F01LogY ^ 2) * q11EdgeS005G034082F01LogH6)) = q11EdgeS005G034082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F01LogY ^ 2) 5 0 q11EdgeS005G034082F01LogH6 q11EdgeS005G034082F01LogH5 q11EdgeS005G034082F01LogH6_exact hBridge32
theorem q11EdgeS005G034082F01LogH4_exact : hsum (q11EdgeS005G034082F01LogY ^ 2) 4 2 = q11EdgeS005G034082F01LogH4 := by
  have hBridge1 : q11EdgeS005G034082F01LogY = N3.frac (2911644189) (277789551133) := by simp only [q11EdgeS005G034082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2911644189 : Int) * (2911644189 : Int) * (77167034718673621583689 : Int) = (8477671883337467721 : Int) * 277789551133 * 277789551133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) = N3.frac (8477671883337467721) (77167034718673621583689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F01LogY ^ 2) = (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) := pow_two q11EdgeS005G034082F01LogY
  have hBridge8 : (q11EdgeS005G034082F01LogY ^ 2) = N3.frac (8477671883337467721) (77167034718673621583689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F01LogH4 = N3.frac (848913680952359874630068) (7639536437148688536785211) := by simp only [q11EdgeS005G034082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (848837381905409837420579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8477671883337467721 : Int) * (1 : Int) * (848837381905409837420579 : Int) = (8477671883337467721 : Int) * 77167034718673621583689 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F01LogY ^ 2) * q11EdgeS005G034082F01LogH5) = N3.frac (8477671883337467721) (848837381905409837420579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (848837381905409837420579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7639536437148688536785211 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 848837381905409837420579 + (8477671883337467721 : Int) * 9) * (7639536437148688536785211 : Int) = (848913680952359874630068 : Int) * 9 * 848837381905409837420579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082F01LogY ^ 2) * q11EdgeS005G034082F01LogH5)) = N3.frac (848913680952359874630068) (7639536437148688536785211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7639536437148688536785211 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7639536437148688536785211 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (848913680952359874630068 : Int) * 7639536437148688536785211 = (848913680952359874630068 : Int) * 7639536437148688536785211 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082F01LogY ^ 2) * q11EdgeS005G034082F01LogH5)) = q11EdgeS005G034082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F01LogY ^ 2) 4 1 q11EdgeS005G034082F01LogH5 q11EdgeS005G034082F01LogH4 q11EdgeS005G034082F01LogH5_exact hBridge32
theorem q11EdgeS005G034082F01LogH3_exact : hsum (q11EdgeS005G034082F01LogY ^ 2) 3 3 = q11EdgeS005G034082F01LogH3 := by
  have hBridge1 : q11EdgeS005G034082F01LogY = N3.frac (2911644189) (277789551133) := by simp only [q11EdgeS005G034082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2911644189 : Int) * (2911644189 : Int) * (77167034718673621583689 : Int) = (8477671883337467721 : Int) * 277789551133 * 277789551133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) = N3.frac (8477671883337467721) (77167034718673621583689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F01LogY ^ 2) = (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) := pow_two q11EdgeS005G034082F01LogY
  have hBridge8 : (q11EdgeS005G034082F01LogY ^ 2) = N3.frac (8477671883337467721) (77167034718673621583689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F01LogH3 = N3.frac (65507861240170640247141457295024360117557363175) (458515846040019467684222713634191007085175351517) := by simp only [q11EdgeS005G034082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F01LogH4 = N3.frac (848913680952359874630068) (7639536437148688536785211) := by simp only [q11EdgeS005G034082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7639536437148688536785211 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65502263720002781097746101947741572440739335931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8477671883337467721 : Int) * (848913680952359874630068 : Int) * (65502263720002781097746101947741572440739335931 : Int) = (799645738265592770765049611826810974003892 : Int) * 77167034718673621583689 * 7639536437148688536785211 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F01LogY ^ 2) * q11EdgeS005G034082F01LogH4) = N3.frac (799645738265592770765049611826810974003892) (65502263720002781097746101947741572440739335931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65502263720002781097746101947741572440739335931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (458515846040019467684222713634191007085175351517 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 65502263720002781097746101947741572440739335931 + (799645738265592770765049611826810974003892 : Int) * 7) * (458515846040019467684222713634191007085175351517 : Int) = (65507861240170640247141457295024360117557363175 : Int) * 7 * 65502263720002781097746101947741572440739335931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082F01LogY ^ 2) * q11EdgeS005G034082F01LogH4)) = N3.frac (65507861240170640247141457295024360117557363175) (458515846040019467684222713634191007085175351517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (458515846040019467684222713634191007085175351517 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (458515846040019467684222713634191007085175351517 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (65507861240170640247141457295024360117557363175 : Int) * 458515846040019467684222713634191007085175351517 = (65507861240170640247141457295024360117557363175 : Int) * 458515846040019467684222713634191007085175351517 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082F01LogY ^ 2) * q11EdgeS005G034082F01LogH4)) = q11EdgeS005G034082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F01LogY ^ 2) 3 2 q11EdgeS005G034082F01LogH4 q11EdgeS005G034082F01LogH3 q11EdgeS005G034082F01LogH4_exact hBridge32
theorem q11EdgeS005G034082F01LogH2_exact : hsum (q11EdgeS005G034082F01LogY ^ 2) 2 4 = q11EdgeS005G034082F01LogH2 := by
  have hBridge1 : q11EdgeS005G034082F01LogY = N3.frac (2911644189) (277789551133) := by simp only [q11EdgeS005G034082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2911644189 : Int) * (2911644189 : Int) * (77167034718673621583689 : Int) = (8477671883337467721 : Int) * 277789551133 * 277789551133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) = N3.frac (8477671883337467721) (77167034718673621583689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F01LogY ^ 2) = (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) := pow_two q11EdgeS005G034082F01LogY
  have hBridge8 : (q11EdgeS005G034082F01LogY ^ 2) = N3.frac (8477671883337467721) (77167034718673621583689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F01LogH2 = N3.frac (35385084981199058085218200836563871192091992479080613969628960991477088) (176911541052160956252701364084738131286511796062206153036045744043031065) := by simp only [q11EdgeS005G034082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F01LogH3 = N3.frac (65507861240170640247141457295024360117557363175) (458515846040019467684222713634191007085175351517) := by simp only [q11EdgeS005G034082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (458515846040019467684222713634191007085175351517 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (35382308210432191250540272816947626257302359212441230607209148808606213 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8477671883337467721 : Int) * (65507861240170640247141457295024360117557363175 : Int) * (35382308210432191250540272816947626257302359212441230607209148808606213 : Int) = (555354153373366935585603923248986957926653327876672483962436574175 : Int) * 77167034718673621583689 * 458515846040019467684222713634191007085175351517 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F01LogY ^ 2) * q11EdgeS005G034082F01LogH3) = N3.frac (555354153373366935585603923248986957926653327876672483962436574175) (35382308210432191250540272816947626257302359212441230607209148808606213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35382308210432191250540272816947626257302359212441230607209148808606213 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (176911541052160956252701364084738131286511796062206153036045744043031065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 35382308210432191250540272816947626257302359212441230607209148808606213 + (555354153373366935585603923248986957926653327876672483962436574175 : Int) * 5) * (176911541052160956252701364084738131286511796062206153036045744043031065 : Int) = (35385084981199058085218200836563871192091992479080613969628960991477088 : Int) * 5 * 35382308210432191250540272816947626257302359212441230607209148808606213 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082F01LogY ^ 2) * q11EdgeS005G034082F01LogH3)) = N3.frac (35385084981199058085218200836563871192091992479080613969628960991477088) (176911541052160956252701364084738131286511796062206153036045744043031065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176911541052160956252701364084738131286511796062206153036045744043031065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (176911541052160956252701364084738131286511796062206153036045744043031065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (35385084981199058085218200836563871192091992479080613969628960991477088 : Int) * 176911541052160956252701364084738131286511796062206153036045744043031065 = (35385084981199058085218200836563871192091992479080613969628960991477088 : Int) * 176911541052160956252701364084738131286511796062206153036045744043031065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082F01LogY ^ 2) * q11EdgeS005G034082F01LogH3)) = q11EdgeS005G034082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F01LogY ^ 2) 2 3 q11EdgeS005G034082F01LogH3 q11EdgeS005G034082F01LogH2 q11EdgeS005G034082F01LogH3_exact hBridge32
theorem q11EdgeS005G034082F01LogH1_exact : hsum (q11EdgeS005G034082F01LogY ^ 2) 1 5 = q11EdgeS005G034082F01LogH1 := by
  have hBridge1 : q11EdgeS005G034082F01LogY = N3.frac (2911644189) (277789551133) := by simp only [q11EdgeS005G034082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2911644189 : Int) * (2911644189 : Int) * (77167034718673621583689 : Int) = (8477671883337467721 : Int) * 277789551133 * 277789551133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) = N3.frac (8477671883337467721) (77167034718673621583689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F01LogY ^ 2) = (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) := pow_two q11EdgeS005G034082F01LogY
  have hBridge8 : (q11EdgeS005G034082F01LogY ^ 2) = N3.frac (8477671883337467721) (77167034718673621583689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F01LogH1 = N3.frac (13652638979926262047019726948519017060141318260279878820147761033572595990092802718901057528129) (40955217091518474577598110632958869032051488973522593122221298416316183925236088781307372896355) := by simp only [q11EdgeS005G034082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F01LogH2 = N3.frac (35385084981199058085218200836563871192091992479080613969628960991477088) (176911541052160956252701364084738131286511796062206153036045744043031065) := by simp only [q11EdgeS005G034082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (176911541052160956252701364084738131286511796062206153036045744043031065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13651739030506158192532703544319623010683829657840864374073766138772061308412029593769124298785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8477671883337467721 : Int) * (35385084981199058085218200836563871192091992479080613969628960991477088 : Int) * (13651739030506158192532703544319623010683829657840864374073766138772061308412029593769124298785 : Int) = (299983140034618162341134733131349819162867479671482024664964933511560560257708377311076448 : Int) * 77167034718673621583689 * 176911541052160956252701364084738131286511796062206153036045744043031065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F01LogY ^ 2) * q11EdgeS005G034082F01LogH2) = N3.frac (299983140034618162341134733131349819162867479671482024664964933511560560257708377311076448) (13651739030506158192532703544319623010683829657840864374073766138772061308412029593769124298785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13651739030506158192532703544319623010683829657840864374073766138772061308412029593769124298785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (40955217091518474577598110632958869032051488973522593122221298416316183925236088781307372896355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13651739030506158192532703544319623010683829657840864374073766138772061308412029593769124298785 + (299983140034618162341134733131349819162867479671482024664964933511560560257708377311076448 : Int) * 3) * (40955217091518474577598110632958869032051488973522593122221298416316183925236088781307372896355 : Int) = (13652638979926262047019726948519017060141318260279878820147761033572595990092802718901057528129 : Int) * 3 * 13651739030506158192532703544319623010683829657840864374073766138772061308412029593769124298785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082F01LogY ^ 2) * q11EdgeS005G034082F01LogH2)) = N3.frac (13652638979926262047019726948519017060141318260279878820147761033572595990092802718901057528129) (40955217091518474577598110632958869032051488973522593122221298416316183925236088781307372896355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40955217091518474577598110632958869032051488973522593122221298416316183925236088781307372896355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40955217091518474577598110632958869032051488973522593122221298416316183925236088781307372896355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13652638979926262047019726948519017060141318260279878820147761033572595990092802718901057528129 : Int) * 40955217091518474577598110632958869032051488973522593122221298416316183925236088781307372896355 = (13652638979926262047019726948519017060141318260279878820147761033572595990092802718901057528129 : Int) * 40955217091518474577598110632958869032051488973522593122221298416316183925236088781307372896355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082F01LogY ^ 2) * q11EdgeS005G034082F01LogH2)) = q11EdgeS005G034082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F01LogY ^ 2) 1 4 q11EdgeS005G034082F01LogH2 q11EdgeS005G034082F01LogH1 q11EdgeS005G034082F01LogH2_exact hBridge32
theorem q11EdgeS005G034082F01LogH0_exact : hsum (q11EdgeS005G034082F01LogY ^ 2) 0 6 = q11EdgeS005G034082F01LogH0 := by
  have hBridge1 : q11EdgeS005G034082F01LogY = N3.frac (2911644189) (277789551133) := by simp only [q11EdgeS005G034082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2911644189 : Int) * (2911644189 : Int) * (77167034718673621583689 : Int) = (8477671883337467721 : Int) * 277789551133 * 277789551133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) = N3.frac (8477671883337467721) (77167034718673621583689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F01LogY ^ 2) = (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) := pow_two q11EdgeS005G034082F01LogY
  have hBridge8 : (q11EdgeS005G034082F01LogY ^ 2) = N3.frac (8477671883337467721) (77167034718673621583689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F01LogH0 = N3.frac (1053502800601878302421186921401001326623399068103871721312589736187356461883518445145127472008418738003876714847525868) (1053464219737340476421809754519835042089560095980260329574257920779640690933563851595584964073492993054408243318517865) := by simp only [q11EdgeS005G034082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F01LogH1 = N3.frac (13652638979926262047019726948519017060141318260279878820147761033572595990092802718901057528129) (40955217091518474577598110632958869032051488973522593122221298416316183925236088781307372896355) := by simp only [q11EdgeS005G034082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40955217091518474577598110632958869032051488973522593122221298416316183925236088781307372896355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1053464219737340476421809754519835042089560095980260329574257920779640690933563851595584964073492993054408243318517865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8477671883337467721 : Int) * (13652638979926262047019726948519017060141318260279878820147761033572595990092802718901057528129 : Int) * (1053464219737340476421809754519835042089560095980260329574257920779640690933563851595584964073492993054408243318517865 : Int) = (38580864537825999377166881166284533838972123611391738331815407715770949954593549542507934925744949468471529008003 : Int) * 77167034718673621583689 * 40955217091518474577598110632958869032051488973522593122221298416316183925236088781307372896355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F01LogY ^ 2) * q11EdgeS005G034082F01LogH1) = N3.frac (38580864537825999377166881166284533838972123611391738331815407715770949954593549542507934925744949468471529008003) (1053464219737340476421809754519835042089560095980260329574257920779640690933563851595584964073492993054408243318517865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1053464219737340476421809754519835042089560095980260329574257920779640690933563851595584964073492993054408243318517865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1053464219737340476421809754519835042089560095980260329574257920779640690933563851595584964073492993054408243318517865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1053464219737340476421809754519835042089560095980260329574257920779640690933563851595584964073492993054408243318517865 + (38580864537825999377166881166284533838972123611391738331815407715770949954593549542507934925744949468471529008003 : Int) * 1) * (1053464219737340476421809754519835042089560095980260329574257920779640690933563851595584964073492993054408243318517865 : Int) = (1053502800601878302421186921401001326623399068103871721312589736187356461883518445145127472008418738003876714847525868 : Int) * 1 * 1053464219737340476421809754519835042089560095980260329574257920779640690933563851595584964073492993054408243318517865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082F01LogY ^ 2) * q11EdgeS005G034082F01LogH1)) = N3.frac (1053502800601878302421186921401001326623399068103871721312589736187356461883518445145127472008418738003876714847525868) (1053464219737340476421809754519835042089560095980260329574257920779640690933563851595584964073492993054408243318517865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1053464219737340476421809754519835042089560095980260329574257920779640690933563851595584964073492993054408243318517865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1053464219737340476421809754519835042089560095980260329574257920779640690933563851595584964073492993054408243318517865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1053502800601878302421186921401001326623399068103871721312589736187356461883518445145127472008418738003876714847525868 : Int) * 1053464219737340476421809754519835042089560095980260329574257920779640690933563851595584964073492993054408243318517865 = (1053502800601878302421186921401001326623399068103871721312589736187356461883518445145127472008418738003876714847525868 : Int) * 1053464219737340476421809754519835042089560095980260329574257920779640690933563851595584964073492993054408243318517865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082F01LogY ^ 2) * q11EdgeS005G034082F01LogH1)) = q11EdgeS005G034082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F01LogY ^ 2) 0 5 q11EdgeS005G034082F01LogH1 q11EdgeS005G034082F01LogH0 q11EdgeS005G034082F01LogH1_exact hBridge32
theorem q11EdgeS005G034082F01LogP0_exact : (q11EdgeS005G034082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G034082F01LogP0 := by
  have hBridge1 : q11EdgeS005G034082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G034082F01LogP1_exact : (q11EdgeS005G034082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G034082F01LogP1 := by
  have hBridge1 : q11EdgeS005G034082F01LogP1 = N3.frac (8477671883337467721) (77167034718673621583689) := by simp only [q11EdgeS005G034082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F01LogY = N3.frac (2911644189) (277789551133) := by simp only [q11EdgeS005G034082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2911644189 : Int) * (2911644189 : Int) * (77167034718673621583689 : Int) = (8477671883337467721 : Int) * 277789551133 * 277789551133 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) = N3.frac (8477671883337467721) (77167034718673621583689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F01LogY ^ 2) = (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) := pow_two q11EdgeS005G034082F01LogY
  have hBridge10 : (q11EdgeS005G034082F01LogY ^ 2) = N3.frac (8477671883337467721) (77167034718673621583689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8477671883337467721 : Int) * (77167034718673621583689 : Int) = (8477671883337467721 : Int) * 1 * 77167034718673621583689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F01LogP0 * (q11EdgeS005G034082F01LogY ^ 2)) = N3.frac (8477671883337467721) (77167034718673621583689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8477671883337467721 : Int) * 77167034718673621583689 = (8477671883337467721 : Int) * 77167034718673621583689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F01LogP0 * (q11EdgeS005G034082F01LogY ^ 2)) = q11EdgeS005G034082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F01LogY ^ 2) 0 q11EdgeS005G034082F01LogP0 q11EdgeS005G034082F01LogP1 q11EdgeS005G034082F01LogP0_exact hBridge19
theorem q11EdgeS005G034082F01LogP2_exact : (q11EdgeS005G034082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G034082F01LogP2 := by
  have hBridge1 : q11EdgeS005G034082F01LogP2 = N3.frac (71870920561530646908597461748716933841) (5954751247272980099795100177067415676430848721) := by simp only [q11EdgeS005G034082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F01LogP1 = N3.frac (8477671883337467721) (77167034718673621583689) := by simp only [q11EdgeS005G034082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F01LogY = N3.frac (2911644189) (277789551133) := by simp only [q11EdgeS005G034082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2911644189 : Int) * (2911644189 : Int) * (77167034718673621583689 : Int) = (8477671883337467721 : Int) * 277789551133 * 277789551133 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) = N3.frac (8477671883337467721) (77167034718673621583689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F01LogY ^ 2) = (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) := pow_two q11EdgeS005G034082F01LogY
  have hBridge10 : (q11EdgeS005G034082F01LogY ^ 2) = N3.frac (8477671883337467721) (77167034718673621583689) := hBridge9.trans hBridge8
  have hInt11 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5954751247272980099795100177067415676430848721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8477671883337467721 : Int) * (8477671883337467721 : Int) * (5954751247272980099795100177067415676430848721 : Int) = (71870920561530646908597461748716933841 : Int) * 77167034718673621583689 * 77167034718673621583689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F01LogP1 * (q11EdgeS005G034082F01LogY ^ 2)) = N3.frac (71870920561530646908597461748716933841) (5954751247272980099795100177067415676430848721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5954751247272980099795100177067415676430848721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5954751247272980099795100177067415676430848721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (71870920561530646908597461748716933841 : Int) * 5954751247272980099795100177067415676430848721 = (71870920561530646908597461748716933841 : Int) * 5954751247272980099795100177067415676430848721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F01LogP1 * (q11EdgeS005G034082F01LogY ^ 2)) = q11EdgeS005G034082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F01LogY ^ 2) 1 q11EdgeS005G034082F01LogP1 q11EdgeS005G034082F01LogP2 q11EdgeS005G034082F01LogP1_exact hBridge19
theorem q11EdgeS005G034082F01LogP3_exact : (q11EdgeS005G034082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G034082F01LogP3 := by
  have hBridge1 : q11EdgeS005G034082F01LogP3 = N3.frac (609298082474069052507889360116165642072541070940430046361) (459510496239379107149873672947371769575355314447288709184534400111769) := by simp only [q11EdgeS005G034082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F01LogP2 = N3.frac (71870920561530646908597461748716933841) (5954751247272980099795100177067415676430848721) := by simp only [q11EdgeS005G034082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F01LogY = N3.frac (2911644189) (277789551133) := by simp only [q11EdgeS005G034082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2911644189 : Int) * (2911644189 : Int) * (77167034718673621583689 : Int) = (8477671883337467721 : Int) * 277789551133 * 277789551133 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) = N3.frac (8477671883337467721) (77167034718673621583689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F01LogY ^ 2) = (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) := pow_two q11EdgeS005G034082F01LogY
  have hBridge10 : (q11EdgeS005G034082F01LogY ^ 2) = N3.frac (8477671883337467721) (77167034718673621583689) := hBridge9.trans hBridge8
  have hInt11 : (5954751247272980099795100177067415676430848721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (459510496239379107149873672947371769575355314447288709184534400111769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (71870920561530646908597461748716933841 : Int) * (8477671883337467721 : Int) * (459510496239379107149873672947371769575355314447288709184534400111769 : Int) = (609298082474069052507889360116165642072541070940430046361 : Int) * 5954751247272980099795100177067415676430848721 * 77167034718673621583689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F01LogP2 * (q11EdgeS005G034082F01LogY ^ 2)) = N3.frac (609298082474069052507889360116165642072541070940430046361) (459510496239379107149873672947371769575355314447288709184534400111769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (459510496239379107149873672947371769575355314447288709184534400111769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (459510496239379107149873672947371769575355314447288709184534400111769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (609298082474069052507889360116165642072541070940430046361 : Int) * 459510496239379107149873672947371769575355314447288709184534400111769 = (609298082474069052507889360116165642072541070940430046361 : Int) * 459510496239379107149873672947371769575355314447288709184534400111769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F01LogP2 * (q11EdgeS005G034082F01LogY ^ 2)) = q11EdgeS005G034082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F01LogY ^ 2) 2 q11EdgeS005G034082F01LogP2 q11EdgeS005G034082F01LogP3 q11EdgeS005G034082F01LogP2_exact hBridge19
theorem q11EdgeS005G034082F01LogP4_exact : (q11EdgeS005G034082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G034082F01LogP4 := by
  have hBridge1 : q11EdgeS005G034082F01LogP4 = N3.frac (5165429222361848718348778388678145834447573997963114323852202422268371013281) (35459062416899112188396632582648371456321635474911336036555236724083276125745531412387335841) := by simp only [q11EdgeS005G034082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F01LogP3 = N3.frac (609298082474069052507889360116165642072541070940430046361) (459510496239379107149873672947371769575355314447288709184534400111769) := by simp only [q11EdgeS005G034082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F01LogY = N3.frac (2911644189) (277789551133) := by simp only [q11EdgeS005G034082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2911644189 : Int) * (2911644189 : Int) * (77167034718673621583689 : Int) = (8477671883337467721 : Int) * 277789551133 * 277789551133 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) = N3.frac (8477671883337467721) (77167034718673621583689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F01LogY ^ 2) = (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) := pow_two q11EdgeS005G034082F01LogY
  have hBridge10 : (q11EdgeS005G034082F01LogY ^ 2) = N3.frac (8477671883337467721) (77167034718673621583689) := hBridge9.trans hBridge8
  have hInt11 : (459510496239379107149873672947371769575355314447288709184534400111769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35459062416899112188396632582648371456321635474911336036555236724083276125745531412387335841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (609298082474069052507889360116165642072541070940430046361 : Int) * (8477671883337467721 : Int) * (35459062416899112188396632582648371456321635474911336036555236724083276125745531412387335841 : Int) = (5165429222361848718348778388678145834447573997963114323852202422268371013281 : Int) * 459510496239379107149873672947371769575355314447288709184534400111769 * 77167034718673621583689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F01LogP3 * (q11EdgeS005G034082F01LogY ^ 2)) = N3.frac (5165429222361848718348778388678145834447573997963114323852202422268371013281) (35459062416899112188396632582648371456321635474911336036555236724083276125745531412387335841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35459062416899112188396632582648371456321635474911336036555236724083276125745531412387335841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (35459062416899112188396632582648371456321635474911336036555236724083276125745531412387335841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5165429222361848718348778388678145834447573997963114323852202422268371013281 : Int) * 35459062416899112188396632582648371456321635474911336036555236724083276125745531412387335841 = (5165429222361848718348778388678145834447573997963114323852202422268371013281 : Int) * 35459062416899112188396632582648371456321635474911336036555236724083276125745531412387335841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F01LogP3 * (q11EdgeS005G034082F01LogY ^ 2)) = q11EdgeS005G034082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F01LogY ^ 2) 3 q11EdgeS005G034082F01LogP3 q11EdgeS005G034082F01LogP4 q11EdgeS005G034082F01LogP3_exact hBridge19
theorem q11EdgeS005G034082F01LogP5_exact : (q11EdgeS005G034082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G034082F01LogP5 := by
  have hBridge1 : q11EdgeS005G034082F01LogP5 = N3.frac (43790814083786765359102280057422695603231036997350459665507843555821920711778140094357399802601) (2736270700616468769926778583168402706726130119429247609283786807219845950476789224923597309281799981959501930697449) := by simp only [q11EdgeS005G034082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F01LogP4 = N3.frac (5165429222361848718348778388678145834447573997963114323852202422268371013281) (35459062416899112188396632582648371456321635474911336036555236724083276125745531412387335841) := by simp only [q11EdgeS005G034082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F01LogY = N3.frac (2911644189) (277789551133) := by simp only [q11EdgeS005G034082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2911644189 : Int) * (2911644189 : Int) * (77167034718673621583689 : Int) = (8477671883337467721 : Int) * 277789551133 * 277789551133 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) = N3.frac (8477671883337467721) (77167034718673621583689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F01LogY ^ 2) = (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) := pow_two q11EdgeS005G034082F01LogY
  have hBridge10 : (q11EdgeS005G034082F01LogY ^ 2) = N3.frac (8477671883337467721) (77167034718673621583689) := hBridge9.trans hBridge8
  have hInt11 : (35459062416899112188396632582648371456321635474911336036555236724083276125745531412387335841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2736270700616468769926778583168402706726130119429247609283786807219845950476789224923597309281799981959501930697449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5165429222361848718348778388678145834447573997963114323852202422268371013281 : Int) * (8477671883337467721 : Int) * (2736270700616468769926778583168402706726130119429247609283786807219845950476789224923597309281799981959501930697449 : Int) = (43790814083786765359102280057422695603231036997350459665507843555821920711778140094357399802601 : Int) * 35459062416899112188396632582648371456321635474911336036555236724083276125745531412387335841 * 77167034718673621583689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F01LogP4 * (q11EdgeS005G034082F01LogY ^ 2)) = N3.frac (43790814083786765359102280057422695603231036997350459665507843555821920711778140094357399802601) (2736270700616468769926778583168402706726130119429247609283786807219845950476789224923597309281799981959501930697449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2736270700616468769926778583168402706726130119429247609283786807219845950476789224923597309281799981959501930697449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2736270700616468769926778583168402706726130119429247609283786807219845950476789224923597309281799981959501930697449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43790814083786765359102280057422695603231036997350459665507843555821920711778140094357399802601 : Int) * 2736270700616468769926778583168402706726130119429247609283786807219845950476789224923597309281799981959501930697449 = (43790814083786765359102280057422695603231036997350459665507843555821920711778140094357399802601 : Int) * 2736270700616468769926778583168402706726130119429247609283786807219845950476789224923597309281799981959501930697449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F01LogP4 * (q11EdgeS005G034082F01LogY ^ 2)) = q11EdgeS005G034082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F01LogY ^ 2) 4 q11EdgeS005G034082F01LogP4 q11EdgeS005G034082F01LogP5 q11EdgeS005G034082F01LogP4_exact hBridge19
theorem q11EdgeS005G034082F01LogP6_exact : (q11EdgeS005G034082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G034082F01LogP6 := by
  have hBridge1 : q11EdgeS005G034082F01LogP6 = N3.frac (371244153306577453081970020519702005018461672524269835695363972890775592445704645076415162054761764638552609342321) (211149896154160440574253552526647868476304402074471606593668688150595687087164580341198332685128927302905964399150168257052450719692309361) := by simp only [q11EdgeS005G034082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F01LogP5 = N3.frac (43790814083786765359102280057422695603231036997350459665507843555821920711778140094357399802601) (2736270700616468769926778583168402706726130119429247609283786807219845950476789224923597309281799981959501930697449) := by simp only [q11EdgeS005G034082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F01LogY = N3.frac (2911644189) (277789551133) := by simp only [q11EdgeS005G034082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2911644189 : Int) * (2911644189 : Int) * (77167034718673621583689 : Int) = (8477671883337467721 : Int) * 277789551133 * 277789551133 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) = N3.frac (8477671883337467721) (77167034718673621583689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F01LogY ^ 2) = (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) := pow_two q11EdgeS005G034082F01LogY
  have hBridge10 : (q11EdgeS005G034082F01LogY ^ 2) = N3.frac (8477671883337467721) (77167034718673621583689) := hBridge9.trans hBridge8
  have hInt11 : (2736270700616468769926778583168402706726130119429247609283786807219845950476789224923597309281799981959501930697449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (211149896154160440574253552526647868476304402074471606593668688150595687087164580341198332685128927302905964399150168257052450719692309361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43790814083786765359102280057422695603231036997350459665507843555821920711778140094357399802601 : Int) * (8477671883337467721 : Int) * (211149896154160440574253552526647868476304402074471606593668688150595687087164580341198332685128927302905964399150168257052450719692309361 : Int) = (371244153306577453081970020519702005018461672524269835695363972890775592445704645076415162054761764638552609342321 : Int) * 2736270700616468769926778583168402706726130119429247609283786807219845950476789224923597309281799981959501930697449 * 77167034718673621583689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F01LogP5 * (q11EdgeS005G034082F01LogY ^ 2)) = N3.frac (371244153306577453081970020519702005018461672524269835695363972890775592445704645076415162054761764638552609342321) (211149896154160440574253552526647868476304402074471606593668688150595687087164580341198332685128927302905964399150168257052450719692309361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (211149896154160440574253552526647868476304402074471606593668688150595687087164580341198332685128927302905964399150168257052450719692309361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (211149896154160440574253552526647868476304402074471606593668688150595687087164580341198332685128927302905964399150168257052450719692309361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (371244153306577453081970020519702005018461672524269835695363972890775592445704645076415162054761764638552609342321 : Int) * 211149896154160440574253552526647868476304402074471606593668688150595687087164580341198332685128927302905964399150168257052450719692309361 = (371244153306577453081970020519702005018461672524269835695363972890775592445704645076415162054761764638552609342321 : Int) * 211149896154160440574253552526647868476304402074471606593668688150595687087164580341198332685128927302905964399150168257052450719692309361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F01LogP5 * (q11EdgeS005G034082F01LogY ^ 2)) = q11EdgeS005G034082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F01LogY ^ 2) 5 q11EdgeS005G034082F01LogP5 q11EdgeS005G034082F01LogP6 q11EdgeS005G034082F01LogP5_exact hBridge19
def q11EdgeS005G034082F01LogPositive : QI := ⟨((785173235815 : Rat) / 1099511627776), ((785173235817 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082F01LogPositive_exact : logPos q11EdgeS005G034082F01LogArgument q11EdgeS005G034082F01LogK = q11EdgeS005G034082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G034082F01LogArgument q11EdgeS005G034082F01LogK q11EdgeS005G034082F01LogDown q11EdgeS005G034082F01LogUp q11EdgeS005G034082F01LogY q11EdgeS005G034082F01LogH0 q11EdgeS005G034082F01LogP6 q11EdgeS005G034082F01LogPositive
    q11EdgeS005G034082F01LogDown_exact q11EdgeS005G034082F01LogUp_exact q11EdgeS005G034082F01LogY_exact q11EdgeS005G034082F01LogH0_exact q11EdgeS005G034082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F01LogDown = N3.frac (140350597661) (137438953472) := by simp only [q11EdgeS005G034082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082F01LogUp = N3.frac (1122804781289) (1099511627776) := by simp only [q11EdgeS005G034082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082F01LogY = N3.frac (2911644189) (277789551133) := by simp only [q11EdgeS005G034082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G034082F01LogH0 = N3.frac (1053502800601878302421186921401001326623399068103871721312589736187356461883518445145127472008418738003876714847525868) (1053464219737340476421809754519835042089560095980260329574257920779640690933563851595584964073492993054408243318517865) := by simp only [q11EdgeS005G034082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082F01LogP6 = N3.frac (371244153306577453081970020519702005018461672524269835695363972890775592445704645076415162054761764638552609342321) (211149896154160440574253552526647868476304402074471606593668688150595687087164580341198332685128927302905964399150168257052450719692309361) := by simp only [q11EdgeS005G034082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (140350597661 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G034082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (277789551133 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 277789551133 ≤ (2911644189 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G034082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1053464219737340476421809754519835042089560095980260329574257920779640690933563851595584964073492993054408243318517865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (292641352735511890104406901679585894287263061447784914580919752804946260939456685058732173014539549764004752558386124065191491045 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2911644189 : Int) * (1053502800601878302421186921401001326623399068103871721312589736187356461883518445145127472008418738003876714847525868 : Int) * (292641352735511890104406901679585894287263061447784914580919752804946260939456685058732173014539549764004752558386124065191491045 : Int) = (3067425307467684661729833530180025251444310888072653345761229357910959457514746475681125665537572577587701096258208714589381052 : Int) * 277789551133 * 1053464219737340476421809754519835042089560095980260329574257920779640690933563851595584964073492993054408243318517865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogH0) = N3.frac (3067425307467684661729833530180025251444310888072653345761229357910959457514746475681125665537572577587701096258208714589381052) (292641352735511890104406901679585894287263061447784914580919752804946260939456685058732173014539549764004752558386124065191491045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (292641352735511890104406901679585894287263061447784914580919752804946260939456685058732173014539549764004752558386124065191491045 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (292641352735511890104406901679585894287263061447784914580919752804946260939456685058732173014539549764004752558386124065191491045 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (3067425307467684661729833530180025251444310888072653345761229357910959457514746475681125665537572577587701096258208714589381052 : Int) * (292641352735511890104406901679585894287263061447784914580919752804946260939456685058732173014539549764004752558386124065191491045 : Int) = (6134850614935369323459667060360050502888621776145306691522458715821918915029492951362251331075145155175402192516417429178762104 : Int) * 1 * 292641352735511890104406901679585894287263061447784914580919752804946260939456685058732173014539549764004752558386124065191491045 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogH0)) = N3.frac (6134850614935369323459667060360050502888621776145306691522458715821918915029492951362251331075145155175402192516417429178762104) (292641352735511890104406901679585894287263061447784914580919752804946260939456685058732173014539549764004752558386124065191491045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (211149896154160440574253552526647868476304402074471606593668688150595687087164580341198332685128927302905964399150168257052450719692309361 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (58655234874443791757587415112908149405183820498939421633808588001070931822509173018677800823929967339708036176948403286788025247060929421264364056013 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2911644189 : Int) * (371244153306577453081970020519702005018461672524269835695363972890775592445704645076415162054761764638552609342321 : Int) * (58655234874443791757587415112908149405183820498939421633808588001070931822509173018677800823929967339708036176948403286788025247060929421264364056013 : Int) = (1080930881675321376744538150918401102923652766524511228570391285907380285447568227847051667548240391789227390362356051422669 : Int) * 277789551133 * 211149896154160440574253552526647868476304402074471606593668688150595687087164580341198332685128927302905964399150168257052450719692309361 := by decide +kernel
  have hBridge31 : (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogP6) = N3.frac (1080930881675321376744538150918401102923652766524511228570391285907380285447568227847051667548240391789227390362356051422669) (58655234874443791757587415112908149405183820498939421633808588001070931822509173018677800823929967339708036176948403286788025247060929421264364056013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (277789551133 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (2911644189 : Int) * (2911644189 : Int) * (77167034718673621583689 : Int) = (8477671883337467721 : Int) * 277789551133 * 277789551133 := by decide +kernel
  have hBridge36 : (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) = N3.frac (8477671883337467721) (77167034718673621583689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G034082F01LogY ^ 2) = (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogY) := pow_two q11EdgeS005G034082F01LogY
  have hBridge38 : (q11EdgeS005G034082F01LogY ^ 2) = N3.frac (8477671883337467721) (77167034718673621583689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 77167034718673621583689 - (8477671883337467721 : Int) * 1) * (77167034718673621583689 : Int) = (77158557046790284115968 : Int) * 1 * 77167034718673621583689 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G034082F01LogY ^ 2)) = N3.frac (77158557046790284115968) (77167034718673621583689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (58655234874443791757587415112908149405183820498939421633808588001070931822509173018677800823929967339708036176948403286788025247060929421264364056013 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (77167034718673621583689 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (58648790933228239312660848030731312762429926937108176810360150372363774404434483715622150149350024902334523510096543995537313893691138911613334061056 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (77158557046790284115968 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1080930881675321376744538150918401102923652766524511228570391285907380285447568227847051667548240391789227390362356051422669 : Int) * 77167034718673621583689 * (58648790933228239312660848030731312762429926937108176810360150372363774404434483715622150149350024902334523510096543995537313893691138911613334061056 : Int) = (1080930881675321376744538150918401102923652766524511228570391285907380285447568227847051667548240391789227390362356051422669 : Int) * 58655234874443791757587415112908149405183820498939421633808588001070931822509173018677800823929967339708036176948403286788025247060929421264364056013 * (77158557046790284115968 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogP6) / ((1 : Rat) - (q11EdgeS005G034082F01LogY ^ 2))) = N3.frac (1080930881675321376744538150918401102923652766524511228570391285907380285447568227847051667548240391789227390362356051422669) (58648790933228239312660848030731312762429926937108176810360150372363774404434483715622150149350024902334523510096543995537313893691138911613334061056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (58648790933228239312660848030731312762429926937108176810360150372363774404434483715622150149350024902334523510096543995537313893691138911613334061056 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (29324395466614119656330424015365656381214963468554088405180075186181887202217241857811075074675012451167261755048271997768656946845569455806667030528 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1080930881675321376744538150918401102923652766524511228570391285907380285447568227847051667548240391789227390362356051422669 : Int) * (29324395466614119656330424015365656381214963468554088405180075186181887202217241857811075074675012451167261755048271997768656946845569455806667030528 : Int) = (1080930881675321376744538150918401102923652766524511228570391285907380285447568227847051667548240391789227390362356051422669 : Int) * 1 * 58648790933228239312660848030731312762429926937108176810360150372363774404434483715622150149350024902334523510096543995537313893691138911613334061056 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogP6) / ((1 : Rat) - (q11EdgeS005G034082F01LogY ^ 2)))) = N3.frac (1080930881675321376744538150918401102923652766524511228570391285907380285447568227847051667548240391789227390362356051422669) (29324395466614119656330424015365656381214963468554088405180075186181887202217241857811075074675012451167261755048271997768656946845569455806667030528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G034082F01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G034082F01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G034082F01LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G034082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1122804781289 : Int) * 137438953472 - (140350597661 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge70 : (q11EdgeS005G034082F01LogUp - q11EdgeS005G034082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1122804781288 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (140350597661 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 137438953472 * (1122804781288 : Int) = (1 : Int) * 1099511627776 * (140350597661 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G034082F01LogUp - q11EdgeS005G034082F01LogDown) / q11EdgeS005G034082F01LogDown) = N3.frac (1) (1122804781288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (292641352735511890104406901679585894287263061447784914580919752804946260939456685058732173014539549764004752558386124065191491045 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (29324395466614119656330424015365656381214963468554088405180075186181887202217241857811075074675012451167261755048271997768656946845569455806667030528 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (11289892254646436067687213245915777706767760935393324035994328946680026572853638115257263903749879793699395775693584719140932924535544240485566806753280 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((6134850614935369323459667060360050502888621776145306691522458715821918915029492951362251331075145155175402192516417429178762104 : Int) * 29324395466614119656330424015365656381214963468554088405180075186181887202217241857811075074675012451167261755048271997768656946845569455806667030528 - (1080930881675321376744538150918401102923652766524511228570391285907380285447568227847051667548240391789227390362356051422669 : Int) * 292641352735511890104406901679585894287263061447784914580919752804946260939456685058732173014539549764004752558386124065191491045) * (11289892254646436067687213245915777706767760935393324035994328946680026572853638115257263903749879793699395775693584719140932924535544240485566806753280 : Int) = (236678110573013574271030127081712550627606434806054224732439405945858635337547330591565242301322914677650651176711263628714094460700705513720312110771 : Int) * 292641352735511890104406901679585894287263061447784914580919752804946260939456685058732173014539549764004752558386124065191491045 * 29324395466614119656330424015365656381214963468554088405180075186181887202217241857811075074675012451167261755048271997768656946845569455806667030528 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogP6) / ((1 : Rat) - (q11EdgeS005G034082F01LogY ^ 2))))) = N3.frac (236678110573013574271030127081712550627606434806054224732439405945858635337547330591565242301322914677650651176711263628714094460700705513720312110771) (11289892254646436067687213245915777706767760935393324035994328946680026572853638115257263903749879793699395775693584719140932924535544240485566806753280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G034082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11289892254646436067687213245915777706767760935393324035994328946680026572853638115257263903749879793699395775693584719140932924535544240485566806753280 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1076688027825015646713944744674279947926307767428715137099678892772677094731677829290129080176341990823688104218824836649030010655931877182537728000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((236678110573013574271030127081712550627606434806054224732439405945858635337547330591565242301322914677650651176711263628714094460700705513720312110771 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 11289892254646436067687213245915777706767760935393324035994328946680026572853638115257263903749879793699395775693584719140932924535544240485566806753280) * (1076688027825015646713944744674279947926307767428715137099678892772677094731677829290129080176341990823688104218824836649030010655931877182537728000000000000000000000 : Int) = (768874654360461696953897620239668441976482191240917545608256071592376440424169379916473882561036764541761431547374377298262672139448045199454384390506262939499856451 : Int) * 11289892254646436067687213245915777706767760935393324035994328946680026572853638115257263903749879793699395775693584719140932924535544240485566806753280 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogP6) / ((1 : Rat) - (q11EdgeS005G034082F01LogY ^ 2))))) + ((q11EdgeS005G034082F01LogK : Rat) * L2.lo)) = N3.frac (768874654360461696953897620239668441976482191240917545608256071592376440424169379916473882561036764541761431547374377298262672139448045199454384390506262939499856451) (1076688027825015646713944744674279947926307767428715137099678892772677094731677829290129080176341990823688104218824836649030010655931877182537728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (292641352735511890104406901679585894287263061447784914580919752804946260939456685058732173014539549764004752558386124065191491045 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (29324395466614119656330424015365656381214963468554088405180075186181887202217241857811075074675012451167261755048271997768656946845569455806667030528 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (11289892254646436067687213245915777706767760935393324035994328946680026572853638115257263903749879793699395775693584719140932924535544240485566806753280 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((6134850614935369323459667060360050502888621776145306691522458715821918915029492951362251331075145155175402192516417429178762104 : Int) * 29324395466614119656330424015365656381214963468554088405180075186181887202217241857811075074675012451167261755048271997768656946845569455806667030528 + (1080930881675321376744538150918401102923652766524511228570391285907380285447568227847051667548240391789227390362356051422669 : Int) * 292641352735511890104406901679585894287263061447784914580919752804946260939456685058732173014539549764004752558386124065191491045) * (11289892254646436067687213245915777706767760935393324035994328946680026572853638115257263903749879793699395775693584719140932924535544240485566806753280 : Int) = (236678110573013574271030959398491440625066528100430431901288657158488859211193329792855390984142709305186093406495275773815772165791284527879907565901 : Int) * 292641352735511890104406901679585894287263061447784914580919752804946260939456685058732173014539549764004752558386124065191491045 * 29324395466614119656330424015365656381214963468554088405180075186181887202217241857811075074675012451167261755048271997768656946845569455806667030528 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogP6) / ((1 : Rat) - (q11EdgeS005G034082F01LogY ^ 2))))) = N3.frac (236678110573013574271030959398491440625066528100430431901288657158488859211193329792855390984142709305186093406495275773815772165791284527879907565901) (11289892254646436067687213245915777706767760935393324035994328946680026572853638115257263903749879793699395775693584719140932924535544240485566806753280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (11289892254646436067687213245915777706767760935393324035994328946680026572853638115257263903749879793699395775693584719140932924535544240485566806753280 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1122804781288 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (11289892254646436067687213245915777706767760935393324035994328946680026572853638115257263903749879793699395775693584719140932924535544240485566806753280 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((236678110573013574271030959398491440625066528100430431901288657158488859211193329792855390984142709305186093406495275773815772165791284527879907565901 : Int) * 1122804781288 + (1 : Int) * 11289892254646436067687213245915777706767760935393324035994328946680026572853638115257263903749879793699395775693584719140932924535544240485566806753280) * (11289892254646436067687213245915777706767760935393324035994328946680026572853638115257263903749879793699395775693584719140932924535544240485566806753280 : Int) = (236678110583068654586680749045032029970590599194724096527425254116626490282374517455034980570829321483749782196374995215630498032992852736005922480461 : Int) * 11289892254646436067687213245915777706767760935393324035994328946680026572853638115257263903749879793699395775693584719140932924535544240485566806753280 * 1122804781288 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogP6) / ((1 : Rat) - (q11EdgeS005G034082F01LogY ^ 2))))) + ((q11EdgeS005G034082F01LogUp - q11EdgeS005G034082F01LogDown) / q11EdgeS005G034082F01LogDown)) = N3.frac (236678110583068654586680749045032029970590599194724096527425254116626490282374517455034980570829321483749782196374995215630498032992852736005922480461) (11289892254646436067687213245915777706767760935393324035994328946680026572853638115257263903749879793699395775693584719140932924535544240485566806753280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G034082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (11289892254646436067687213245915777706767760935393324035994328946680026572853638115257263903749879793699395775693584719140932924535544240485566806753280 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1076688027825015646713944744674279947926307767428715137099678892772677094731677829290129080176341990823688104218824836649030010655931877182537728000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((236678110583068654586680749045032029970590599194724096527425254116626490282374517455034980570829321483749782196374995215630498032992852736005922480461 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 11289892254646436067687213245915777706767760935393324035994328946680026572853638115257263903749879793699395775693584719140932924535544240485566806753280) * (1076688027825015646713944744674279947926307767428715137099678892772677094731677829290129080176341990823688104218824836649030010655931877182537728000000000000000000000 : Int) = (768874654361420624139618113004901092295645645071120187047861174999870144169136031433402532925183955105092691744385715663876208911983915936666235824663209526155050429 : Int) * 11289892254646436067687213245915777706767760935393324035994328946680026572853638115257263903749879793699395775693584719140932924535544240485566806753280 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogP6) / ((1 : Rat) - (q11EdgeS005G034082F01LogY ^ 2))))) + ((q11EdgeS005G034082F01LogUp - q11EdgeS005G034082F01LogDown) / q11EdgeS005G034082F01LogDown)) + ((q11EdgeS005G034082F01LogK : Rat) * L2.hi)) = N3.frac (768874654361420624139618113004901092295645645071120187047861174999870144169136031433402532925183955105092691744385715663876208911983915936666235824663209526155050429) (1076688027825015646713944744674279947926307767428715137099678892772677094731677829290129080176341990823688104218824836649030010655931877182537728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1076688027825015646713944744674279947926307767428715137099678892772677094731677829290129080176341990823688104218824836649030010655931877182537728000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (785173235815 : Int) * 1076688027825015646713944744674279947926307767428715137099678892772677094731677829290129080176341990823688104218824836649030010655931877182537728000000000000000000000 ≤ (768874654360461696953897620239668441976482191240917545608256071592376440424169379916473882561036764541761431547374377298262672139448045199454384390506262939499856451 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (768874654360461696953897620239668441976482191240917545608256071592376440424169379916473882561036764541761431547374377298262672139448045199454384390506262939499856451 : Int) * 1099511627776 < ((785173235815 : Int)+1) * 1076688027825015646713944744674279947926307767428715137099678892772677094731677829290129080176341990823688104218824836649030010655931877182537728000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogP6) / ((1 : Rat) - (q11EdgeS005G034082F01LogY ^ 2))))) + ((q11EdgeS005G034082F01LogK : Rat) * L2.lo))) = N3.frac (785173235815) 1099511627776 := root129_rdn_cert (785173235815 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1076688027825015646713944744674279947926307767428715137099678892772677094731677829290129080176341990823688104218824836649030010655931877182537728000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((785173235817 : Int)-1) * 1076688027825015646713944744674279947926307767428715137099678892772677094731677829290129080176341990823688104218824836649030010655931877182537728000000000000000000000 < (768874654361420624139618113004901092295645645071120187047861174999870144169136031433402532925183955105092691744385715663876208911983915936666235824663209526155050429 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (768874654361420624139618113004901092295645645071120187047861174999870144169136031433402532925183955105092691744385715663876208911983915936666235824663209526155050429 : Int) * 1099511627776 ≤ (785173235817 : Int) * 1076688027825015646713944744674279947926307767428715137099678892772677094731677829290129080176341990823688104218824836649030010655931877182537728000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogP6) / ((1 : Rat) - (q11EdgeS005G034082F01LogY ^ 2))))) + ((q11EdgeS005G034082F01LogUp - q11EdgeS005G034082F01LogDown) / q11EdgeS005G034082F01LogDown)) + ((q11EdgeS005G034082F01LogK : Rat) * L2.hi))) = N3.frac (785173235817) 1099511627776 := root129_rup_cert (785173235817 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G034082F01LogPositive.lo = N3.frac (785173235815) (1099511627776) := by simp only [q11EdgeS005G034082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G034082F01LogPositive.hi = N3.frac (785173235817) (1099511627776) := by simp only [q11EdgeS005G034082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (785173235815 : Int) * 1099511627776 = (785173235815 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogP6) / ((1 : Rat) - (q11EdgeS005G034082F01LogY ^ 2))))) + ((q11EdgeS005G034082F01LogK : Rat) * L2.lo))) = q11EdgeS005G034082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (785173235817 : Int) * 1099511627776 = (785173235817 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082F01LogY * q11EdgeS005G034082F01LogP6) / ((1 : Rat) - (q11EdgeS005G034082F01LogY ^ 2))))) + ((q11EdgeS005G034082F01LogUp - q11EdgeS005G034082F01LogDown) / q11EdgeS005G034082F01LogDown)) + ((q11EdgeS005G034082F01LogK : Rat) * L2.hi))) = q11EdgeS005G034082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G034082F01LogValue : QI := ⟨((785173235815 : Rat) / 1099511627776), ((785173235817 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082F01LogValue_exact : logI q11EdgeS005G034082F01LogArgument = q11EdgeS005G034082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G034082F01LogArgument q11EdgeS005G034082F01LogK q11EdgeS005G034082F01LogPositive q11EdgeS005G034082F01LogValue q11EdgeS005G034082F01LogK_exact q11EdgeS005G034082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F01LogArgument = N3.frac (155647872808118339516253039392233641696504693161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (76209439451589562229298702971681882604025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 76209439451589562229298702971681882604025000000 < (155647872808118339516253039392233641696504693161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G034082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082F01LogPositive.lo = N3.frac (785173235815) (1099511627776) := by simp only [q11EdgeS005G034082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G034082F01LogPositive.hi = N3.frac (785173235817) (1099511627776) := by simp only [q11EdgeS005G034082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G034082F01LogValue.lo = N3.frac (785173235815) (1099511627776) := by simp only [q11EdgeS005G034082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G034082F01LogValue.hi = N3.frac (785173235817) (1099511627776) := by simp only [q11EdgeS005G034082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (785173235815 : Int) * 1099511627776 = (785173235815 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082F01LogPositive.lo = q11EdgeS005G034082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (785173235817 : Int) * 1099511627776 = (785173235817 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G034082F01LogPositive.hi = q11EdgeS005G034082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G034082F01AtanMagnitude : Rat := ((385409560180022187401869 : Rat) / 84305063489450000000000)
def q11EdgeS005G034082F01AtanReduced : Rat := ((84305063489450000000000 : Rat) / 385409560180022187401869)
def q11EdgeS005G034082F01AtanRatio : Rat := ((-48189306222222187401869 : Rat) / 1625943304209538749607476)
def q11EdgeS005G034082F01AtanDown : Rat := ((-32587054167 : Rat) / 1099511627776)
def q11EdgeS005G034082F01AtanUp : Rat := ((-16293527083 : Rat) / 549755813888)
def q11EdgeS005G034082F01AtanIndex : Nat := 1
theorem q11EdgeS005G034082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G034082F01AtanArgument = q11EdgeS005G034082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G034082F01AtanArgument = N3.frac (385409560180022187401869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 84305063489450000000000 ≤ (385409560180022187401869 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G034082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G034082F01AtanMagnitude = N3.frac (385409560180022187401869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (385409560180022187401869 : Int) * 84305063489450000000000 = (385409560180022187401869 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G034082F01AtanArgument = q11EdgeS005G034082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G034082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G034082F01AtanMagnitude = q11EdgeS005G034082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G034082F01AtanMagnitude = N3.frac (385409560180022187401869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 84305063489450000000000 < (385409560180022187401869 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G034082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (385409560180022187401869 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (385409560180022187401869 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 84305063489450000000000 * (385409560180022187401869 : Int) = (84305063489450000000000 : Int) * 1 * (385409560180022187401869 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G034082F01AtanMagnitude) = N3.frac (84305063489450000000000) (385409560180022187401869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G034082F01AtanReduced = N3.frac (84305063489450000000000) (385409560180022187401869) := by simp only [q11EdgeS005G034082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (385409560180022187401869 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (385409560180022187401869 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (84305063489450000000000 : Int) * 385409560180022187401869 = (84305063489450000000000 : Int) * 385409560180022187401869 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G034082F01AtanMagnitude) = q11EdgeS005G034082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G034082F01AtanIndex_exact : atIdx q11EdgeS005G034082F01AtanReduced = q11EdgeS005G034082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G034082F01AtanReduced = N3.frac (84305063489450000000000) (385409560180022187401869) := by simp only [q11EdgeS005G034082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (385409560180022187401869 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 385409560180022187401869 ≤ (84305063489450000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (385409560180022187401869 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (84305063489450000000000 : Int) * 8 < (3 : Int) * 385409560180022187401869 := by decide +kernel
  have hBridge25 : q11EdgeS005G034082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G034082F01AtanIndex]
theorem q11EdgeS005G034082F01AtanRatio_exact : (q11EdgeS005G034082F01AtanReduced - (q11EdgeS005G034082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G034082F01AtanReduced * ((q11EdgeS005G034082F01AtanIndex : Rat) / 4)) = q11EdgeS005G034082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G034082F01AtanReduced = N3.frac (84305063489450000000000) (385409560180022187401869) := by simp only [q11EdgeS005G034082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G034082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G034082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G034082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G034082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (385409560180022187401869 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1541638240720088749607476 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((84305063489450000000000 : Int) * 4 - (1 : Int) * 385409560180022187401869) * (1541638240720088749607476 : Int) = (-48189306222222187401869 : Int) * 385409560180022187401869 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082F01AtanReduced - ((q11EdgeS005G034082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-48189306222222187401869) (1541638240720088749607476) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (385409560180022187401869 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (385409560180022187401869 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84305063489450000000000 : Int) * (1 : Int) * (385409560180022187401869 : Int) = (21076265872362500000000 : Int) * 385409560180022187401869 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082F01AtanReduced * ((q11EdgeS005G034082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (21076265872362500000000) (385409560180022187401869) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (385409560180022187401869 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (385409560180022187401869 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 385409560180022187401869 + (21076265872362500000000 : Int) * 1) * (385409560180022187401869 : Int) = (406485826052384687401869 : Int) * 1 * 385409560180022187401869 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G034082F01AtanReduced * ((q11EdgeS005G034082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (406485826052384687401869) (385409560180022187401869) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1541638240720088749607476 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (385409560180022187401869 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1625943304209538749607476 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (406485826052384687401869 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-48189306222222187401869 : Int) * 385409560180022187401869 * (1625943304209538749607476 : Int) = (-48189306222222187401869 : Int) * 1541638240720088749607476 * (406485826052384687401869 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G034082F01AtanReduced - ((q11EdgeS005G034082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082F01AtanReduced * ((q11EdgeS005G034082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-48189306222222187401869) (1625943304209538749607476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G034082F01AtanRatio = N3.frac (-48189306222222187401869) (1625943304209538749607476) := by simp only [q11EdgeS005G034082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1625943304209538749607476 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1625943304209538749607476 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-48189306222222187401869 : Int) * 1625943304209538749607476 = (-48189306222222187401869 : Int) * 1625943304209538749607476 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G034082F01AtanReduced - ((q11EdgeS005G034082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082F01AtanReduced * ((q11EdgeS005G034082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G034082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G034082F01AtanDown_exact : rdn q11EdgeS005G034082F01AtanRatio = q11EdgeS005G034082F01AtanDown := by
  have hBridge1 : q11EdgeS005G034082F01AtanRatio = N3.frac (-48189306222222187401869) (1625943304209538749607476) := by simp only [q11EdgeS005G034082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1625943304209538749607476 : Nat) := by decide +kernel
  have hInt3 : (-32587054167 : Int) * 1625943304209538749607476 ≤ (-48189306222222187401869 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-48189306222222187401869 : Int) * 1099511627776 < ((-32587054167 : Int)+1) * 1625943304209538749607476 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G034082F01AtanRatio) = N3.frac (-32587054167) 1099511627776 := root129_rdn_cert (-32587054167 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082F01AtanDown = N3.frac (-32587054167) (1099511627776) := by simp only [q11EdgeS005G034082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-32587054167 : Int) * 1099511627776 = (-32587054167 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G034082F01AtanRatio) = q11EdgeS005G034082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G034082F01AtanUp_exact : rup q11EdgeS005G034082F01AtanRatio = q11EdgeS005G034082F01AtanUp := by
  have hBridge1 : q11EdgeS005G034082F01AtanRatio = N3.frac (-48189306222222187401869) (1625943304209538749607476) := by simp only [q11EdgeS005G034082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1625943304209538749607476 : Nat) := by decide +kernel
  have hInt3 : ((-32587054166 : Int)-1) * 1625943304209538749607476 < (-48189306222222187401869 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-48189306222222187401869 : Int) * 1099511627776 ≤ (-32587054166 : Int) * 1625943304209538749607476 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G034082F01AtanRatio) = N3.frac (-32587054166) 1099511627776 := root129_rup_cert (-32587054166 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082F01AtanUp = N3.frac (-16293527083) (549755813888) := by simp only [q11EdgeS005G034082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-32587054166 : Int) * 549755813888 = (-16293527083 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G034082F01AtanRatio) = q11EdgeS005G034082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G034082F01AtanH0 : Rat := ((993875265708669692970065126798997664208286865692256301845631903591968410867154294902938037943174288306046203683981695136877 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G034082F01AtanH1 : Rat := ((821921868365746262696915523543102185013439732961118755279424396970009400897323518240213832593372841 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G034082F01AtanH2 : Rat := ((135961922696961451071237581118987464521131056632343552620439589632875351757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G034082F01AtanH3 : Rat := ((16065542472091328858921250150069989311794328642791 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G034082F01AtanH4 : Rat := ((13288626770867373993192935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G034082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082F01AtanP1 : Rat := ((1061916099282992063889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G034082F01AtanP2 : Rat := ((1127665801916405458146015806246155857804321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G034082F01AtanP3 : Rat := ((1197486469665896480878092709410143282797579245436191007692264369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G034082F01AtanP4 : Rat := ((1271630160811769791841796741938273424741319538347060248786467348526833099763126271041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G034082F01AtanP5 : Rat := ((1350364540099838494350306522386054988571820046982737459603370150118400204737454856387281929519809002538449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G034082F01AtanP6 : Rat := ((1433973845032892012655884639338219194393484607670488947043930737914966415657621211936920164998871526726435843927889122586968161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G034082F01AtanH6_exact : hsum (-q11EdgeS005G034082F01AtanDown ^ 2) 6 0 = q11EdgeS005G034082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G034082F01AtanDown = N3.frac (-32587054167) (1099511627776) := by simp only [q11EdgeS005G034082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32587054167 : Int) * (-32587054167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061916099282992063889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F01AtanDown ^ 2) = (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) := pow_two q11EdgeS005G034082F01AtanDown
  have hBridge8 : (q11EdgeS005G034082F01AtanDown ^ 2) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F01AtanDown ^ 2)) = N3.frac (-1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G034082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G034082F01AtanH5_exact : hsum (-q11EdgeS005G034082F01AtanDown ^ 2) 5 1 = q11EdgeS005G034082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G034082F01AtanDown = N3.frac (-32587054167) (1099511627776) := by simp only [q11EdgeS005G034082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32587054167 : Int) * (-32587054167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061916099282992063889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F01AtanDown ^ 2) = (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) := pow_two q11EdgeS005G034082F01AtanDown
  have hBridge8 : (q11EdgeS005G034082F01AtanDown ^ 2) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F01AtanDown ^ 2)) = N3.frac (-1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1061916099282992063889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F01AtanDown ^ 2)) * q11EdgeS005G034082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082F01AtanDown ^ 2)) * q11EdgeS005G034082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082F01AtanDown ^ 2)) * q11EdgeS005G034082F01AtanH6)) = q11EdgeS005G034082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F01AtanDown ^ 2) 5 0 q11EdgeS005G034082F01AtanH6 q11EdgeS005G034082F01AtanH5 q11EdgeS005G034082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0c8c70dfdc0e38d8 : q11EdgeS005G034082F01AtanH4 = N3.frac (13288626770867373993192935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G034082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F01AtanH4_exact : hsum (-q11EdgeS005G034082F01AtanDown ^ 2) 4 2 = q11EdgeS005G034082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G034082F01AtanDown = N3.frac (-32587054167) (1099511627776) := by simp only [q11EdgeS005G034082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32587054167 : Int) * (-32587054167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061916099282992063889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F01AtanDown ^ 2) = (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) := pow_two q11EdgeS005G034082F01AtanDown
  have hBridge8 : (q11EdgeS005G034082F01AtanDown ^ 2) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F01AtanDown ^ 2)) = N3.frac (-1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F01AtanH4 = N3.frac (13288626770867373993192935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0c8c70dfdc0e38d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1061916099282992063889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1061916099282992063889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F01AtanDown ^ 2)) * q11EdgeS005G034082F01AtanH5) = N3.frac (-1061916099282992063889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1061916099282992063889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288626770867373993192935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082F01AtanDown ^ 2)) * q11EdgeS005G034082F01AtanH5)) = N3.frac (13288626770867373993192935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288626770867373993192935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288626770867373993192935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082F01AtanDown ^ 2)) * q11EdgeS005G034082F01AtanH5)) = q11EdgeS005G034082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F01AtanDown ^ 2) 4 1 q11EdgeS005G034082F01AtanH5 q11EdgeS005G034082F01AtanH4 q11EdgeS005G034082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7588e652e3da945a : q11EdgeS005G034082F01AtanH3 = N3.frac (16065542472091328858921250150069989311794328642791) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G034082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F01AtanH3_exact : hsum (-q11EdgeS005G034082F01AtanDown ^ 2) 3 3 = q11EdgeS005G034082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G034082F01AtanDown = N3.frac (-32587054167) (1099511627776) := by simp only [q11EdgeS005G034082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32587054167 : Int) * (-32587054167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061916099282992063889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F01AtanDown ^ 2) = (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) := pow_two q11EdgeS005G034082F01AtanDown
  have hBridge8 : (q11EdgeS005G034082F01AtanDown ^ 2) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F01AtanDown ^ 2)) = N3.frac (-1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F01AtanH3 = N3.frac (16065542472091328858921250150069989311794328642791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7588e652e3da945a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F01AtanH4 = N3.frac (13288626770867373993192935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0c8c70dfdc0e38d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1061916099282992063889 : Int) * (13288626770867373993192935 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1567934078371891617040429972731986345847047135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F01AtanDown ^ 2)) * q11EdgeS005G034082F01AtanH4) = N3.frac (-1567934078371891617040429972731986345847047135) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1567934078371891617040429972731986345847047135 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16065542472091328858921250150069989311794328642791 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082F01AtanDown ^ 2)) * q11EdgeS005G034082F01AtanH4)) = N3.frac (16065542472091328858921250150069989311794328642791) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16065542472091328858921250150069989311794328642791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16065542472091328858921250150069989311794328642791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082F01AtanDown ^ 2)) * q11EdgeS005G034082F01AtanH4)) = q11EdgeS005G034082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F01AtanDown ^ 2) 3 2 q11EdgeS005G034082F01AtanH4 q11EdgeS005G034082F01AtanH3 q11EdgeS005G034082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_096202a00228c712 : q11EdgeS005G034082F01AtanH2 = N3.frac (135961922696961451071237581118987464521131056632343552620439589632875351757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G034082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F01AtanH2_exact : hsum (-q11EdgeS005G034082F01AtanDown ^ 2) 2 4 = q11EdgeS005G034082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G034082F01AtanDown = N3.frac (-32587054167) (1099511627776) := by simp only [q11EdgeS005G034082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32587054167 : Int) * (-32587054167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061916099282992063889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F01AtanDown ^ 2) = (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) := pow_two q11EdgeS005G034082F01AtanDown
  have hBridge8 : (q11EdgeS005G034082F01AtanDown ^ 2) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F01AtanDown ^ 2)) = N3.frac (-1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F01AtanH2 = N3.frac (135961922696961451071237581118987464521131056632343552620439589632875351757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_096202a00228c712
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F01AtanH3 = N3.frac (16065542472091328858921250150069989311794328642791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7588e652e3da945a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1061916099282992063889 : Int) * (16065542472091328858921250150069989311794328642791 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-17060258194828461335265287643452239517040685415821430984817573331274199 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F01AtanDown ^ 2)) * q11EdgeS005G034082F01AtanH3) = N3.frac (-17060258194828461335265287643452239517040685415821430984817573331274199) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-17060258194828461335265287643452239517040685415821430984817573331274199 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135961922696961451071237581118987464521131056632343552620439589632875351757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082F01AtanDown ^ 2)) * q11EdgeS005G034082F01AtanH3)) = N3.frac (135961922696961451071237581118987464521131056632343552620439589632875351757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135961922696961451071237581118987464521131056632343552620439589632875351757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135961922696961451071237581118987464521131056632343552620439589632875351757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082F01AtanDown ^ 2)) * q11EdgeS005G034082F01AtanH3)) = q11EdgeS005G034082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F01AtanDown ^ 2) 2 3 q11EdgeS005G034082F01AtanH3 q11EdgeS005G034082F01AtanH2 q11EdgeS005G034082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_37da7c86a98ceccc : q11EdgeS005G034082F01AtanH1 = N3.frac (821921868365746262696915523543102185013439732961118755279424396970009400897323518240213832593372841) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G034082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F01AtanH1_exact : hsum (-q11EdgeS005G034082F01AtanDown ^ 2) 1 5 = q11EdgeS005G034082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G034082F01AtanDown = N3.frac (-32587054167) (1099511627776) := by simp only [q11EdgeS005G034082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32587054167 : Int) * (-32587054167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061916099282992063889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F01AtanDown ^ 2) = (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) := pow_two q11EdgeS005G034082F01AtanDown
  have hBridge8 : (q11EdgeS005G034082F01AtanDown ^ 2) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F01AtanDown ^ 2)) = N3.frac (-1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F01AtanH1 = N3.frac (821921868365746262696915523543102185013439732961118755279424396970009400897323518240213832593372841) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_37da7c86a98ceccc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F01AtanH2 = N3.frac (135961922696961451071237581118987464521131056632343552620439589632875351757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_096202a00228c712
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1061916099282992063889 : Int) * (135961922696961451071237581118987464521131056632343552620439589632875351757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-144380154601373008389277777391793036200502715397520383395540680515064509407697839542190292402973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F01AtanDown ^ 2)) * q11EdgeS005G034082F01AtanH2) = N3.frac (-144380154601373008389277777391793036200502715397520383395540680515064509407697839542190292402973) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-144380154601373008389277777391793036200502715397520383395540680515064509407697839542190292402973 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821921868365746262696915523543102185013439732961118755279424396970009400897323518240213832593372841 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082F01AtanDown ^ 2)) * q11EdgeS005G034082F01AtanH2)) = N3.frac (821921868365746262696915523543102185013439732961118755279424396970009400897323518240213832593372841) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821921868365746262696915523543102185013439732961118755279424396970009400897323518240213832593372841 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821921868365746262696915523543102185013439732961118755279424396970009400897323518240213832593372841 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082F01AtanDown ^ 2)) * q11EdgeS005G034082F01AtanH2)) = q11EdgeS005G034082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F01AtanDown ^ 2) 1 4 q11EdgeS005G034082F01AtanH2 q11EdgeS005G034082F01AtanH1 q11EdgeS005G034082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0c8dc67cfa9d7331 : q11EdgeS005G034082F01AtanH0 = N3.frac (993875265708669692970065126798997664208286865692256301845631903591968410867154294902938037943174288306046203683981695136877) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G034082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F01AtanH0_exact : hsum (-q11EdgeS005G034082F01AtanDown ^ 2) 0 6 = q11EdgeS005G034082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G034082F01AtanDown = N3.frac (-32587054167) (1099511627776) := by simp only [q11EdgeS005G034082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32587054167 : Int) * (-32587054167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061916099282992063889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F01AtanDown ^ 2) = (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) := pow_two q11EdgeS005G034082F01AtanDown
  have hBridge8 : (q11EdgeS005G034082F01AtanDown ^ 2) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F01AtanDown ^ 2)) = N3.frac (-1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F01AtanH0 = N3.frac (993875265708669692970065126798997664208286865692256301845631903591968410867154294902938037943174288306046203683981695136877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0c8dc67cfa9d7331
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F01AtanH1 = N3.frac (821921868365746262696915523543102185013439732961118755279424396970009400897323518240213832593372841) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_37da7c86a98ceccc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1061916099282992063889 : Int) * (821921868365746262696915523543102185013439732961118755279424396970009400897323518240213832593372841 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-290937354790114047463754422161907408649864546994750594171948676180923609329565029475423069678776796776517525526089812883 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F01AtanDown ^ 2)) * q11EdgeS005G034082F01AtanH1) = N3.frac (-290937354790114047463754422161907408649864546994750594171948676180923609329565029475423069678776796776517525526089812883) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-290937354790114047463754422161907408649864546994750594171948676180923609329565029475423069678776796776517525526089812883 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993875265708669692970065126798997664208286865692256301845631903591968410867154294902938037943174288306046203683981695136877 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082F01AtanDown ^ 2)) * q11EdgeS005G034082F01AtanH1)) = N3.frac (993875265708669692970065126798997664208286865692256301845631903591968410867154294902938037943174288306046203683981695136877) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993875265708669692970065126798997664208286865692256301845631903591968410867154294902938037943174288306046203683981695136877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993875265708669692970065126798997664208286865692256301845631903591968410867154294902938037943174288306046203683981695136877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082F01AtanDown ^ 2)) * q11EdgeS005G034082F01AtanH1)) = q11EdgeS005G034082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F01AtanDown ^ 2) 0 5 q11EdgeS005G034082F01AtanH1 q11EdgeS005G034082F01AtanH0 q11EdgeS005G034082F01AtanH1_exact hBridge33
theorem q11EdgeS005G034082F01AtanP0_exact : (q11EdgeS005G034082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G034082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G034082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5f91820eca68003b : q11EdgeS005G034082F01AtanP1 = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G034082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F01AtanP1_exact : (q11EdgeS005G034082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G034082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G034082F01AtanP1 = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f91820eca68003b
  have hBridge2 : q11EdgeS005G034082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F01AtanDown = N3.frac (-32587054167) (1099511627776) := by simp only [q11EdgeS005G034082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32587054167 : Int) * (-32587054167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061916099282992063889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F01AtanDown ^ 2) = (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) := pow_two q11EdgeS005G034082F01AtanDown
  have hBridge10 : (q11EdgeS005G034082F01AtanDown ^ 2) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1061916099282992063889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061916099282992063889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F01AtanP0 * (q11EdgeS005G034082F01AtanDown ^ 2)) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1061916099282992063889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1061916099282992063889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F01AtanP0 * (q11EdgeS005G034082F01AtanDown ^ 2)) = q11EdgeS005G034082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F01AtanDown ^ 2) 0 q11EdgeS005G034082F01AtanP0 q11EdgeS005G034082F01AtanP1 q11EdgeS005G034082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8fd844b14aaccca8 : q11EdgeS005G034082F01AtanP2 = N3.frac (1127665801916405458146015806246155857804321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G034082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F01AtanP2_exact : (q11EdgeS005G034082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G034082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G034082F01AtanP2 = N3.frac (1127665801916405458146015806246155857804321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8fd844b14aaccca8
  have hBridge2 : q11EdgeS005G034082F01AtanP1 = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f91820eca68003b
  have hBridge3 : q11EdgeS005G034082F01AtanDown = N3.frac (-32587054167) (1099511627776) := by simp only [q11EdgeS005G034082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32587054167 : Int) * (-32587054167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061916099282992063889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F01AtanDown ^ 2) = (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) := pow_two q11EdgeS005G034082F01AtanDown
  have hBridge10 : (q11EdgeS005G034082F01AtanDown ^ 2) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1061916099282992063889 : Int) * (1061916099282992063889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1127665801916405458146015806246155857804321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F01AtanP1 * (q11EdgeS005G034082F01AtanDown ^ 2)) = N3.frac (1127665801916405458146015806246155857804321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1127665801916405458146015806246155857804321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1127665801916405458146015806246155857804321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F01AtanP1 * (q11EdgeS005G034082F01AtanDown ^ 2)) = q11EdgeS005G034082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F01AtanDown ^ 2) 1 q11EdgeS005G034082F01AtanP1 q11EdgeS005G034082F01AtanP2 q11EdgeS005G034082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_74e1a42fe1cabf8f : q11EdgeS005G034082F01AtanP3 = N3.frac (1197486469665896480878092709410143282797579245436191007692264369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G034082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F01AtanP3_exact : (q11EdgeS005G034082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G034082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G034082F01AtanP3 = N3.frac (1197486469665896480878092709410143282797579245436191007692264369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_74e1a42fe1cabf8f
  have hBridge2 : q11EdgeS005G034082F01AtanP2 = N3.frac (1127665801916405458146015806246155857804321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8fd844b14aaccca8
  have hBridge3 : q11EdgeS005G034082F01AtanDown = N3.frac (-32587054167) (1099511627776) := by simp only [q11EdgeS005G034082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32587054167 : Int) * (-32587054167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061916099282992063889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F01AtanDown ^ 2) = (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) := pow_two q11EdgeS005G034082F01AtanDown
  have hBridge10 : (q11EdgeS005G034082F01AtanDown ^ 2) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1127665801916405458146015806246155857804321 : Int) * (1061916099282992063889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1197486469665896480878092709410143282797579245436191007692264369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F01AtanP2 * (q11EdgeS005G034082F01AtanDown ^ 2)) = N3.frac (1197486469665896480878092709410143282797579245436191007692264369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1197486469665896480878092709410143282797579245436191007692264369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1197486469665896480878092709410143282797579245436191007692264369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F01AtanP2 * (q11EdgeS005G034082F01AtanDown ^ 2)) = q11EdgeS005G034082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F01AtanDown ^ 2) 2 q11EdgeS005G034082F01AtanP2 q11EdgeS005G034082F01AtanP3 q11EdgeS005G034082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3e434ee4234af72e : q11EdgeS005G034082F01AtanP4 = N3.frac (1271630160811769791841796741938273424741319538347060248786467348526833099763126271041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G034082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F01AtanP4_exact : (q11EdgeS005G034082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G034082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G034082F01AtanP4 = N3.frac (1271630160811769791841796741938273424741319538347060248786467348526833099763126271041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3e434ee4234af72e
  have hBridge2 : q11EdgeS005G034082F01AtanP3 = N3.frac (1197486469665896480878092709410143282797579245436191007692264369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_74e1a42fe1cabf8f
  have hBridge3 : q11EdgeS005G034082F01AtanDown = N3.frac (-32587054167) (1099511627776) := by simp only [q11EdgeS005G034082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32587054167 : Int) * (-32587054167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061916099282992063889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F01AtanDown ^ 2) = (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) := pow_two q11EdgeS005G034082F01AtanDown
  have hBridge10 : (q11EdgeS005G034082F01AtanDown ^ 2) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1197486469665896480878092709410143282797579245436191007692264369 : Int) * (1061916099282992063889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1271630160811769791841796741938273424741319538347060248786467348526833099763126271041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F01AtanP3 * (q11EdgeS005G034082F01AtanDown ^ 2)) = N3.frac (1271630160811769791841796741938273424741319538347060248786467348526833099763126271041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1271630160811769791841796741938273424741319538347060248786467348526833099763126271041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1271630160811769791841796741938273424741319538347060248786467348526833099763126271041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F01AtanP3 * (q11EdgeS005G034082F01AtanDown ^ 2)) = q11EdgeS005G034082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F01AtanDown ^ 2) 3 q11EdgeS005G034082F01AtanP3 q11EdgeS005G034082F01AtanP4 q11EdgeS005G034082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8eba22ea1fe663cc : q11EdgeS005G034082F01AtanP5 = N3.frac (1350364540099838494350306522386054988571820046982737459603370150118400204737454856387281929519809002538449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G034082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F01AtanP5_exact : (q11EdgeS005G034082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G034082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G034082F01AtanP5 = N3.frac (1350364540099838494350306522386054988571820046982737459603370150118400204737454856387281929519809002538449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8eba22ea1fe663cc
  have hBridge2 : q11EdgeS005G034082F01AtanP4 = N3.frac (1271630160811769791841796741938273424741319538347060248786467348526833099763126271041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3e434ee4234af72e
  have hBridge3 : q11EdgeS005G034082F01AtanDown = N3.frac (-32587054167) (1099511627776) := by simp only [q11EdgeS005G034082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32587054167 : Int) * (-32587054167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061916099282992063889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F01AtanDown ^ 2) = (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) := pow_two q11EdgeS005G034082F01AtanDown
  have hBridge10 : (q11EdgeS005G034082F01AtanDown ^ 2) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1271630160811769791841796741938273424741319538347060248786467348526833099763126271041 : Int) * (1061916099282992063889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1350364540099838494350306522386054988571820046982737459603370150118400204737454856387281929519809002538449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F01AtanP4 * (q11EdgeS005G034082F01AtanDown ^ 2)) = N3.frac (1350364540099838494350306522386054988571820046982737459603370150118400204737454856387281929519809002538449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1350364540099838494350306522386054988571820046982737459603370150118400204737454856387281929519809002538449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1350364540099838494350306522386054988571820046982737459603370150118400204737454856387281929519809002538449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F01AtanP4 * (q11EdgeS005G034082F01AtanDown ^ 2)) = q11EdgeS005G034082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F01AtanDown ^ 2) 4 q11EdgeS005G034082F01AtanP4 q11EdgeS005G034082F01AtanP5 q11EdgeS005G034082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9b3e73e5de09f910 : q11EdgeS005G034082F01AtanP6 = N3.frac (1433973845032892012655884639338219194393484607670488947043930737914966415657621211936920164998871526726435843927889122586968161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G034082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F01AtanP6_exact : (q11EdgeS005G034082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G034082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G034082F01AtanP6 = N3.frac (1433973845032892012655884639338219194393484607670488947043930737914966415657621211936920164998871526726435843927889122586968161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9b3e73e5de09f910
  have hBridge2 : q11EdgeS005G034082F01AtanP5 = N3.frac (1350364540099838494350306522386054988571820046982737459603370150118400204737454856387281929519809002538449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8eba22ea1fe663cc
  have hBridge3 : q11EdgeS005G034082F01AtanDown = N3.frac (-32587054167) (1099511627776) := by simp only [q11EdgeS005G034082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32587054167 : Int) * (-32587054167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061916099282992063889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F01AtanDown ^ 2) = (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanDown) := pow_two q11EdgeS005G034082F01AtanDown
  have hBridge10 : (q11EdgeS005G034082F01AtanDown ^ 2) = N3.frac (1061916099282992063889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1350364540099838494350306522386054988571820046982737459603370150118400204737454856387281929519809002538449 : Int) * (1061916099282992063889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1433973845032892012655884639338219194393484607670488947043930737914966415657621211936920164998871526726435843927889122586968161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F01AtanP5 * (q11EdgeS005G034082F01AtanDown ^ 2)) = N3.frac (1433973845032892012655884639338219194393484607670488947043930737914966415657621211936920164998871526726435843927889122586968161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1433973845032892012655884639338219194393484607670488947043930737914966415657621211936920164998871526726435843927889122586968161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1433973845032892012655884639338219194393484607670488947043930737914966415657621211936920164998871526726435843927889122586968161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F01AtanP5 * (q11EdgeS005G034082F01AtanDown ^ 2)) = q11EdgeS005G034082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F01AtanDown ^ 2) 5 q11EdgeS005G034082F01AtanP5 q11EdgeS005G034082F01AtanP6 q11EdgeS005G034082F01AtanP5_exact hBridge19
def q11EdgeS005G034082F01AtanSeries : QI := ⟨((-509002588015296304241111348863666879968908418687582945169912365106043163289635525461882956625574345438433057688283757802486797541258490508020439940450858061687 : Rat) / (5005 * 2 ^ 520)), ((-509002587999671952710798490556747936580722820376779499366689103567023078113095108485615935452066244085587694981569764982036725555231843112367643406768115527817 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G034082F01AtanShifted : QI := ⟨((352814113417272239277623316670762263274276608192202701021979481132339881028759337312500158624116424865000307822478877138740563413950682086604937803813513277949192700959739961 : Rat) / (477313995361328125 * 2 ^ 520)), ((352814113418762293557396186791370845295195455448882790863407931260536342587154695072880966959078637417425575395666187631076020264435626343399733038839045460275693880807174087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G034082F01AtanPositive : QI := ⟨((2220671773076848476439600327415895649919185968321331271124123438369754452322256599661408582785353290525538516381873045081171670342201273146278463847673726111222630533875716153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2220671773078338530727564857532764326969812822794322427843974035218173683516333894070449965945818201151559167361105930726777221119715436480773825267205336489665086354015563719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G034082F01AtanValue : QI := ⟨((745164727627 : Rat) / 549755813888), ((186291181907 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_a8d1fb4b4e658203 : q11EdgeS005G034082F01AtanSeries.lo = N3.frac (-509002588015296304241111348863666879968908418687582945169912365106043163289635525461882956625574345438433057688283757802486797541258490508020439940450858061687) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a81c7081bf96faea : q11EdgeS005G034082F01AtanSeries.hi = N3.frac (-509002587999671952710798490556747936580722820376779499366689103567023078113095108485615935452066244085587694981569764982036725555231843112367643406768115527817) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F01AtanSeries_exact : atser q11EdgeS005G034082F01AtanRatio = q11EdgeS005G034082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G034082F01AtanRatio q11EdgeS005G034082F01AtanDown q11EdgeS005G034082F01AtanUp q11EdgeS005G034082F01AtanH0 q11EdgeS005G034082F01AtanP6 q11EdgeS005G034082F01AtanSeries
    q11EdgeS005G034082F01AtanDown_exact q11EdgeS005G034082F01AtanUp_exact q11EdgeS005G034082F01AtanH0_exact q11EdgeS005G034082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F01AtanDown = N3.frac (-32587054167) (1099511627776) := by simp only [q11EdgeS005G034082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082F01AtanUp = N3.frac (-16293527083) (549755813888) := by simp only [q11EdgeS005G034082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082F01AtanH0 = N3.frac (993875265708669692970065126798997664208286865692256301845631903591968410867154294902938037943174288306046203683981695136877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0c8dc67cfa9d7331
  have hBridge7 : q11EdgeS005G034082F01AtanP6 = N3.frac (1433973845032892012655884639338219194393484607670488947043930737914966415657621211936920164998871526726435843927889122586968161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9b3e73e5de09f910
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-32587054167 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G034082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-32587054167 : Int) * (993875265708669692970065126798997664208286865692256301845631903591968410867154294902938037943174288306046203683981695136877 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-32387467118889936926326771396516660204861921262588210060690708914694796471080868449148733849898921800950802313054626449661891278216459 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanH0) = N3.frac (-32387467118889936926326771396516660204861921262588210060690708914694796471080868449148733849898921800950802313054626449661891278216459) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G034082F01AtanDown) = N3.frac (32587054167) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-32587054167) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (32587054167 : Int) * (1433973845032892012655884639338219194393484607670488947043930737914966415657621211936920164998871526726435843927889122586968161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (46728983362148115913078962273417807921019585622038967004695365485031291227020739359756604403972803935308353036928480879711634630811376887 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G034082F01AtanDown) * q11EdgeS005G034082F01AtanP6) = N3.frac (46728983362148115913078962273417807921019585622038967004695365485031291227020739359756604403972803935308353036928480879711634630811376887) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (46728983362148115913078962273417807921019585622038967004695365485031291227020739359756604403972803935308353036928480879711634630811376887 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (46728983362148115913078962273417807921019585622038967004695365485031291227020739359756604403972803935308353036928480879711634630811376887 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G034082F01AtanDown) * q11EdgeS005G034082F01AtanP6) / (13 : Rat)) = N3.frac (46728983362148115913078962273417807921019585622038967004695365485031291227020739359756604403972803935308353036928480879711634630811376887) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-32387467118889936926326771396516660204861921262588210060690708914694796471080868449148733849898921800950802313054626449661891278216459 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (46728983362148115913078962273417807921019585622038967004695365485031291227020739359756604403972803935308353036928480879711634630811376887 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-509002588015296304241111348863666879968908418687582945169912365106043163289635525461882956625574345438433057688283757802486797541258490508020439940450858061687 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanH0) - (((-q11EdgeS005G034082F01AtanDown) * q11EdgeS005G034082F01AtanP6) / (13 : Rat))) = N3.frac (-509002588015296304241111348863666879968908418687582945169912365106043163289635525461882956625574345438433057688283757802486797541258490508020439940450858061687) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-32387467118889936926326771396516660204861921262588210060690708914694796471080868449148733849898921800950802313054626449661891278216459 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (46728983362148115913078962273417807921019585622038967004695365485031291227020739359756604403972803935308353036928480879711634630811376887 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-509002588015296304205130031674812830715837617737051233070727284177073158696020094038408862380768376131420472297224698772299365702823560230642481274726097858697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanH0) + (((-q11EdgeS005G034082F01AtanDown) * q11EdgeS005G034082F01AtanP6) / (13 : Rat))) = N3.frac (-509002588015296304205130031674812830715837617737051233070727284177073158696020094038408862380768376131420472297224698772299365702823560230642481274726097858697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-16293527083 : Int) * 1099511627776 - (-32587054167 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G034082F01AtanUp - q11EdgeS005G034082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-509002588015296304205130031674812830715837617737051233070727284177073158696020094038408862380768376131420472297224698772299365702823560230642481274726097858697 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-509002587999671952710798490556747936580722820376779499366689103567023078113095108485615935452066244085587694981569764982036725555231843112367643406768115527817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanH0) + (((-q11EdgeS005G034082F01AtanDown) * q11EdgeS005G034082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G034082F01AtanUp - q11EdgeS005G034082F01AtanDown)) = N3.frac (-509002587999671952710798490556747936580722820376779499366689103567023078113095108485615935452066244085587694981569764982036725555231843112367643406768115527817) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G034082F01AtanSeries.lo = N3.frac (-509002588015296304241111348863666879968908418687582945169912365106043163289635525461882956625574345438433057688283757802486797541258490508020439940450858061687) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8d1fb4b4e658203
  have hBridge53 : q11EdgeS005G034082F01AtanSeries.hi = N3.frac (-509002587999671952710798490556747936580722820376779499366689103567023078113095108485615935452066244085587694981569764982036725555231843112367643406768115527817) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a81c7081bf96faea
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-509002588015296304241111348863666879968908418687582945169912365106043163289635525461882956625574345438433057688283757802486797541258490508020439940450858061687 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-509002588015296304241111348863666879968908418687582945169912365106043163289635525461882956625574345438433057688283757802486797541258490508020439940450858061687 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanH0) - (((-q11EdgeS005G034082F01AtanDown) * q11EdgeS005G034082F01AtanP6) / (13 : Rat))) = q11EdgeS005G034082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-509002587999671952710798490556747936580722820376779499366689103567023078113095108485615935452066244085587694981569764982036725555231843112367643406768115527817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-509002587999671952710798490556747936580722820376779499366689103567023078113095108485615935452066244085587694981569764982036725555231843112367643406768115527817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G034082F01AtanDown * q11EdgeS005G034082F01AtanH0) + (((-q11EdgeS005G034082F01AtanDown) * q11EdgeS005G034082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G034082F01AtanUp - q11EdgeS005G034082F01AtanDown)) = q11EdgeS005G034082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_75355fb543d6fd01 : q11EdgeS005G034082F01AtanShifted.lo = N3.frac (352814113417272239277623316670762263274276608192202701021979481132339881028759337312500158624116424865000307822478877138740563413950682086604937803813513277949192700959739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52d2b8c83a483e27 : q11EdgeS005G034082F01AtanShifted.hi = N3.frac (352814113418762293557396186791370845295195455448882790863407931260536342587154695072880966959078637417425575395666187631076020264435626343399733038839045460275693880807174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F01AtanShifted_exact : atanS q11EdgeS005G034082F01AtanReduced = q11EdgeS005G034082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G034082F01AtanReduced q11EdgeS005G034082F01AtanRatio q11EdgeS005G034082F01AtanIndex q11EdgeS005G034082F01AtanSeries q11EdgeS005G034082F01AtanShifted
    q11EdgeS005G034082F01AtanIndex_exact q11EdgeS005G034082F01AtanRatio_exact q11EdgeS005G034082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082F01AtanSeries.lo = N3.frac (-509002588015296304241111348863666879968908418687582945169912365106043163289635525461882956625574345438433057688283757802486797541258490508020439940450858061687) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8d1fb4b4e658203
  have hBridge9 : q11EdgeS005G034082F01AtanSeries.hi = N3.frac (-509002587999671952710798490556747936580722820376779499366689103567023078113095108485615935452066244085587694981569764982036725555231843112367643406768115527817) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a81c7081bf96faea
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-509002588015296304241111348863666879968908418687582945169912365106043163289635525461882956625574345438433057688283757802486797541258490508020439940450858061687 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (352814113417272239277623316670762263274276608192202701021979481132339881028759337312500158624116424865000307822478877138740563413950682086604937803813513277949192700959739961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G034082F01AtanSeries.lo) = N3.frac (352814113417272239277623316670762263274276608192202701021979481132339881028759337312500158624116424865000307822478877138740563413950682086604937803813513277949192700959739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-509002587999671952710798490556747936580722820376779499366689103567023078113095108485615935452066244085587694981569764982036725555231843112367643406768115527817 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (352814113418762293557396186791370845295195455448882790863407931260536342587154695072880966959078637417425575395666187631076020264435626343399733038839045460275693880807174087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G034082F01AtanSeries.hi) = N3.frac (352814113418762293557396186791370845295195455448882790863407931260536342587154695072880966959078637417425575395666187631076020264435626343399733038839045460275693880807174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G034082F01AtanShifted.lo = N3.frac (352814113417272239277623316670762263274276608192202701021979481132339881028759337312500158624116424865000307822478877138740563413950682086604937803813513277949192700959739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75355fb543d6fd01
  have hBridge21 : q11EdgeS005G034082F01AtanShifted.hi = N3.frac (352814113418762293557396186791370845295195455448882790863407931260536342587154695072880966959078637417425575395666187631076020264435626343399733038839045460275693880807174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52d2b8c83a483e27
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (352814113417272239277623316670762263274276608192202701021979481132339881028759337312500158624116424865000307822478877138740563413950682086604937803813513277949192700959739961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (352814113417272239277623316670762263274276608192202701021979481132339881028759337312500158624116424865000307822478877138740563413950682086604937803813513277949192700959739961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G034082F01AtanSeries.lo) = q11EdgeS005G034082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (352814113418762293557396186791370845295195455448882790863407931260536342587154695072880966959078637417425575395666187631076020264435626343399733038839045460275693880807174087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (352814113418762293557396186791370845295195455448882790863407931260536342587154695072880966959078637417425575395666187631076020264435626343399733038839045460275693880807174087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G034082F01AtanSeries.hi) = q11EdgeS005G034082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G034082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0777077d091378d0 : q11EdgeS005G034082F01AtanPositive.lo = N3.frac (2220671773076848476439600327415895649919185968321331271124123438369754452322256599661408582785353290525538516381873045081171670342201273146278463847673726111222630533875716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36161a86f007c012 : q11EdgeS005G034082F01AtanPositive.hi = N3.frac (2220671773078338530727564857532764326969812822794322427843974035218173683516333894070449965945818201151559167361105930726777221119715436480773825267205336489665086354015563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F01AtanPositive_exact : atanP q11EdgeS005G034082F01AtanMagnitude = q11EdgeS005G034082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G034082F01AtanMagnitude q11EdgeS005G034082F01AtanReduced q11EdgeS005G034082F01AtanShifted q11EdgeS005G034082F01AtanPositive
    q11EdgeS005G034082F01AtanReduced_exact q11EdgeS005G034082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F01AtanMagnitude = N3.frac (385409560180022187401869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 84305063489450000000000 < (385409560180022187401869 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G034082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G034082F01AtanShifted.lo = N3.frac (352814113417272239277623316670762263274276608192202701021979481132339881028759337312500158624116424865000307822478877138740563413950682086604937803813513277949192700959739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75355fb543d6fd01
  have hBridge24 : q11EdgeS005G034082F01AtanShifted.hi = N3.frac (352814113418762293557396186791370845295195455448882790863407931260536342587154695072880966959078637417425575395666187631076020264435626343399733038839045460275693880807174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52d2b8c83a483e27
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (352814113418762293557396186791370845295195455448882790863407931260536342587154695072880966959078637417425575395666187631076020264435626343399733038839045460275693880807174087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2220671773076848476439600327415895649919185968321331271124123438369754452322256599661408582785353290525538516381873045081171670342201273146278463847673726111222630533875716153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082F01AtanShifted.hi) = N3.frac (2220671773076848476439600327415895649919185968321331271124123438369754452322256599661408582785353290525538516381873045081171670342201273146278463847673726111222630533875716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (352814113417272239277623316670762263274276608192202701021979481132339881028759337312500158624116424865000307822478877138740563413950682086604937803813513277949192700959739961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2220671773078338530727564857532764326969812822794322427843974035218173683516333894070449965945818201151559167361105930726777221119715436480773825267205336489665086354015563719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082F01AtanShifted.lo) = N3.frac (2220671773078338530727564857532764326969812822794322427843974035218173683516333894070449965945818201151559167361105930726777221119715436480773825267205336489665086354015563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G034082F01AtanPositive.lo = N3.frac (2220671773076848476439600327415895649919185968321331271124123438369754452322256599661408582785353290525538516381873045081171670342201273146278463847673726111222630533875716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0777077d091378d0
  have hBridge46 : q11EdgeS005G034082F01AtanPositive.hi = N3.frac (2220671773078338530727564857532764326969812822794322427843974035218173683516333894070449965945818201151559167361105930726777221119715436480773825267205336489665086354015563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36161a86f007c012
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2220671773076848476439600327415895649919185968321331271124123438369754452322256599661408582785353290525538516381873045081171670342201273146278463847673726111222630533875716153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2220671773076848476439600327415895649919185968321331271124123438369754452322256599661408582785353290525538516381873045081171670342201273146278463847673726111222630533875716153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082F01AtanShifted.hi) = q11EdgeS005G034082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2220671773078338530727564857532764326969812822794322427843974035218173683516333894070449965945818201151559167361105930726777221119715436480773825267205336489665086354015563719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2220671773078338530727564857532764326969812822794322427843974035218173683516333894070449965945818201151559167361105930726777221119715436480773825267205336489665086354015563719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082F01AtanShifted.lo) = q11EdgeS005G034082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G034082F01AtanValue_exact : atanI q11EdgeS005G034082F01AtanArgument = q11EdgeS005G034082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G034082F01AtanArgument q11EdgeS005G034082F01AtanMagnitude q11EdgeS005G034082F01AtanPositive q11EdgeS005G034082F01AtanValue
    q11EdgeS005G034082F01AtanMagnitude_exact q11EdgeS005G034082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F01AtanArgument = N3.frac (385409560180022187401869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 84305063489450000000000 ≤ (385409560180022187401869 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G034082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082F01AtanPositive.lo = N3.frac (2220671773076848476439600327415895649919185968321331271124123438369754452322256599661408582785353290525538516381873045081171670342201273146278463847673726111222630533875716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0777077d091378d0
  have hBridge10 : q11EdgeS005G034082F01AtanPositive.hi = N3.frac (2220671773078338530727564857532764326969812822794322427843974035218173683516333894070449965945818201151559167361105930726777221119715436480773825267205336489665086354015563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36161a86f007c012
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1490329455254 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2220671773076848476439600327415895649919185968321331271124123438369754452322256599661408582785353290525538516381873045081171670342201273146278463847673726111222630533875716153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1483539685609072670559336913513573162073112802417609781872159950679311861545530759106426782945364846243334894875073170787230170200699204695298446667946167830328577462766665728 rfl
  have hInt13 : (2220671773076848476439600327415895649919185968321331271124123438369754452322256599661408582785353290525538516381873045081171670342201273146278463847673726111222630533875716153 : Int) * 1099511627776 < ((1490329455254 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 154792313642946335382264529748640213611316541626944145264227379052803103555008855612649898263750184410683890530770644752883066700516434527892481390536520169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS005G034082F01AtanPositive.lo) = N3.frac (1490329455254) 1099511627776 := root129_rdn_cert (1490329455254 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1490329455256 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2220671773078338530727564857532764326969812822794322427843974035218173683516333894070449965945818201151559167361105930726777221119715436480773825267205336489665086354015563719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1483539701991542819166990090213747309165856811069106407066337043609599042492066314896639393082574955156834577458653151852737080105214371382738485297343458179257458715938258943 rfl
  have hInt17 : (2220671773078338530727564857532764326969812822794322427843974035218173683516333894070449965945818201151559167361105930726777221119715436480773825267205336489665086354015563719 : Int) * 1099511627776 ≤ (1490329455256 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 154792297260476186774611353048466066518572532975447520070050286122515922608473299822437288126540075497184207947190663687376156796001267840452442761139229820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS005G034082F01AtanPositive.hi) = N3.frac (1490329455256) 1099511627776 := root129_rup_cert (1490329455256 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G034082F01AtanValue.lo = N3.frac (745164727627) (549755813888) := by simp only [q11EdgeS005G034082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G034082F01AtanValue.hi = N3.frac (186291181907) (137438953472) := by simp only [q11EdgeS005G034082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1490329455254 : Int) * 549755813888 = (745164727627 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G034082F01AtanPositive.lo) = q11EdgeS005G034082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1490329455256 : Int) * 137438953472 = (186291181907 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G034082F01AtanPositive.hi) = q11EdgeS005G034082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G034082F01 : EV := ⟨⟨((-265907834443 : Rat) / 549755813888), ((-531815668883 : Rat) / 1099511627776)⟩, ⟨((785173235815 : Rat) / 2199023255552), ((785173235817 : Rat) / 2199023255552)⟩, ⟨((745164727627 : Rat) / 549755813888), ((186291181907 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G034082F01AtU_exact : edge q11EdgeS005G034082F01U q11EdgeS005G034082Y = q11EdgeS005G034082F01 := by
  refine q11Edge082_exact q11EdgeS005G034082F01U q11EdgeS005G034082Y q11EdgeS005G034082F01LogArgument q11EdgeS005G034082F01AtanArgument q11EdgeS005G034082F01LogValue q11EdgeS005G034082F01AtanValue q11EdgeS005G034082F01
    q11EdgeS005G034082F01LogArgument_exact q11EdgeS005G034082F01AtanArgument_exact q11EdgeS005G034082F01LogValue_exact q11EdgeS005G034082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F01U = N3.frac (385409560180022187401869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (276060572069952724405000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 276060572069952724405000 ≤ (385409560180022187401869 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G034082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (55212114413990544881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 55212114413990544881 ≤ (16861012697890000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G034082F01LogValue.lo = N3.frac (785173235815) (1099511627776) := by simp only [q11EdgeS005G034082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G034082F01LogValue.hi = N3.frac (785173235817) (1099511627776) := by simp only [q11EdgeS005G034082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (785173235815 : Int) * (2199023255552 : Int) = (785173235815 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F01LogValue.lo) = N3.frac (785173235815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (785173235817 : Int) * (2199023255552 : Int) = (785173235817 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F01LogValue.hi) = N3.frac (785173235817) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G034082F01AtanValue.lo = N3.frac (745164727627) (549755813888) := by simp only [q11EdgeS005G034082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G034082F01AtanValue.hi = N3.frac (186291181907) (137438953472) := by simp only [q11EdgeS005G034082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((785173235815 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1413850019737 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F01LogValue.lo) - (1 : Rat)) = N3.frac (-1413850019737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (385409560180022187401869 : Int) * (-1413850019737 : Int) * (607063617922814963499814942146560000 : Int) = (-544911314267352858931230398400688453 : Int) * 276060572069952724405000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F01LogValue.lo) - (1 : Rat))) = N3.frac (-544911314267352858931230398400688453) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (237134225751099595117115211776 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16861012697890000000 : Int) * (745164727627 : Int) * (237134225751099595117115211776 : Int) = (98158061988582736621929921875 : Int) * 55212114413990544881 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G034082Y * q11EdgeS005G034082F01AtanValue.lo) = N3.frac (98158061988582736621929921875) (237134225751099595117115211776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (237134225751099595117115211776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-544911314267352858931230398400688453 : Int) * 237134225751099595117115211776 + (98158061988582736621929921875 : Int) * 607063617922814963499814942146560000) * (607063617922814963499814942146560000 : Int) = (-293626675576581053179089798400688453 : Int) * 607063617922814963499814942146560000 * 237134225751099595117115211776 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F01AtanValue.lo)) = N3.frac (-293626675576581053179089798400688453) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((785173235817 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1413850019735 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F01LogValue.hi) - (1 : Rat)) = N3.frac (-1413850019735) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (121412723584562992699962988429312000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (385409560180022187401869 : Int) * (-1413850019735 : Int) * (121412723584562992699962988429312000 : Int) = (-108982262853316407962174070805176943 : Int) * 276060572069952724405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F01LogValue.hi) - (1 : Rat))) = N3.frac (-108982262853316407962174070805176943) (121412723584562992699962988429312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (59283556437774898779278802944 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (16861012697890000000 : Int) * (186291181907 : Int) * (59283556437774898779278802944 : Int) = (24539515497178615820908046875 : Int) * 55212114413990544881 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G034082Y * q11EdgeS005G034082F01AtanValue.hi) = N3.frac (24539515497178615820908046875) (59283556437774898779278802944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (121412723584562992699962988429312000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (59283556437774898779278802944 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (121412723584562992699962988429312000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-108982262853316407962174070805176943 : Int) * 59283556437774898779278802944 + (24539515497178615820908046875 : Int) * 121412723584562992699962988429312000) * (121412723584562992699962988429312000 : Int) = (-58725335115094602760954390805176943 : Int) * 121412723584562992699962988429312000 * 59283556437774898779278802944 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F01AtanValue.hi)) = N3.frac (-58725335115094602760954390805176943) (121412723584562992699962988429312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (607063617922814963499814942146560000 : Nat) := by decide +kernel
  have hInt79 : (-531815668886 : Int) * 607063617922814963499814942146560000 ≤ (-293626675576581053179089798400688453 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-293626675576581053179089798400688453 : Int) * 1099511627776 < ((-531815668886 : Int)+1) * 607063617922814963499814942146560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F01AtanValue.lo))) = N3.frac (-531815668886) 1099511627776 := root129_rdn_cert (-531815668886 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (121412723584562992699962988429312000 : Nat) := by decide +kernel
  have hInt83 : ((-531815668883 : Int)-1) * 121412723584562992699962988429312000 < (-58725335115094602760954390805176943 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-58725335115094602760954390805176943 : Int) * 1099511627776 ≤ (-531815668883 : Int) * 121412723584562992699962988429312000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F01AtanValue.hi))) = N3.frac (-531815668883) 1099511627776 := root129_rup_cert (-531815668883 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G034082F01.g.lo = N3.frac (-265907834443) (549755813888) := by simp only [q11EdgeS005G034082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-531815668886 : Int) * 549755813888 = (-265907834443 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F01AtanValue.lo))) = q11EdgeS005G034082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G034082F01.g.hi = N3.frac (-531815668883) (1099511627776) := by simp only [q11EdgeS005G034082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-531815668883 : Int) * 1099511627776 = (-531815668883 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F01AtanValue.hi))) = q11EdgeS005G034082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G034082F01.l.lo = N3.frac (785173235815) (2199023255552) := by simp only [q11EdgeS005G034082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (785173235815 : Int) * 2199023255552 = (785173235815 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F01LogValue.lo) = q11EdgeS005G034082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G034082F01.l.hi = N3.frac (785173235817) (2199023255552) := by simp only [q11EdgeS005G034082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (785173235817 : Int) * 2199023255552 = (785173235817 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F01LogValue.hi) = q11EdgeS005G034082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G034082F01.a.lo = N3.frac (745164727627) (549755813888) := by simp only [q11EdgeS005G034082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (745164727627 : Int) * 549755813888 = (745164727627 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G034082F01AtanValue.lo = q11EdgeS005G034082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G034082F01.a.hi = N3.frac (186291181907) (137438953472) := by simp only [q11EdgeS005G034082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (186291181907 : Int) * 137438953472 = (186291181907 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G034082F01AtanValue.hi = q11EdgeS005G034082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G034082F01_exact : edge (q11EdgeS005G034082X + frequencyEdge 1) q11EdgeS005G034082Y = q11EdgeS005G034082F01 := by
  rw [q11EdgeS005G034082F01U_exact]
  exact q11EdgeS005G034082F01AtU_exact

end Li2Lean.P0.Q11Data
end
