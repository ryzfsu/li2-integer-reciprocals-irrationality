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

def q11EdgeS005G034082P08U : Rat := ((-373757013012347804711881 : Rat) / 276060572069952724405000)
def q11EdgeS005G034082P08LogArgument : Rat := ((146801648505872521622853707124108750625422558161 : Rat) / 76209439451589562229298702971681882604025000000)
def q11EdgeS005G034082P08AtanArgument : Rat := ((-373757013012347804711881 : Rat) / 84305063489450000000000)
theorem q11EdgeS005G034082P08U_exact : q11EdgeS005G034082X - pinnedEdge 8 = q11EdgeS005G034082P08U := by
  have hBridge1 : q11EdgeS005G034082X = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-28681297924906899205631 : Int) * 32 - (40 : Int) * 276060572069952724405000) * (276060572069952724405000 : Int) = (-373757013012347804711881 : Int) * 276060572069952724405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082X - pinnedEdge 8) = N3.frac (-373757013012347804711881) (276060572069952724405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G034082P08U = N3.frac (-373757013012347804711881) (276060572069952724405000) := by simp only [q11EdgeS005G034082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-373757013012347804711881 : Int) * 276060572069952724405000 = (-373757013012347804711881 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G034082X - pinnedEdge 8) = q11EdgeS005G034082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G034082P08LogArgument_exact : q11EdgeS005G034082P08U ^ 2 + q11EdgeS005G034082Y ^ 2 = q11EdgeS005G034082P08LogArgument := by
  have hBridge1 : q11EdgeS005G034082P08U = N3.frac (-373757013012347804711881) (276060572069952724405000) := by simp only [q11EdgeS005G034082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-373757013012347804711881 : Int) * (-373757013012347804711881 : Int) * (76209439451589562229298702971681882604025000000 : Int) = (139694304775912326212592404624108750625422558161 : Int) * 276060572069952724405000 * 276060572069952724405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P08U * q11EdgeS005G034082P08U) = N3.frac (139694304775912326212592404624108750625422558161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P08U ^ 2) = (q11EdgeS005G034082P08U * q11EdgeS005G034082P08U) := pow_two q11EdgeS005G034082P08U
  have hBridge8 : (q11EdgeS005G034082P08U ^ 2) = N3.frac (139694304775912326212592404624108750625422558161) (76209439451589562229298702971681882604025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((139694304775912326212592404624108750625422558161 : Int) * 3048377578063582489171948118867275304161 + (284293749198407816410452100000000000000 : Int) * 76209439451589562229298702971681882604025000000) * (76209439451589562229298702971681882604025000000 : Int) = (146801648505872521622853707124108750625422558161 : Int) * 76209439451589562229298702971681882604025000000 * 3048377578063582489171948118867275304161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G034082P08U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = N3.frac (146801648505872521622853707124108750625422558161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082P08LogArgument = N3.frac (146801648505872521622853707124108750625422558161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (146801648505872521622853707124108750625422558161 : Int) * 76209439451589562229298702971681882604025000000 = (146801648505872521622853707124108750625422558161 : Int) * 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G034082P08U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = q11EdgeS005G034082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G034082P08AtanArgument_exact : q11EdgeS005G034082P08U / q11EdgeS005G034082Y = q11EdgeS005G034082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G034082P08U = N3.frac (-373757013012347804711881) (276060572069952724405000) := by simp only [q11EdgeS005G034082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16861012697890000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-373757013012347804711881 : Int) * 55212114413990544881 * (84305063489450000000000 : Int) = (-373757013012347804711881 : Int) * 276060572069952724405000 * (16861012697890000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P08U / q11EdgeS005G034082Y) = N3.frac (-373757013012347804711881) (84305063489450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G034082P08AtanArgument = N3.frac (-373757013012347804711881) (84305063489450000000000) := by simp only [q11EdgeS005G034082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-373757013012347804711881 : Int) * 84305063489450000000000 = (-373757013012347804711881 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082P08U / q11EdgeS005G034082Y) = q11EdgeS005G034082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G034082P08LogK : Int := 1
def q11EdgeS005G034082P08LogDown : Rat := ((1058990334205 : Rat) / 1099511627776)
def q11EdgeS005G034082P08LogUp : Rat := ((529495167103 : Rat) / 549755813888)
def q11EdgeS005G034082P08LogY : Rat := ((-40521293571 : Rat) / 2158501961981)
theorem q11EdgeS005G034082P08LogK_exact : logRed q11EdgeS005G034082P08LogArgument = q11EdgeS005G034082P08LogK := by
  have hBridge1 : q11EdgeS005G034082P08LogArgument = N3.frac (146801648505872521622853707124108750625422558161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (76209439451589562229298702971681882604025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (36023272068742696605595671816036276647582291441 : Int) * 146801648505872521622853707124108750625422558161 + (-69391347873989365271021056943719362541295534259 : Int) * 76209439451589562229298702971681882604025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G034082P08LogArgument.num = (146801648505872521622853707124108750625422558161 : Int) ∧ q11EdgeS005G034082P08LogArgument.den = (76209439451589562229298702971681882604025000000 : Nat) := N3.canonical hInt2 (36023272068742696605595671816036276647582291441) (-69391347873989365271021056943719362541295534259) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 156 ≤ 146801648505872521622853707124108750625422558161 := by decide +kernel
  have hInt6 : (146801648505872521622853707124108750625422558161 : Nat) < 2 ^ (156 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 146801648505872521622853707124108750625422558161 = 156 := N3.log2 hInt5 hInt6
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
  have hInt21 : (146801648505872521622853707124108750625422558161 : Int) * 1 * (152418878903179124458597405943363765208050000000 : Int) = (146801648505872521622853707124108750625422558161 : Int) * 76209439451589562229298702971681882604025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P08LogArgument / pow2z (1 : Int)) = N3.frac (146801648505872521622853707124108750625422558161) (152418878903179124458597405943363765208050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (146801648505872521622853707124108750625422558161 : Int) * 3 ≤ (4 : Int) * 152418878903179124458597405943363765208050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G034082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (152418878903179124458597405943363765208050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 152418878903179124458597405943363765208050000000 ≤ (146801648505872521622853707124108750625422558161 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G034082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (156 : Int) - 155 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G034082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G034082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 146801648505872521622853707124108750625422558161 : Int) - (Nat.log2 76209439451589562229298702971681882604025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G034082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G034082P08LogDown_exact : rdn (q11EdgeS005G034082P08LogArgument / pow2z q11EdgeS005G034082P08LogK) = q11EdgeS005G034082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G034082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G034082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P08LogArgument = N3.frac (146801648505872521622853707124108750625422558161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (152418878903179124458597405943363765208050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (146801648505872521622853707124108750625422558161 : Int) * 1 * (152418878903179124458597405943363765208050000000 : Int) = (146801648505872521622853707124108750625422558161 : Int) * 76209439451589562229298702971681882604025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P08LogArgument / pow2z q11EdgeS005G034082P08LogK) = N3.frac (146801648505872521622853707124108750625422558161) (152418878903179124458597405943363765208050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (152418878903179124458597405943363765208050000000 : Nat) := by decide +kernel
  have hInt17 : (1058990334205 : Int) * 152418878903179124458597405943363765208050000000 ≤ (146801648505872521622853707124108750625422558161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (146801648505872521622853707124108750625422558161 : Int) * 1099511627776 < ((1058990334205 : Int)+1) * 152418878903179124458597405943363765208050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G034082P08LogArgument / pow2z q11EdgeS005G034082P08LogK)) = N3.frac (1058990334205) 1099511627776 := root129_rdn_cert (1058990334205 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082P08LogDown = N3.frac (1058990334205) (1099511627776) := by simp only [q11EdgeS005G034082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1058990334205 : Int) * 1099511627776 = (1058990334205 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G034082P08LogArgument / pow2z q11EdgeS005G034082P08LogK)) = q11EdgeS005G034082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082P08LogUp_exact : rup (q11EdgeS005G034082P08LogArgument / pow2z q11EdgeS005G034082P08LogK) = q11EdgeS005G034082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G034082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G034082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P08LogArgument = N3.frac (146801648505872521622853707124108750625422558161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (152418878903179124458597405943363765208050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (146801648505872521622853707124108750625422558161 : Int) * 1 * (152418878903179124458597405943363765208050000000 : Int) = (146801648505872521622853707124108750625422558161 : Int) * 76209439451589562229298702971681882604025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P08LogArgument / pow2z q11EdgeS005G034082P08LogK) = N3.frac (146801648505872521622853707124108750625422558161) (152418878903179124458597405943363765208050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (152418878903179124458597405943363765208050000000 : Nat) := by decide +kernel
  have hInt17 : ((1058990334206 : Int)-1) * 152418878903179124458597405943363765208050000000 < (146801648505872521622853707124108750625422558161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (146801648505872521622853707124108750625422558161 : Int) * 1099511627776 ≤ (1058990334206 : Int) * 152418878903179124458597405943363765208050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G034082P08LogArgument / pow2z q11EdgeS005G034082P08LogK)) = N3.frac (1058990334206) 1099511627776 := root129_rup_cert (1058990334206 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082P08LogUp = N3.frac (529495167103) (549755813888) := by simp only [q11EdgeS005G034082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1058990334206 : Int) * 549755813888 = (529495167103 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G034082P08LogArgument / pow2z q11EdgeS005G034082P08LogK)) = q11EdgeS005G034082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082P08LogY_exact : logCoordinate q11EdgeS005G034082P08LogDown = q11EdgeS005G034082P08LogY := by
  have hBridge1 : q11EdgeS005G034082P08LogDown = N3.frac (1058990334205) (1099511627776) := by simp only [q11EdgeS005G034082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1058990334205 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-40521293571 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082P08LogDown - (1 : Rat)) = N3.frac (-40521293571) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1058990334205 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2158501961981 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082P08LogDown + (1 : Rat)) = N3.frac (2158501961981) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-40521293571 : Int) * 1099511627776 * (2158501961981 : Int) = (-40521293571 : Int) * 1099511627776 * (2158501961981 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G034082P08LogDown - (1 : Rat)) / (q11EdgeS005G034082P08LogDown + (1 : Rat))) = N3.frac (-40521293571) (2158501961981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G034082P08LogDown = ((q11EdgeS005G034082P08LogDown - (1 : Rat)) / (q11EdgeS005G034082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G034082P08LogDown = N3.frac (-40521293571) (2158501961981) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G034082P08LogY = N3.frac (-40521293571) (2158501961981) := by simp only [q11EdgeS005G034082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-40521293571 : Int) * 2158501961981 = (-40521293571 : Int) * 2158501961981 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G034082P08LogDown = q11EdgeS005G034082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G034082P08LogH0 : Rat := ((76849942654629454898932717991730974810758096960752921878980758629559203202769027595011569346289446180715969893409129947667012 : Rat) / 76840913963009805592565162874816206405693205455106246314027492489631561930506937336089498462319007116738288870754843779723035)
def q11EdgeS005G034082P08LogH1 : Rat := ((16496031316471361362431446655131107047682921450734267068823545220282070092769449774410014132078088291 : Rat) / 49477629143483923030974193952965876610036583966880217243566394569412355139976630452858867909822999305)
def q11EdgeS005G034082P08LogH2 : Rat := ((708144794957473212957422527722680039343547676605499361899891661041516887072 : Rat) / 3539832651071770790646766591472684038032083866335091440450255708734436625835)
def q11EdgeS005G034082P08LogH3 : Rat := ((21713450918439000481838585004536816160886071470741 : Rat) / 151952493454234452325808016955856458264555122888247)
def q11EdgeS005G034082P08LogH4 : Rat := ((4660474154157099505206940 : Rat) / 41932176478882437324999249)
def q11EdgeS005G034082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082P08LogP1 : Rat := ((1641975232667165932041 : Rat) / 4659130719875826369444361)
def q11EdgeS005G034082P08LogP2 : Rat := ((2696082664692393696536144797900136230425681 : Rat) / 21707499064890636046544002422265208323507874698321)
def q11EdgeS005G034082P08LogP3 : Rat := ((4426900960648205852354357674030519657120790986545813806547144921 : Rat) / 101138075744907736875621902613505258229488110466716898298578734535269617881)
def q11EdgeS005G034082P08LogP4 : Rat := ((7268861734854838180267362709027668760883923740279635764692041159988468681226464313761 : Rat) / 471215515652227838390230418599675015333681752065525878510156138756308144190253623360560646760219041)
def q11EdgeS005G034082P08LogP5 : Rat := ((11935290938313732321578549036560162324412984522228505224802541701148378380019999290650230950437383027116201 : Rat) / 2195454684657423016930433224994748754448377298717321323257928356846616055157341066745414241780543060478236824878709822277801)
def q11EdgeS005G034082P08LogP6 : Rat := ((19597452115388007820550419321724588418954752806435800850483453334616409221189550041847024914664822686402448351828526216576096241 : Rat) / 10228910365382694675301363773495536541807757656123797513337798444475857097545490474536065753327815466116028163148065838814312273659049134471754930161)
theorem q11EdgeS005G034082P08LogH6_exact : hsum (q11EdgeS005G034082P08LogY ^ 2) 6 0 = q11EdgeS005G034082P08LogH6 := by
  have hBridge1 : q11EdgeS005G034082P08LogY = N3.frac (-40521293571) (2158501961981) := by simp only [q11EdgeS005G034082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-40521293571 : Int) * (-40521293571 : Int) * (4659130719875826369444361 : Int) = (1641975232667165932041 : Int) * 2158501961981 * 2158501961981 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) = N3.frac (1641975232667165932041) (4659130719875826369444361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P08LogY ^ 2) = (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) := pow_two q11EdgeS005G034082P08LogY
  have hBridge8 : (q11EdgeS005G034082P08LogY ^ 2) = N3.frac (1641975232667165932041) (4659130719875826369444361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G034082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G034082P08LogH5_exact : hsum (q11EdgeS005G034082P08LogY ^ 2) 5 1 = q11EdgeS005G034082P08LogH5 := by
  have hBridge1 : q11EdgeS005G034082P08LogY = N3.frac (-40521293571) (2158501961981) := by simp only [q11EdgeS005G034082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-40521293571 : Int) * (-40521293571 : Int) * (4659130719875826369444361 : Int) = (1641975232667165932041 : Int) * 2158501961981 * 2158501961981 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) = N3.frac (1641975232667165932041) (4659130719875826369444361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P08LogY ^ 2) = (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) := pow_two q11EdgeS005G034082P08LogY
  have hBridge8 : (q11EdgeS005G034082P08LogY ^ 2) = N3.frac (1641975232667165932041) (4659130719875826369444361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1641975232667165932041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4659130719875826369444361 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P08LogY ^ 2) * q11EdgeS005G034082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082P08LogY ^ 2) * q11EdgeS005G034082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082P08LogY ^ 2) * q11EdgeS005G034082P08LogH6)) = q11EdgeS005G034082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P08LogY ^ 2) 5 0 q11EdgeS005G034082P08LogH6 q11EdgeS005G034082P08LogH5 q11EdgeS005G034082P08LogH6_exact hBridge32
theorem q11EdgeS005G034082P08LogH4_exact : hsum (q11EdgeS005G034082P08LogY ^ 2) 4 2 = q11EdgeS005G034082P08LogH4 := by
  have hBridge1 : q11EdgeS005G034082P08LogY = N3.frac (-40521293571) (2158501961981) := by simp only [q11EdgeS005G034082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-40521293571 : Int) * (-40521293571 : Int) * (4659130719875826369444361 : Int) = (1641975232667165932041 : Int) * 2158501961981 * 2158501961981 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) = N3.frac (1641975232667165932041) (4659130719875826369444361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P08LogY ^ 2) = (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) := pow_two q11EdgeS005G034082P08LogY
  have hBridge8 : (q11EdgeS005G034082P08LogY ^ 2) = N3.frac (1641975232667165932041) (4659130719875826369444361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P08LogH4 = N3.frac (4660474154157099505206940) (41932176478882437324999249) := by simp only [q11EdgeS005G034082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1641975232667165932041 : Int) * (1 : Int) * (4659130719875826369444361 : Int) = (149270475697015084731 : Int) * 4659130719875826369444361 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P08LogY ^ 2) * q11EdgeS005G034082P08LogH5) = N3.frac (149270475697015084731) (4659130719875826369444361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (41932176478882437324999249 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4659130719875826369444361 + (149270475697015084731 : Int) * 9) * (41932176478882437324999249 : Int) = (4660474154157099505206940 : Int) * 9 * 4659130719875826369444361 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082P08LogY ^ 2) * q11EdgeS005G034082P08LogH5)) = N3.frac (4660474154157099505206940) (41932176478882437324999249) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41932176478882437324999249 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (41932176478882437324999249 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4660474154157099505206940 : Int) * 41932176478882437324999249 = (4660474154157099505206940 : Int) * 41932176478882437324999249 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082P08LogY ^ 2) * q11EdgeS005G034082P08LogH5)) = q11EdgeS005G034082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P08LogY ^ 2) 4 1 q11EdgeS005G034082P08LogH5 q11EdgeS005G034082P08LogH4 q11EdgeS005G034082P08LogH5_exact hBridge32
theorem q11EdgeS005G034082P08LogH3_exact : hsum (q11EdgeS005G034082P08LogY ^ 2) 3 3 = q11EdgeS005G034082P08LogH3 := by
  have hBridge1 : q11EdgeS005G034082P08LogY = N3.frac (-40521293571) (2158501961981) := by simp only [q11EdgeS005G034082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-40521293571 : Int) * (-40521293571 : Int) * (4659130719875826369444361 : Int) = (1641975232667165932041 : Int) * 2158501961981 * 2158501961981 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) = N3.frac (1641975232667165932041) (4659130719875826369444361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P08LogY ^ 2) = (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) := pow_two q11EdgeS005G034082P08LogY
  have hBridge8 : (q11EdgeS005G034082P08LogY ^ 2) = N3.frac (1641975232667165932041) (4659130719875826369444361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P08LogH3 = N3.frac (21713450918439000481838585004536816160886071470741) (151952493454234452325808016955856458264555122888247) := by simp only [q11EdgeS005G034082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P08LogH4 = N3.frac (4660474154157099505206940) (41932176478882437324999249) := by simp only [q11EdgeS005G034082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (41932176478882437324999249 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21707499064890636046544002422265208323507874698321 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1641975232667165932041 : Int) * (4660474154157099505206940 : Int) * (21707499064890636046544002422265208323507874698321 : Int) = (850264792623490756368940324515405339742396060 : Int) * 4659130719875826369444361 * 41932176478882437324999249 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P08LogY ^ 2) * q11EdgeS005G034082P08LogH4) = N3.frac (850264792623490756368940324515405339742396060) (21707499064890636046544002422265208323507874698321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21707499064890636046544002422265208323507874698321 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (151952493454234452325808016955856458264555122888247 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 21707499064890636046544002422265208323507874698321 + (850264792623490756368940324515405339742396060 : Int) * 7) * (151952493454234452325808016955856458264555122888247 : Int) = (21713450918439000481838585004536816160886071470741 : Int) * 7 * 21707499064890636046544002422265208323507874698321 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082P08LogY ^ 2) * q11EdgeS005G034082P08LogH4)) = N3.frac (21713450918439000481838585004536816160886071470741) (151952493454234452325808016955856458264555122888247) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151952493454234452325808016955856458264555122888247 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (151952493454234452325808016955856458264555122888247 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21713450918439000481838585004536816160886071470741 : Int) * 151952493454234452325808016955856458264555122888247 = (21713450918439000481838585004536816160886071470741 : Int) * 151952493454234452325808016955856458264555122888247 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082P08LogY ^ 2) * q11EdgeS005G034082P08LogH4)) = q11EdgeS005G034082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P08LogY ^ 2) 3 2 q11EdgeS005G034082P08LogH4 q11EdgeS005G034082P08LogH3 q11EdgeS005G034082P08LogH4_exact hBridge32
theorem q11EdgeS005G034082P08LogH2_exact : hsum (q11EdgeS005G034082P08LogY ^ 2) 2 4 = q11EdgeS005G034082P08LogH2 := by
  have hBridge1 : q11EdgeS005G034082P08LogY = N3.frac (-40521293571) (2158501961981) := by simp only [q11EdgeS005G034082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-40521293571 : Int) * (-40521293571 : Int) * (4659130719875826369444361 : Int) = (1641975232667165932041 : Int) * 2158501961981 * 2158501961981 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) = N3.frac (1641975232667165932041) (4659130719875826369444361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P08LogY ^ 2) = (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) := pow_two q11EdgeS005G034082P08LogY
  have hBridge8 : (q11EdgeS005G034082P08LogY ^ 2) = N3.frac (1641975232667165932041) (4659130719875826369444361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P08LogH2 = N3.frac (708144794957473212957422527722680039343547676605499361899891661041516887072) (3539832651071770790646766591472684038032083866335091440450255708734436625835) := by simp only [q11EdgeS005G034082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P08LogH3 = N3.frac (21713450918439000481838585004536816160886071470741) (151952493454234452325808016955856458264555122888247) := by simp only [q11EdgeS005G034082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (151952493454234452325808016955856458264555122888247 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (707966530214354158129353318294536807606416773267018288090051141746887325167 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1641975232667165932041 : Int) * (21713450918439000481838585004536816160886071470741 : Int) * (707966530214354158129353318294536807606416773267018288090051141746887325167 : Int) = (35652948623810965613841885628646347426180667696214761968103858925912381 : Int) * 4659130719875826369444361 * 151952493454234452325808016955856458264555122888247 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P08LogY ^ 2) * q11EdgeS005G034082P08LogH3) = N3.frac (35652948623810965613841885628646347426180667696214761968103858925912381) (707966530214354158129353318294536807606416773267018288090051141746887325167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (707966530214354158129353318294536807606416773267018288090051141746887325167 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3539832651071770790646766591472684038032083866335091440450255708734436625835 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 707966530214354158129353318294536807606416773267018288090051141746887325167 + (35652948623810965613841885628646347426180667696214761968103858925912381 : Int) * 5) * (3539832651071770790646766591472684038032083866335091440450255708734436625835 : Int) = (708144794957473212957422527722680039343547676605499361899891661041516887072 : Int) * 5 * 707966530214354158129353318294536807606416773267018288090051141746887325167 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082P08LogY ^ 2) * q11EdgeS005G034082P08LogH3)) = N3.frac (708144794957473212957422527722680039343547676605499361899891661041516887072) (3539832651071770790646766591472684038032083866335091440450255708734436625835) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3539832651071770790646766591472684038032083866335091440450255708734436625835 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3539832651071770790646766591472684038032083866335091440450255708734436625835 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (708144794957473212957422527722680039343547676605499361899891661041516887072 : Int) * 3539832651071770790646766591472684038032083866335091440450255708734436625835 = (708144794957473212957422527722680039343547676605499361899891661041516887072 : Int) * 3539832651071770790646766591472684038032083866335091440450255708734436625835 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082P08LogY ^ 2) * q11EdgeS005G034082P08LogH3)) = q11EdgeS005G034082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P08LogY ^ 2) 2 3 q11EdgeS005G034082P08LogH3 q11EdgeS005G034082P08LogH2 q11EdgeS005G034082P08LogH3_exact hBridge32
theorem q11EdgeS005G034082P08LogH1_exact : hsum (q11EdgeS005G034082P08LogY ^ 2) 1 5 = q11EdgeS005G034082P08LogH1 := by
  have hBridge1 : q11EdgeS005G034082P08LogY = N3.frac (-40521293571) (2158501961981) := by simp only [q11EdgeS005G034082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-40521293571 : Int) * (-40521293571 : Int) * (4659130719875826369444361 : Int) = (1641975232667165932041 : Int) * 2158501961981 * 2158501961981 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) = N3.frac (1641975232667165932041) (4659130719875826369444361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P08LogY ^ 2) = (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) := pow_two q11EdgeS005G034082P08LogY
  have hBridge8 : (q11EdgeS005G034082P08LogY ^ 2) = N3.frac (1641975232667165932041) (4659130719875826369444361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P08LogH1 = N3.frac (16496031316471361362431446655131107047682921450734267068823545220282070092769449774410014132078088291) (49477629143483923030974193952965876610036583966880217243566394569412355139976630452858867909822999305) := by simp only [q11EdgeS005G034082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P08LogH2 = N3.frac (708144794957473212957422527722680039343547676605499361899891661041516887072) (3539832651071770790646766591472684038032083866335091440450255708734436625835) := by simp only [q11EdgeS005G034082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3539832651071770790646766591472684038032083866335091440450255708734436625835 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16492543047827974343658064650988625536678861322293405747855464856470785046658876817619622636607666435 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1641975232667165932041 : Int) * (708144794957473212957422527722680039343547676605499361899891661041516887072 : Int) * (16492543047827974343658064650988625536678861322293405747855464856470785046658876817619622636607666435 : Int) = (1162756214462339591127334714160503668020042813620440322693454603761682036857652263463831823473952 : Int) * 4659130719875826369444361 * 3539832651071770790646766591472684038032083866335091440450255708734436625835 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P08LogY ^ 2) * q11EdgeS005G034082P08LogH2) = N3.frac (1162756214462339591127334714160503668020042813620440322693454603761682036857652263463831823473952) (16492543047827974343658064650988625536678861322293405747855464856470785046658876817619622636607666435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16492543047827974343658064650988625536678861322293405747855464856470785046658876817619622636607666435 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (49477629143483923030974193952965876610036583966880217243566394569412355139976630452858867909822999305 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16492543047827974343658064650988625536678861322293405747855464856470785046658876817619622636607666435 + (1162756214462339591127334714160503668020042813620440322693454603761682036857652263463831823473952 : Int) * 3) * (49477629143483923030974193952965876610036583966880217243566394569412355139976630452858867909822999305 : Int) = (16496031316471361362431446655131107047682921450734267068823545220282070092769449774410014132078088291 : Int) * 3 * 16492543047827974343658064650988625536678861322293405747855464856470785046658876817619622636607666435 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082P08LogY ^ 2) * q11EdgeS005G034082P08LogH2)) = N3.frac (16496031316471361362431446655131107047682921450734267068823545220282070092769449774410014132078088291) (49477629143483923030974193952965876610036583966880217243566394569412355139976630452858867909822999305) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49477629143483923030974193952965876610036583966880217243566394569412355139976630452858867909822999305 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (49477629143483923030974193952965876610036583966880217243566394569412355139976630452858867909822999305 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16496031316471361362431446655131107047682921450734267068823545220282070092769449774410014132078088291 : Int) * 49477629143483923030974193952965876610036583966880217243566394569412355139976630452858867909822999305 = (16496031316471361362431446655131107047682921450734267068823545220282070092769449774410014132078088291 : Int) * 49477629143483923030974193952965876610036583966880217243566394569412355139976630452858867909822999305 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082P08LogY ^ 2) * q11EdgeS005G034082P08LogH2)) = q11EdgeS005G034082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P08LogY ^ 2) 1 4 q11EdgeS005G034082P08LogH2 q11EdgeS005G034082P08LogH1 q11EdgeS005G034082P08LogH2_exact hBridge32
theorem q11EdgeS005G034082P08LogH0_exact : hsum (q11EdgeS005G034082P08LogY ^ 2) 0 6 = q11EdgeS005G034082P08LogH0 := by
  have hBridge1 : q11EdgeS005G034082P08LogY = N3.frac (-40521293571) (2158501961981) := by simp only [q11EdgeS005G034082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-40521293571 : Int) * (-40521293571 : Int) * (4659130719875826369444361 : Int) = (1641975232667165932041 : Int) * 2158501961981 * 2158501961981 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) = N3.frac (1641975232667165932041) (4659130719875826369444361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P08LogY ^ 2) = (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) := pow_two q11EdgeS005G034082P08LogY
  have hBridge8 : (q11EdgeS005G034082P08LogY ^ 2) = N3.frac (1641975232667165932041) (4659130719875826369444361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P08LogH0 = N3.frac (76849942654629454898932717991730974810758096960752921878980758629559203202769027595011569346289446180715969893409129947667012) (76840913963009805592565162874816206405693205455106246314027492489631561930506937336089498462319007116738288870754843779723035) := by simp only [q11EdgeS005G034082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P08LogH1 = N3.frac (16496031316471361362431446655131107047682921450734267068823545220282070092769449774410014132078088291) (49477629143483923030974193952965876610036583966880217243566394569412355139976630452858867909822999305) := by simp only [q11EdgeS005G034082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (49477629143483923030974193952965876610036583966880217243566394569412355139976630452858867909822999305 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (76840913963009805592565162874816206405693205455106246314027492489631561930506937336089498462319007116738288870754843779723035 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1641975232667165932041 : Int) * (16496031316471361362431446655131107047682921450734267068823545220282070092769449774410014132078088291 : Int) * (76840913963009805592565162874816206405693205455106246314027492489631561930506937336089498462319007116738288870754843779723035 : Int) = (9028691619649306367555116914768405064891505646675564953266139927641272262090258922070883970439063977681022654286167943977 : Int) * 4659130719875826369444361 * 49477629143483923030974193952965876610036583966880217243566394569412355139976630452858867909822999305 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P08LogY ^ 2) * q11EdgeS005G034082P08LogH1) = N3.frac (9028691619649306367555116914768405064891505646675564953266139927641272262090258922070883970439063977681022654286167943977) (76840913963009805592565162874816206405693205455106246314027492489631561930506937336089498462319007116738288870754843779723035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (76840913963009805592565162874816206405693205455106246314027492489631561930506937336089498462319007116738288870754843779723035 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (76840913963009805592565162874816206405693205455106246314027492489631561930506937336089498462319007116738288870754843779723035 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 76840913963009805592565162874816206405693205455106246314027492489631561930506937336089498462319007116738288870754843779723035 + (9028691619649306367555116914768405064891505646675564953266139927641272262090258922070883970439063977681022654286167943977 : Int) * 1) * (76840913963009805592565162874816206405693205455106246314027492489631561930506937336089498462319007116738288870754843779723035 : Int) = (76849942654629454898932717991730974810758096960752921878980758629559203202769027595011569346289446180715969893409129947667012 : Int) * 1 * 76840913963009805592565162874816206405693205455106246314027492489631561930506937336089498462319007116738288870754843779723035 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082P08LogY ^ 2) * q11EdgeS005G034082P08LogH1)) = N3.frac (76849942654629454898932717991730974810758096960752921878980758629559203202769027595011569346289446180715969893409129947667012) (76840913963009805592565162874816206405693205455106246314027492489631561930506937336089498462319007116738288870754843779723035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76840913963009805592565162874816206405693205455106246314027492489631561930506937336089498462319007116738288870754843779723035 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (76840913963009805592565162874816206405693205455106246314027492489631561930506937336089498462319007116738288870754843779723035 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (76849942654629454898932717991730974810758096960752921878980758629559203202769027595011569346289446180715969893409129947667012 : Int) * 76840913963009805592565162874816206405693205455106246314027492489631561930506937336089498462319007116738288870754843779723035 = (76849942654629454898932717991730974810758096960752921878980758629559203202769027595011569346289446180715969893409129947667012 : Int) * 76840913963009805592565162874816206405693205455106246314027492489631561930506937336089498462319007116738288870754843779723035 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082P08LogY ^ 2) * q11EdgeS005G034082P08LogH1)) = q11EdgeS005G034082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P08LogY ^ 2) 0 5 q11EdgeS005G034082P08LogH1 q11EdgeS005G034082P08LogH0 q11EdgeS005G034082P08LogH1_exact hBridge32
theorem q11EdgeS005G034082P08LogP0_exact : (q11EdgeS005G034082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G034082P08LogP0 := by
  have hBridge1 : q11EdgeS005G034082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G034082P08LogP1_exact : (q11EdgeS005G034082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G034082P08LogP1 := by
  have hBridge1 : q11EdgeS005G034082P08LogP1 = N3.frac (1641975232667165932041) (4659130719875826369444361) := by simp only [q11EdgeS005G034082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P08LogY = N3.frac (-40521293571) (2158501961981) := by simp only [q11EdgeS005G034082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-40521293571 : Int) * (-40521293571 : Int) * (4659130719875826369444361 : Int) = (1641975232667165932041 : Int) * 2158501961981 * 2158501961981 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) = N3.frac (1641975232667165932041) (4659130719875826369444361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P08LogY ^ 2) = (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) := pow_two q11EdgeS005G034082P08LogY
  have hBridge10 : (q11EdgeS005G034082P08LogY ^ 2) = N3.frac (1641975232667165932041) (4659130719875826369444361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1641975232667165932041 : Int) * (4659130719875826369444361 : Int) = (1641975232667165932041 : Int) * 1 * 4659130719875826369444361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P08LogP0 * (q11EdgeS005G034082P08LogY ^ 2)) = N3.frac (1641975232667165932041) (4659130719875826369444361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1641975232667165932041 : Int) * 4659130719875826369444361 = (1641975232667165932041 : Int) * 4659130719875826369444361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P08LogP0 * (q11EdgeS005G034082P08LogY ^ 2)) = q11EdgeS005G034082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P08LogY ^ 2) 0 q11EdgeS005G034082P08LogP0 q11EdgeS005G034082P08LogP1 q11EdgeS005G034082P08LogP0_exact hBridge19
theorem q11EdgeS005G034082P08LogP2_exact : (q11EdgeS005G034082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G034082P08LogP2 := by
  have hBridge1 : q11EdgeS005G034082P08LogP2 = N3.frac (2696082664692393696536144797900136230425681) (21707499064890636046544002422265208323507874698321) := by simp only [q11EdgeS005G034082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P08LogP1 = N3.frac (1641975232667165932041) (4659130719875826369444361) := by simp only [q11EdgeS005G034082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P08LogY = N3.frac (-40521293571) (2158501961981) := by simp only [q11EdgeS005G034082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-40521293571 : Int) * (-40521293571 : Int) * (4659130719875826369444361 : Int) = (1641975232667165932041 : Int) * 2158501961981 * 2158501961981 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) = N3.frac (1641975232667165932041) (4659130719875826369444361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P08LogY ^ 2) = (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) := pow_two q11EdgeS005G034082P08LogY
  have hBridge10 : (q11EdgeS005G034082P08LogY ^ 2) = N3.frac (1641975232667165932041) (4659130719875826369444361) := hBridge9.trans hBridge8
  have hInt11 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21707499064890636046544002422265208323507874698321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1641975232667165932041 : Int) * (1641975232667165932041 : Int) * (21707499064890636046544002422265208323507874698321 : Int) = (2696082664692393696536144797900136230425681 : Int) * 4659130719875826369444361 * 4659130719875826369444361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P08LogP1 * (q11EdgeS005G034082P08LogY ^ 2)) = N3.frac (2696082664692393696536144797900136230425681) (21707499064890636046544002422265208323507874698321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21707499064890636046544002422265208323507874698321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21707499064890636046544002422265208323507874698321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2696082664692393696536144797900136230425681 : Int) * 21707499064890636046544002422265208323507874698321 = (2696082664692393696536144797900136230425681 : Int) * 21707499064890636046544002422265208323507874698321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P08LogP1 * (q11EdgeS005G034082P08LogY ^ 2)) = q11EdgeS005G034082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P08LogY ^ 2) 1 q11EdgeS005G034082P08LogP1 q11EdgeS005G034082P08LogP2 q11EdgeS005G034082P08LogP1_exact hBridge19
theorem q11EdgeS005G034082P08LogP3_exact : (q11EdgeS005G034082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G034082P08LogP3 := by
  have hBridge1 : q11EdgeS005G034082P08LogP3 = N3.frac (4426900960648205852354357674030519657120790986545813806547144921) (101138075744907736875621902613505258229488110466716898298578734535269617881) := by simp only [q11EdgeS005G034082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P08LogP2 = N3.frac (2696082664692393696536144797900136230425681) (21707499064890636046544002422265208323507874698321) := by simp only [q11EdgeS005G034082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P08LogY = N3.frac (-40521293571) (2158501961981) := by simp only [q11EdgeS005G034082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-40521293571 : Int) * (-40521293571 : Int) * (4659130719875826369444361 : Int) = (1641975232667165932041 : Int) * 2158501961981 * 2158501961981 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) = N3.frac (1641975232667165932041) (4659130719875826369444361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P08LogY ^ 2) = (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) := pow_two q11EdgeS005G034082P08LogY
  have hBridge10 : (q11EdgeS005G034082P08LogY ^ 2) = N3.frac (1641975232667165932041) (4659130719875826369444361) := hBridge9.trans hBridge8
  have hInt11 : (21707499064890636046544002422265208323507874698321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (101138075744907736875621902613505258229488110466716898298578734535269617881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2696082664692393696536144797900136230425681 : Int) * (1641975232667165932041 : Int) * (101138075744907736875621902613505258229488110466716898298578734535269617881 : Int) = (4426900960648205852354357674030519657120790986545813806547144921 : Int) * 21707499064890636046544002422265208323507874698321 * 4659130719875826369444361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P08LogP2 * (q11EdgeS005G034082P08LogY ^ 2)) = N3.frac (4426900960648205852354357674030519657120790986545813806547144921) (101138075744907736875621902613505258229488110466716898298578734535269617881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101138075744907736875621902613505258229488110466716898298578734535269617881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (101138075744907736875621902613505258229488110466716898298578734535269617881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4426900960648205852354357674030519657120790986545813806547144921 : Int) * 101138075744907736875621902613505258229488110466716898298578734535269617881 = (4426900960648205852354357674030519657120790986545813806547144921 : Int) * 101138075744907736875621902613505258229488110466716898298578734535269617881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P08LogP2 * (q11EdgeS005G034082P08LogY ^ 2)) = q11EdgeS005G034082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P08LogY ^ 2) 2 q11EdgeS005G034082P08LogP2 q11EdgeS005G034082P08LogP3 q11EdgeS005G034082P08LogP2_exact hBridge19
theorem q11EdgeS005G034082P08LogP4_exact : (q11EdgeS005G034082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G034082P08LogP4 := by
  have hBridge1 : q11EdgeS005G034082P08LogP4 = N3.frac (7268861734854838180267362709027668760883923740279635764692041159988468681226464313761) (471215515652227838390230418599675015333681752065525878510156138756308144190253623360560646760219041) := by simp only [q11EdgeS005G034082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P08LogP3 = N3.frac (4426900960648205852354357674030519657120790986545813806547144921) (101138075744907736875621902613505258229488110466716898298578734535269617881) := by simp only [q11EdgeS005G034082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P08LogY = N3.frac (-40521293571) (2158501961981) := by simp only [q11EdgeS005G034082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-40521293571 : Int) * (-40521293571 : Int) * (4659130719875826369444361 : Int) = (1641975232667165932041 : Int) * 2158501961981 * 2158501961981 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) = N3.frac (1641975232667165932041) (4659130719875826369444361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P08LogY ^ 2) = (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) := pow_two q11EdgeS005G034082P08LogY
  have hBridge10 : (q11EdgeS005G034082P08LogY ^ 2) = N3.frac (1641975232667165932041) (4659130719875826369444361) := hBridge9.trans hBridge8
  have hInt11 : (101138075744907736875621902613505258229488110466716898298578734535269617881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (471215515652227838390230418599675015333681752065525878510156138756308144190253623360560646760219041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4426900960648205852354357674030519657120790986545813806547144921 : Int) * (1641975232667165932041 : Int) * (471215515652227838390230418599675015333681752065525878510156138756308144190253623360560646760219041 : Int) = (7268861734854838180267362709027668760883923740279635764692041159988468681226464313761 : Int) * 101138075744907736875621902613505258229488110466716898298578734535269617881 * 4659130719875826369444361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P08LogP3 * (q11EdgeS005G034082P08LogY ^ 2)) = N3.frac (7268861734854838180267362709027668760883923740279635764692041159988468681226464313761) (471215515652227838390230418599675015333681752065525878510156138756308144190253623360560646760219041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (471215515652227838390230418599675015333681752065525878510156138756308144190253623360560646760219041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (471215515652227838390230418599675015333681752065525878510156138756308144190253623360560646760219041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7268861734854838180267362709027668760883923740279635764692041159988468681226464313761 : Int) * 471215515652227838390230418599675015333681752065525878510156138756308144190253623360560646760219041 = (7268861734854838180267362709027668760883923740279635764692041159988468681226464313761 : Int) * 471215515652227838390230418599675015333681752065525878510156138756308144190253623360560646760219041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P08LogP3 * (q11EdgeS005G034082P08LogY ^ 2)) = q11EdgeS005G034082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P08LogY ^ 2) 3 q11EdgeS005G034082P08LogP3 q11EdgeS005G034082P08LogP4 q11EdgeS005G034082P08LogP3_exact hBridge19
theorem q11EdgeS005G034082P08LogP5_exact : (q11EdgeS005G034082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G034082P08LogP5 := by
  have hBridge1 : q11EdgeS005G034082P08LogP5 = N3.frac (11935290938313732321578549036560162324412984522228505224802541701148378380019999290650230950437383027116201) (2195454684657423016930433224994748754448377298717321323257928356846616055157341066745414241780543060478236824878709822277801) := by simp only [q11EdgeS005G034082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P08LogP4 = N3.frac (7268861734854838180267362709027668760883923740279635764692041159988468681226464313761) (471215515652227838390230418599675015333681752065525878510156138756308144190253623360560646760219041) := by simp only [q11EdgeS005G034082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P08LogY = N3.frac (-40521293571) (2158501961981) := by simp only [q11EdgeS005G034082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-40521293571 : Int) * (-40521293571 : Int) * (4659130719875826369444361 : Int) = (1641975232667165932041 : Int) * 2158501961981 * 2158501961981 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) = N3.frac (1641975232667165932041) (4659130719875826369444361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P08LogY ^ 2) = (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) := pow_two q11EdgeS005G034082P08LogY
  have hBridge10 : (q11EdgeS005G034082P08LogY ^ 2) = N3.frac (1641975232667165932041) (4659130719875826369444361) := hBridge9.trans hBridge8
  have hInt11 : (471215515652227838390230418599675015333681752065525878510156138756308144190253623360560646760219041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2195454684657423016930433224994748754448377298717321323257928356846616055157341066745414241780543060478236824878709822277801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7268861734854838180267362709027668760883923740279635764692041159988468681226464313761 : Int) * (1641975232667165932041 : Int) * (2195454684657423016930433224994748754448377298717321323257928356846616055157341066745414241780543060478236824878709822277801 : Int) = (11935290938313732321578549036560162324412984522228505224802541701148378380019999290650230950437383027116201 : Int) * 471215515652227838390230418599675015333681752065525878510156138756308144190253623360560646760219041 * 4659130719875826369444361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P08LogP4 * (q11EdgeS005G034082P08LogY ^ 2)) = N3.frac (11935290938313732321578549036560162324412984522228505224802541701148378380019999290650230950437383027116201) (2195454684657423016930433224994748754448377298717321323257928356846616055157341066745414241780543060478236824878709822277801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2195454684657423016930433224994748754448377298717321323257928356846616055157341066745414241780543060478236824878709822277801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2195454684657423016930433224994748754448377298717321323257928356846616055157341066745414241780543060478236824878709822277801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11935290938313732321578549036560162324412984522228505224802541701148378380019999290650230950437383027116201 : Int) * 2195454684657423016930433224994748754448377298717321323257928356846616055157341066745414241780543060478236824878709822277801 = (11935290938313732321578549036560162324412984522228505224802541701148378380019999290650230950437383027116201 : Int) * 2195454684657423016930433224994748754448377298717321323257928356846616055157341066745414241780543060478236824878709822277801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P08LogP4 * (q11EdgeS005G034082P08LogY ^ 2)) = q11EdgeS005G034082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P08LogY ^ 2) 4 q11EdgeS005G034082P08LogP4 q11EdgeS005G034082P08LogP5 q11EdgeS005G034082P08LogP4_exact hBridge19
theorem q11EdgeS005G034082P08LogP6_exact : (q11EdgeS005G034082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G034082P08LogP6 := by
  have hBridge1 : q11EdgeS005G034082P08LogP6 = N3.frac (19597452115388007820550419321724588418954752806435800850483453334616409221189550041847024914664822686402448351828526216576096241) (10228910365382694675301363773495536541807757656123797513337798444475857097545490474536065753327815466116028163148065838814312273659049134471754930161) := by simp only [q11EdgeS005G034082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P08LogP5 = N3.frac (11935290938313732321578549036560162324412984522228505224802541701148378380019999290650230950437383027116201) (2195454684657423016930433224994748754448377298717321323257928356846616055157341066745414241780543060478236824878709822277801) := by simp only [q11EdgeS005G034082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P08LogY = N3.frac (-40521293571) (2158501961981) := by simp only [q11EdgeS005G034082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-40521293571 : Int) * (-40521293571 : Int) * (4659130719875826369444361 : Int) = (1641975232667165932041 : Int) * 2158501961981 * 2158501961981 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) = N3.frac (1641975232667165932041) (4659130719875826369444361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P08LogY ^ 2) = (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) := pow_two q11EdgeS005G034082P08LogY
  have hBridge10 : (q11EdgeS005G034082P08LogY ^ 2) = N3.frac (1641975232667165932041) (4659130719875826369444361) := hBridge9.trans hBridge8
  have hInt11 : (2195454684657423016930433224994748754448377298717321323257928356846616055157341066745414241780543060478236824878709822277801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10228910365382694675301363773495536541807757656123797513337798444475857097545490474536065753327815466116028163148065838814312273659049134471754930161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11935290938313732321578549036560162324412984522228505224802541701148378380019999290650230950437383027116201 : Int) * (1641975232667165932041 : Int) * (10228910365382694675301363773495536541807757656123797513337798444475857097545490474536065753327815466116028163148065838814312273659049134471754930161 : Int) = (19597452115388007820550419321724588418954752806435800850483453334616409221189550041847024914664822686402448351828526216576096241 : Int) * 2195454684657423016930433224994748754448377298717321323257928356846616055157341066745414241780543060478236824878709822277801 * 4659130719875826369444361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P08LogP5 * (q11EdgeS005G034082P08LogY ^ 2)) = N3.frac (19597452115388007820550419321724588418954752806435800850483453334616409221189550041847024914664822686402448351828526216576096241) (10228910365382694675301363773495536541807757656123797513337798444475857097545490474536065753327815466116028163148065838814312273659049134471754930161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10228910365382694675301363773495536541807757656123797513337798444475857097545490474536065753327815466116028163148065838814312273659049134471754930161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10228910365382694675301363773495536541807757656123797513337798444475857097545490474536065753327815466116028163148065838814312273659049134471754930161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19597452115388007820550419321724588418954752806435800850483453334616409221189550041847024914664822686402448351828526216576096241 : Int) * 10228910365382694675301363773495536541807757656123797513337798444475857097545490474536065753327815466116028163148065838814312273659049134471754930161 = (19597452115388007820550419321724588418954752806435800850483453334616409221189550041847024914664822686402448351828526216576096241 : Int) * 10228910365382694675301363773495536541807757656123797513337798444475857097545490474536065753327815466116028163148065838814312273659049134471754930161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P08LogP5 * (q11EdgeS005G034082P08LogY ^ 2)) = q11EdgeS005G034082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P08LogY ^ 2) 5 q11EdgeS005G034082P08LogP5 q11EdgeS005G034082P08LogP6 q11EdgeS005G034082P08LogP5_exact hBridge19
def q11EdgeS005G034082P08LogPositive : QI := ⟨((720836539349 : Rat) / 1099511627776), ((720836539351 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082P08LogPositive_exact : logPos q11EdgeS005G034082P08LogArgument q11EdgeS005G034082P08LogK = q11EdgeS005G034082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G034082P08LogArgument q11EdgeS005G034082P08LogK q11EdgeS005G034082P08LogDown q11EdgeS005G034082P08LogUp q11EdgeS005G034082P08LogY q11EdgeS005G034082P08LogH0 q11EdgeS005G034082P08LogP6 q11EdgeS005G034082P08LogPositive
    q11EdgeS005G034082P08LogDown_exact q11EdgeS005G034082P08LogUp_exact q11EdgeS005G034082P08LogY_exact q11EdgeS005G034082P08LogH0_exact q11EdgeS005G034082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P08LogDown = N3.frac (1058990334205) (1099511627776) := by simp only [q11EdgeS005G034082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082P08LogUp = N3.frac (529495167103) (549755813888) := by simp only [q11EdgeS005G034082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082P08LogY = N3.frac (-40521293571) (2158501961981) := by simp only [q11EdgeS005G034082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G034082P08LogH0 = N3.frac (76849942654629454898932717991730974810758096960752921878980758629559203202769027595011569346289446180715969893409129947667012) (76840913963009805592565162874816206405693205455106246314027492489631561930506937336089498462319007116738288870754843779723035) := by simp only [q11EdgeS005G034082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082P08LogP6 = N3.frac (19597452115388007820550419321724588418954752806435800850483453334616409221189550041847024914664822686402448351828526216576096241) (10228910365382694675301363773495536541807757656123797513337798444475857097545490474536065753327815466116028163148065838814312273659049134471754930161) := by simp only [q11EdgeS005G034082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1058990334205 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G034082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2158501961981 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-40521293571 : Int) * 1 < (0 : Int) * 2158501961981 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G034082P08LogY) = N3.frac (40521293571) (2158501961981) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-40521293571) (2158501961981))
  have hInt18 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (76840913963009805592565162874816206405693205455106246314027492489631561930506937336089498462319007116738288870754843779723035 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (165861263549569883431493290371881603821464244023207764683636591980843468726820732217880604029125859460587498432829067230991324832279932335 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-40521293571 : Int) * (76849942654629454898932717991730974810758096960752921878980758629559203202769027595011569346289446180715969893409129947667012 : Int) * (165861263549569883431493290371881603821464244023207764683636591980843468726820732217880604029125859460587498432829067230991324832279932335 : Int) = (-3114059087222755204183356800319884380760735016011952012654208254688660111304247207283663896622419208227796535018828932621102859804379852 : Int) * 2158501961981 * 76840913963009805592565162874816206405693205455106246314027492489631561930506937336089498462319007116738288870754843779723035 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogH0) = N3.frac (-3114059087222755204183356800319884380760735016011952012654208254688660111304247207283663896622419208227796535018828932621102859804379852) (165861263549569883431493290371881603821464244023207764683636591980843468726820732217880604029125859460587498432829067230991324832279932335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (165861263549569883431493290371881603821464244023207764683636591980843468726820732217880604029125859460587498432829067230991324832279932335 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (165861263549569883431493290371881603821464244023207764683636591980843468726820732217880604029125859460587498432829067230991324832279932335 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-3114059087222755204183356800319884380760735016011952012654208254688660111304247207283663896622419208227796535018828932621102859804379852 : Int) * (165861263549569883431493290371881603821464244023207764683636591980843468726820732217880604029125859460587498432829067230991324832279932335 : Int) = (-6228118174445510408366713600639768761521470032023904025308416509377320222608494414567327793244838416455593070037657865242205719608759704 : Int) * 1 * 165861263549569883431493290371881603821464244023207764683636591980843468726820732217880604029125859460587498432829067230991324832279932335 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogH0)) = N3.frac (-6228118174445510408366713600639768761521470032023904025308416509377320222608494414567327793244838416455593070037657865242205719608759704) (165861263549569883431493290371881603821464244023207764683636591980843468726820732217880604029125859460587498432829067230991324832279932335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10228910365382694675301363773495536541807757656123797513337798444475857097545490474536065753327815466116028163148065838814312273659049134471754930161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22079123092606334040542675447535113312038324733269390851964006958408267436238525288685044649302912463472162815946151674486055545436266542612162916780728132208941 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40521293571 : Int) * (19597452115388007820550419321724588418954752806435800850483453334616409221189550041847024914664822686402448351828526216576096241 : Int) * (22079123092606334040542675447535113312038324733269390851964006958408267436238525288685044649302912463472162815946151674486055545436266542612162916780728132208941 : Int) = (794114110411252431469367428142752745333612279435321224426931489849870414725693231083078631640084503142374479517608805474149922242710566611 : Int) * 2158501961981 * 10228910365382694675301363773495536541807757656123797513337798444475857097545490474536065753327815466116028163148065838814312273659049134471754930161 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G034082P08LogY) * q11EdgeS005G034082P08LogP6) = N3.frac (794114110411252431469367428142752745333612279435321224426931489849870414725693231083078631640084503142374479517608805474149922242710566611) (22079123092606334040542675447535113312038324733269390851964006958408267436238525288685044649302912463472162815946151674486055545436266542612162916780728132208941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2158501961981 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-40521293571 : Int) * (-40521293571 : Int) * (4659130719875826369444361 : Int) = (1641975232667165932041 : Int) * 2158501961981 * 2158501961981 := by decide +kernel
  have hBridge37 : (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) = N3.frac (1641975232667165932041) (4659130719875826369444361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G034082P08LogY ^ 2) = (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogY) := pow_two q11EdgeS005G034082P08LogY
  have hBridge39 : (q11EdgeS005G034082P08LogY ^ 2) = N3.frac (1641975232667165932041) (4659130719875826369444361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4659130719875826369444361 - (1641975232667165932041 : Int) * 1) * (4659130719875826369444361 : Int) = (4657488744643159203512320 : Int) * 1 * 4659130719875826369444361 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G034082P08LogY ^ 2)) = N3.frac (4657488744643159203512320) (4659130719875826369444361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (22079123092606334040542675447535113312038324733269390851964006958408267436238525288685044649302912463472162815946151674486055545436266542612162916780728132208941 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4659130719875826369444361 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (22071341947268983322333155850882283323262476873830186272463272259217376538966849903666864044480801364668798662616635612200903499446178794576253792329890969681920 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4657488744643159203512320 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (794114110411252431469367428142752745333612279435321224426931489849870414725693231083078631640084503142374479517608805474149922242710566611 : Int) * 4659130719875826369444361 * (22071341947268983322333155850882283323262476873830186272463272259217376538966849903666864044480801364668798662616635612200903499446178794576253792329890969681920 : Int) = (794114110411252431469367428142752745333612279435321224426931489849870414725693231083078631640084503142374479517608805474149922242710566611 : Int) * 22079123092606334040542675447535113312038324733269390851964006958408267436238525288685044649302912463472162815946151674486055545436266542612162916780728132208941 * (4657488744643159203512320 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G034082P08LogY) * q11EdgeS005G034082P08LogP6) / ((1 : Rat) - (q11EdgeS005G034082P08LogY ^ 2))) = N3.frac (794114110411252431469367428142752745333612279435321224426931489849870414725693231083078631640084503142374479517608805474149922242710566611) (22071341947268983322333155850882283323262476873830186272463272259217376538966849903666864044480801364668798662616635612200903499446178794576253792329890969681920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (22071341947268983322333155850882283323262476873830186272463272259217376538966849903666864044480801364668798662616635612200903499446178794576253792329890969681920 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (11035670973634491661166577925441141661631238436915093136231636129608688269483424951833432022240400682334399331308317806100451749723089397288126896164945484840960 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (794114110411252431469367428142752745333612279435321224426931489849870414725693231083078631640084503142374479517608805474149922242710566611 : Int) * (11035670973634491661166577925441141661631238436915093136231636129608688269483424951833432022240400682334399331308317806100451749723089397288126896164945484840960 : Int) = (794114110411252431469367428142752745333612279435321224426931489849870414725693231083078631640084503142374479517608805474149922242710566611 : Int) * 1 * 22071341947268983322333155850882283323262476873830186272463272259217376538966849903666864044480801364668798662616635612200903499446178794576253792329890969681920 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G034082P08LogY) * q11EdgeS005G034082P08LogP6) / ((1 : Rat) - (q11EdgeS005G034082P08LogY ^ 2)))) = N3.frac (794114110411252431469367428142752745333612279435321224426931489849870414725693231083078631640084503142374479517608805474149922242710566611) (11035670973634491661166577925441141661631238436915093136231636129608688269483424951833432022240400682334399331308317806100451749723089397288126896164945484840960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G034082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G034082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G034082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G034082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((529495167103 : Int) * 1099511627776 - (1058990334205 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G034082P08LogUp - q11EdgeS005G034082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1058990334205 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1058990334205 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1058990334205 : Int) = (1 : Int) * 1099511627776 * (1058990334205 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082P08LogUp - q11EdgeS005G034082P08LogDown) / q11EdgeS005G034082P08LogDown) = N3.frac (1) (1058990334205) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (165861263549569883431493290371881603821464244023207764683636591980843468726820732217880604029125859460587498432829067230991324832279932335 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (11035670973634491661166577925441141661631238436915093136231636129608688269483424951833432022240400682334399331308317806100451749723089397288126896164945484840960 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (15449939363088288325633209095617598326283733811681130390724290581452163577276794932566804831136560955268159063831644928540632449612325156203377654630923678777344 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-6228118174445510408366713600639768761521470032023904025308416509377320222608494414567327793244838416455593070037657865242205719608759704 : Int) * 11035670973634491661166577925441141661631238436915093136231636129608688269483424951833432022240400682334399331308317806100451749723089397288126896164945484840960 - (794114110411252431469367428142752745333612279435321224426931489849870414725693231083078631640084503142374479517608805474149922242710566611 : Int) * 165861263549569883431493290371881603821464244023207764683636591980843468726820732217880604029125859460587498432829067230991324832279932335) * (15449939363088288325633209095617598326283733811681130390724290581452163577276794932566804831136560955268159063831644928540632449612325156203377654630923678777344 : Int) = (-580147805955749293856307579025709716385661827741977145881423039942429027460033790113130806027537013574615140771723160400897616812280046633409209357402108464321 : Int) * 165861263549569883431493290371881603821464244023207764683636591980843468726820732217880604029125859460587498432829067230991324832279932335 * 11035670973634491661166577925441141661631238436915093136231636129608688269483424951833432022240400682334399331308317806100451749723089397288126896164945484840960 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P08LogY) * q11EdgeS005G034082P08LogP6) / ((1 : Rat) - (q11EdgeS005G034082P08LogY ^ 2))))) = N3.frac (-580147805955749293856307579025709716385661827741977145881423039942429027460033790113130806027537013574615140771723160400897616812280046633409209357402108464321) (15449939363088288325633209095617598326283733811681130390724290581452163577276794932566804831136560955268159063831644928540632449612325156203377654630923678777344) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G034082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15449939363088288325633209095617598326283733811681130390724290581452163577276794932566804831136560955268159063831644928540632449612325156203377654630923678777344 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (7367105180305618441406826541718291438238016992416920848238129893041688717497251001628305831497459867128448039928266968031231140905535295583428218188726272000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-580147805955749293856307579025709716385661827741977145881423039942429027460033790113130806027537013574615140771723160400897616812280046633409209357402108464321 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15449939363088288325633209095617598326283733811681130390724290581452163577276794932566804831136560955268159063831644928540632449612325156203377654630923678777344) * (7367105180305618441406826541718291438238016992416920848238129893041688717497251001628305831497459867128448039928266968031231140905535295583428218188726272000000000000000000000 : Int) = (4829852153487689460383240001267230530427400101288230942047725915749613503168649326465698553588544649439538725849882097141040207939509639686138911109995717085951406354623700299 : Int) * 15449939363088288325633209095617598326283733811681130390724290581452163577276794932566804831136560955268159063831644928540632449612325156203377654630923678777344 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P08LogY) * q11EdgeS005G034082P08LogP6) / ((1 : Rat) - (q11EdgeS005G034082P08LogY ^ 2))))) + ((q11EdgeS005G034082P08LogK : Rat) * L2.lo)) = N3.frac (4829852153487689460383240001267230530427400101288230942047725915749613503168649326465698553588544649439538725849882097141040207939509639686138911109995717085951406354623700299) (7367105180305618441406826541718291438238016992416920848238129893041688717497251001628305831497459867128448039928266968031231140905535295583428218188726272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (165861263549569883431493290371881603821464244023207764683636591980843468726820732217880604029125859460587498432829067230991324832279932335 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (11035670973634491661166577925441141661631238436915093136231636129608688269483424951833432022240400682334399331308317806100451749723089397288126896164945484840960 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (77249696815441441628166045478087991631418669058405651953621452907260817886383974662834024155682804776340795319158224642703162248061625781016888273154618393886720 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-6228118174445510408366713600639768761521470032023904025308416509377320222608494414567327793244838416455593070037657865242205719608759704 : Int) * 11035670973634491661166577925441141661631238436915093136231636129608688269483424951833432022240400682334399331308317806100451749723089397288126896164945484840960 + (794114110411252431469367428142752745333612279435321224426931489849870414725693231083078631640084503142374479517608805474149922242710566611 : Int) * 165861263549569883431493290371881603821464244023207764683636591980843468726820732217880604029125859460587498432829067230991324832279932335) * (77249696815441441628166045478087991631418669058405651953621452907260817886383974662834024155682804776340795319158224642703162248061625781016888273154618393886720 : Int) = (-2900739029778746469270420297582791047887737994715887190972444627800050640158191909707755844331525362637912603015654618960494841348153709890407947875612594389051 : Int) * 165861263549569883431493290371881603821464244023207764683636591980843468726820732217880604029125859460587498432829067230991324832279932335 * 11035670973634491661166577925441141661631238436915093136231636129608688269483424951833432022240400682334399331308317806100451749723089397288126896164945484840960 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P08LogY) * q11EdgeS005G034082P08LogP6) / ((1 : Rat) - (q11EdgeS005G034082P08LogY ^ 2))))) = N3.frac (-2900739029778746469270420297582791047887737994715887190972444627800050640158191909707755844331525362637912603015654618960494841348153709890407947875612594389051) (77249696815441441628166045478087991631418669058405651953621452907260817886383974662834024155682804776340795319158224642703162248061625781016888273154618393886720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (77249696815441441628166045478087991631418669058405651953621452907260817886383974662834024155682804776340795319158224642703162248061625781016888273154618393886720 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1058990334205 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (77249696815441441628166045478087991631418669058405651953621452907260817886383974662834024155682804776340795319158224642703162248061625781016888273154618393886720 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-2900739029778746469270420297582791047887737994715887190972444627800050640158191909707755844331525362637912603015654618960494841348153709890407947875612594389051 : Int) * 1058990334205 + (1 : Int) * 77249696815441441628166045478087991631418669058405651953621452907260817886383974662834024155682804776340795319158224642703162248061625781016888273154618393886720) * (77249696815441441628166045478087991631418669058405651953621452907260817886383974662834024155682804776340795319158224642703162248061625781016888273154618393886720 : Int) = (-2900739029705799914122271610304219943776054086476812113758949248412711586190154169504041918911434918786359691875700391072832546664987704866217996439230599774267 : Int) * 77249696815441441628166045478087991631418669058405651953621452907260817886383974662834024155682804776340795319158224642703162248061625781016888273154618393886720 * 1058990334205 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P08LogY) * q11EdgeS005G034082P08LogP6) / ((1 : Rat) - (q11EdgeS005G034082P08LogY ^ 2))))) + ((q11EdgeS005G034082P08LogUp - q11EdgeS005G034082P08LogDown) / q11EdgeS005G034082P08LogDown)) = N3.frac (-2900739029705799914122271610304219943776054086476812113758949248412711586190154169504041918911434918786359691875700391072832546664987704866217996439230599774267) (77249696815441441628166045478087991631418669058405651953621452907260817886383974662834024155682804776340795319158224642703162248061625781016888273154618393886720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G034082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (77249696815441441628166045478087991631418669058405651953621452907260817886383974662834024155682804776340795319158224642703162248061625781016888273154618393886720 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (7367105180305618441406826541718291438238016992416920848238129893041688717497251001628305831497459867128448039928266968031231140905535295583428218188726272000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-2900739029705799914122271610304219943776054086476812113758949248412711586190154169504041918911434918786359691875700391072832546664987704866217996439230599774267 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 77249696815441441628166045478087991631418669058405651953621452907260817886383974662834024155682804776340795319158224642703162248061625781016888273154618393886720) * (7367105180305618441406826541718291438238016992416920848238129893041688717497251001628305831497459867128448039928266968031231140905535295583428218188726272000000000000000000000 : Int) = (4829852153494646186003177514775051621104701612834476670281023704403734826092656383080466861189770895677250635729432860815585146285950026739011684528025651809648581215878832821 : Int) * 77249696815441441628166045478087991631418669058405651953621452907260817886383974662834024155682804776340795319158224642703162248061625781016888273154618393886720 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P08LogY) * q11EdgeS005G034082P08LogP6) / ((1 : Rat) - (q11EdgeS005G034082P08LogY ^ 2))))) + ((q11EdgeS005G034082P08LogUp - q11EdgeS005G034082P08LogDown) / q11EdgeS005G034082P08LogDown)) + ((q11EdgeS005G034082P08LogK : Rat) * L2.hi)) = N3.frac (4829852153494646186003177514775051621104701612834476670281023704403734826092656383080466861189770895677250635729432860815585146285950026739011684528025651809648581215878832821) (7367105180305618441406826541718291438238016992416920848238129893041688717497251001628305831497459867128448039928266968031231140905535295583428218188726272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7367105180305618441406826541718291438238016992416920848238129893041688717497251001628305831497459867128448039928266968031231140905535295583428218188726272000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (720836539349 : Int) * 7367105180305618441406826541718291438238016992416920848238129893041688717497251001628305831497459867128448039928266968031231140905535295583428218188726272000000000000000000000 ≤ (4829852153487689460383240001267230530427400101288230942047725915749613503168649326465698553588544649439538725849882097141040207939509639686138911109995717085951406354623700299 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (4829852153487689460383240001267230530427400101288230942047725915749613503168649326465698553588544649439538725849882097141040207939509639686138911109995717085951406354623700299 : Int) * 1099511627776 < ((720836539349 : Int)+1) * 7367105180305618441406826541718291438238016992416920848238129893041688717497251001628305831497459867128448039928266968031231140905535295583428218188726272000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P08LogY) * q11EdgeS005G034082P08LogP6) / ((1 : Rat) - (q11EdgeS005G034082P08LogY ^ 2))))) + ((q11EdgeS005G034082P08LogK : Rat) * L2.lo))) = N3.frac (720836539349) 1099511627776 := root129_rdn_cert (720836539349 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7367105180305618441406826541718291438238016992416920848238129893041688717497251001628305831497459867128448039928266968031231140905535295583428218188726272000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((720836539351 : Int)-1) * 7367105180305618441406826541718291438238016992416920848238129893041688717497251001628305831497459867128448039928266968031231140905535295583428218188726272000000000000000000000 < (4829852153494646186003177514775051621104701612834476670281023704403734826092656383080466861189770895677250635729432860815585146285950026739011684528025651809648581215878832821 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (4829852153494646186003177514775051621104701612834476670281023704403734826092656383080466861189770895677250635729432860815585146285950026739011684528025651809648581215878832821 : Int) * 1099511627776 ≤ (720836539351 : Int) * 7367105180305618441406826541718291438238016992416920848238129893041688717497251001628305831497459867128448039928266968031231140905535295583428218188726272000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P08LogY) * q11EdgeS005G034082P08LogP6) / ((1 : Rat) - (q11EdgeS005G034082P08LogY ^ 2))))) + ((q11EdgeS005G034082P08LogUp - q11EdgeS005G034082P08LogDown) / q11EdgeS005G034082P08LogDown)) + ((q11EdgeS005G034082P08LogK : Rat) * L2.hi))) = N3.frac (720836539351) 1099511627776 := root129_rup_cert (720836539351 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G034082P08LogPositive.lo = N3.frac (720836539349) (1099511627776) := by simp only [q11EdgeS005G034082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G034082P08LogPositive.hi = N3.frac (720836539351) (1099511627776) := by simp only [q11EdgeS005G034082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (720836539349 : Int) * 1099511627776 = (720836539349 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P08LogY) * q11EdgeS005G034082P08LogP6) / ((1 : Rat) - (q11EdgeS005G034082P08LogY ^ 2))))) + ((q11EdgeS005G034082P08LogK : Rat) * L2.lo))) = q11EdgeS005G034082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (720836539351 : Int) * 1099511627776 = (720836539351 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G034082P08LogY * q11EdgeS005G034082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P08LogY) * q11EdgeS005G034082P08LogP6) / ((1 : Rat) - (q11EdgeS005G034082P08LogY ^ 2))))) + ((q11EdgeS005G034082P08LogUp - q11EdgeS005G034082P08LogDown) / q11EdgeS005G034082P08LogDown)) + ((q11EdgeS005G034082P08LogK : Rat) * L2.hi))) = q11EdgeS005G034082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G034082P08LogValue : QI := ⟨((720836539349 : Rat) / 1099511627776), ((720836539351 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082P08LogValue_exact : logI q11EdgeS005G034082P08LogArgument = q11EdgeS005G034082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G034082P08LogArgument q11EdgeS005G034082P08LogK q11EdgeS005G034082P08LogPositive q11EdgeS005G034082P08LogValue q11EdgeS005G034082P08LogK_exact q11EdgeS005G034082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P08LogArgument = N3.frac (146801648505872521622853707124108750625422558161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (76209439451589562229298702971681882604025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 76209439451589562229298702971681882604025000000 < (146801648505872521622853707124108750625422558161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G034082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082P08LogPositive.lo = N3.frac (720836539349) (1099511627776) := by simp only [q11EdgeS005G034082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G034082P08LogPositive.hi = N3.frac (720836539351) (1099511627776) := by simp only [q11EdgeS005G034082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G034082P08LogValue.lo = N3.frac (720836539349) (1099511627776) := by simp only [q11EdgeS005G034082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G034082P08LogValue.hi = N3.frac (720836539351) (1099511627776) := by simp only [q11EdgeS005G034082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (720836539349 : Int) * 1099511627776 = (720836539349 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082P08LogPositive.lo = q11EdgeS005G034082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (720836539351 : Int) * 1099511627776 = (720836539351 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G034082P08LogPositive.hi = q11EdgeS005G034082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G034082P08AtanMagnitude : Rat := ((373757013012347804711881 : Rat) / 84305063489450000000000)
def q11EdgeS005G034082P08AtanReduced : Rat := ((84305063489450000000000 : Rat) / 373757013012347804711881)
def q11EdgeS005G034082P08AtanRatio : Rat := ((-36536759054547804711881 : Rat) / 1579333115538841218847524)
def q11EdgeS005G034082P08AtanDown : Rat := ((-12718213475 : Rat) / 549755813888)
def q11EdgeS005G034082P08AtanUp : Rat := ((-25436426949 : Rat) / 1099511627776)
def q11EdgeS005G034082P08AtanIndex : Nat := 1
theorem q11EdgeS005G034082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G034082P08AtanArgument = q11EdgeS005G034082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G034082P08AtanArgument = N3.frac (-373757013012347804711881) (84305063489450000000000) := by simp only [q11EdgeS005G034082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-373757013012347804711881 : Int) * 1 < (0 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G034082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G034082P08AtanArgument) = N3.frac (373757013012347804711881) (84305063489450000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-373757013012347804711881) (84305063489450000000000))
  have hBridge8 : q11EdgeS005G034082P08AtanMagnitude = N3.frac (373757013012347804711881) (84305063489450000000000) := by simp only [q11EdgeS005G034082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (373757013012347804711881 : Int) * 84305063489450000000000 = (373757013012347804711881 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G034082P08AtanArgument) = q11EdgeS005G034082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G034082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G034082P08AtanMagnitude = q11EdgeS005G034082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G034082P08AtanMagnitude = N3.frac (373757013012347804711881) (84305063489450000000000) := by simp only [q11EdgeS005G034082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 84305063489450000000000 < (373757013012347804711881 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G034082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (373757013012347804711881 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (373757013012347804711881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 84305063489450000000000 * (373757013012347804711881 : Int) = (84305063489450000000000 : Int) * 1 * (373757013012347804711881 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G034082P08AtanMagnitude) = N3.frac (84305063489450000000000) (373757013012347804711881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G034082P08AtanReduced = N3.frac (84305063489450000000000) (373757013012347804711881) := by simp only [q11EdgeS005G034082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (373757013012347804711881 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (373757013012347804711881 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (84305063489450000000000 : Int) * 373757013012347804711881 = (84305063489450000000000 : Int) * 373757013012347804711881 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G034082P08AtanMagnitude) = q11EdgeS005G034082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G034082P08AtanIndex_exact : atIdx q11EdgeS005G034082P08AtanReduced = q11EdgeS005G034082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G034082P08AtanReduced = N3.frac (84305063489450000000000) (373757013012347804711881) := by simp only [q11EdgeS005G034082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (373757013012347804711881 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 373757013012347804711881 ≤ (84305063489450000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (373757013012347804711881 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (84305063489450000000000 : Int) * 8 < (3 : Int) * 373757013012347804711881 := by decide +kernel
  have hBridge25 : q11EdgeS005G034082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G034082P08AtanIndex]
theorem q11EdgeS005G034082P08AtanRatio_exact : (q11EdgeS005G034082P08AtanReduced - (q11EdgeS005G034082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G034082P08AtanReduced * ((q11EdgeS005G034082P08AtanIndex : Rat) / 4)) = q11EdgeS005G034082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G034082P08AtanReduced = N3.frac (84305063489450000000000) (373757013012347804711881) := by simp only [q11EdgeS005G034082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G034082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G034082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G034082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G034082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (373757013012347804711881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1495028052049391218847524 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((84305063489450000000000 : Int) * 4 - (1 : Int) * 373757013012347804711881) * (1495028052049391218847524 : Int) = (-36536759054547804711881 : Int) * 373757013012347804711881 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082P08AtanReduced - ((q11EdgeS005G034082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-36536759054547804711881) (1495028052049391218847524) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (373757013012347804711881 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (373757013012347804711881 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84305063489450000000000 : Int) * (1 : Int) * (373757013012347804711881 : Int) = (21076265872362500000000 : Int) * 373757013012347804711881 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P08AtanReduced * ((q11EdgeS005G034082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (21076265872362500000000) (373757013012347804711881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (373757013012347804711881 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (373757013012347804711881 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 373757013012347804711881 + (21076265872362500000000 : Int) * 1) * (373757013012347804711881 : Int) = (394833278884710304711881 : Int) * 1 * 373757013012347804711881 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G034082P08AtanReduced * ((q11EdgeS005G034082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (394833278884710304711881) (373757013012347804711881) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1495028052049391218847524 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (373757013012347804711881 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1579333115538841218847524 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (394833278884710304711881 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-36536759054547804711881 : Int) * 373757013012347804711881 * (1579333115538841218847524 : Int) = (-36536759054547804711881 : Int) * 1495028052049391218847524 * (394833278884710304711881 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G034082P08AtanReduced - ((q11EdgeS005G034082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082P08AtanReduced * ((q11EdgeS005G034082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-36536759054547804711881) (1579333115538841218847524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G034082P08AtanRatio = N3.frac (-36536759054547804711881) (1579333115538841218847524) := by simp only [q11EdgeS005G034082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1579333115538841218847524 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1579333115538841218847524 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-36536759054547804711881 : Int) * 1579333115538841218847524 = (-36536759054547804711881 : Int) * 1579333115538841218847524 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G034082P08AtanReduced - ((q11EdgeS005G034082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082P08AtanReduced * ((q11EdgeS005G034082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G034082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G034082P08AtanDown_exact : rdn q11EdgeS005G034082P08AtanRatio = q11EdgeS005G034082P08AtanDown := by
  have hBridge1 : q11EdgeS005G034082P08AtanRatio = N3.frac (-36536759054547804711881) (1579333115538841218847524) := by simp only [q11EdgeS005G034082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1579333115538841218847524 : Nat) := by decide +kernel
  have hInt3 : (-25436426950 : Int) * 1579333115538841218847524 ≤ (-36536759054547804711881 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-36536759054547804711881 : Int) * 1099511627776 < ((-25436426950 : Int)+1) * 1579333115538841218847524 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G034082P08AtanRatio) = N3.frac (-25436426950) 1099511627776 := root129_rdn_cert (-25436426950 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082P08AtanDown = N3.frac (-12718213475) (549755813888) := by simp only [q11EdgeS005G034082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-25436426950 : Int) * 549755813888 = (-12718213475 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G034082P08AtanRatio) = q11EdgeS005G034082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G034082P08AtanUp_exact : rup q11EdgeS005G034082P08AtanRatio = q11EdgeS005G034082P08AtanUp := by
  have hBridge1 : q11EdgeS005G034082P08AtanRatio = N3.frac (-36536759054547804711881) (1579333115538841218847524) := by simp only [q11EdgeS005G034082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1579333115538841218847524 : Nat) := by decide +kernel
  have hInt3 : ((-25436426949 : Int)-1) * 1579333115538841218847524 < (-36536759054547804711881 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-36536759054547804711881 : Int) * 1099511627776 ≤ (-25436426949 : Int) * 1579333115538841218847524 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G034082P08AtanRatio) = N3.frac (-25436426949) 1099511627776 := root129_rup_cert (-25436426949 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082P08AtanUp = N3.frac (-25436426949) (1099511627776) := by simp only [q11EdgeS005G034082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-25436426949 : Int) * 1099511627776 = (-25436426949 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G034082P08AtanRatio) = q11EdgeS005G034082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G034082P08AtanH0 : Rat := ((158840556103096392415684475593778867168442877720067361927127003167071593537357094382193215331198599029247318905926168987 : Rat) / (63 * 2 ^ 390))
def q11EdgeS005G034082P08AtanH1 : Rat := ((175161442596627578636427846037054984419923202126481590340712748873669107376900493509137872718141 : Rat) / (63 * 2 ^ 312))
def q11EdgeS005G034082P08AtanH2 : Rat := ((1738575474828163525575643631033934361399031410455357722159100044631706967 : Rat) / (315 * 2 ^ 234))
def q11EdgeS005G034082P08AtanH3 : Rat := ((821752613032752809098250916069582968880999653549 : Rat) / (63 * 2 ^ 156))
def q11EdgeS005G034082P08AtanH4 : Rat := ((302099111577660835114669 : Rat) / (9 * 2 ^ 78))
def q11EdgeS005G034082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082P08AtanP1 : Rat := ((161752953995671575625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G034082P08AtanP2 : Rat := ((26164018126325845142375027757570094140625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G034082P08AtanP3 : Rat := ((4232107220329501644519780698312227173767017170000674072265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G034082P08AtanP4 : Rat := ((684555844514707388298844728934443555731657169556858695490499879985424957275390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G034082P08AtanP5 : Rat := ((110728930025255568299517000186970208176799065227410189104321419398296181523154737067852115631103515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G034082P08AtanP6 : Rat := ((17910731524365100977656645986028876798256041658500998473915066572504805678732315094244130547659360805935919284820556640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G034082P08AtanH6_exact : hsum (-q11EdgeS005G034082P08AtanDown ^ 2) 6 0 = q11EdgeS005G034082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G034082P08AtanDown = N3.frac (-12718213475) (549755813888) := by simp only [q11EdgeS005G034082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12718213475 : Int) * (-12718213475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161752953995671575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P08AtanDown ^ 2) = (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) := pow_two q11EdgeS005G034082P08AtanDown
  have hBridge8 : (q11EdgeS005G034082P08AtanDown ^ 2) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P08AtanDown ^ 2)) = N3.frac (-161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G034082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G034082P08AtanH5_exact : hsum (-q11EdgeS005G034082P08AtanDown ^ 2) 5 1 = q11EdgeS005G034082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G034082P08AtanDown = N3.frac (-12718213475) (549755813888) := by simp only [q11EdgeS005G034082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12718213475 : Int) * (-12718213475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161752953995671575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P08AtanDown ^ 2) = (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) := pow_two q11EdgeS005G034082P08AtanDown
  have hBridge8 : (q11EdgeS005G034082P08AtanDown ^ 2) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P08AtanDown ^ 2)) = N3.frac (-161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-161752953995671575625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P08AtanDown ^ 2)) * q11EdgeS005G034082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082P08AtanDown ^ 2)) * q11EdgeS005G034082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082P08AtanDown ^ 2)) * q11EdgeS005G034082P08AtanH6)) = q11EdgeS005G034082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P08AtanDown ^ 2) 5 0 q11EdgeS005G034082P08AtanH6 q11EdgeS005G034082P08AtanH5 q11EdgeS005G034082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b9c87eba48898985 : q11EdgeS005G034082P08AtanH4 = N3.frac (302099111577660835114669) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G034082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P08AtanH4_exact : hsum (-q11EdgeS005G034082P08AtanDown ^ 2) 4 2 = q11EdgeS005G034082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G034082P08AtanDown = N3.frac (-12718213475) (549755813888) := by simp only [q11EdgeS005G034082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12718213475 : Int) * (-12718213475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161752953995671575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P08AtanDown ^ 2) = (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) := pow_two q11EdgeS005G034082P08AtanDown
  have hBridge8 : (q11EdgeS005G034082P08AtanDown ^ 2) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P08AtanDown ^ 2)) = N3.frac (-161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P08AtanH4 = N3.frac (302099111577660835114669) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b9c87eba48898985
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-161752953995671575625 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-14704813999606506875 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P08AtanDown ^ 2)) * q11EdgeS005G034082P08AtanH5) = N3.frac (-14704813999606506875) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-14704813999606506875 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302099111577660835114669 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082P08AtanDown ^ 2)) * q11EdgeS005G034082P08AtanH5)) = N3.frac (302099111577660835114669) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302099111577660835114669 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302099111577660835114669 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082P08AtanDown ^ 2)) * q11EdgeS005G034082P08AtanH5)) = q11EdgeS005G034082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P08AtanDown ^ 2) 4 1 q11EdgeS005G034082P08AtanH5 q11EdgeS005G034082P08AtanH4 q11EdgeS005G034082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eed92f076d1e27b1 : q11EdgeS005G034082P08AtanH3 = N3.frac (821752613032752809098250916069582968880999653549) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G034082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P08AtanH3_exact : hsum (-q11EdgeS005G034082P08AtanDown ^ 2) 3 3 = q11EdgeS005G034082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G034082P08AtanDown = N3.frac (-12718213475) (549755813888) := by simp only [q11EdgeS005G034082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12718213475 : Int) * (-12718213475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161752953995671575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P08AtanDown ^ 2) = (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) := pow_two q11EdgeS005G034082P08AtanDown
  have hBridge8 : (q11EdgeS005G034082P08AtanDown ^ 2) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P08AtanDown ^ 2)) = N3.frac (-161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P08AtanH3 = N3.frac (821752613032752809098250916069582968880999653549) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_eed92f076d1e27b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P08AtanH4 = N3.frac (302099111577660835114669) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b9c87eba48898985
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-161752953995671575625 : Int) * (302099111577660835114669 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-48865423697154627331686047618032810780343125 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P08AtanDown ^ 2)) * q11EdgeS005G034082P08AtanH4) = N3.frac (-48865423697154627331686047618032810780343125) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-48865423697154627331686047618032810780343125 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821752613032752809098250916069582968880999653549 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082P08AtanDown ^ 2)) * q11EdgeS005G034082P08AtanH4)) = N3.frac (821752613032752809098250916069582968880999653549) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821752613032752809098250916069582968880999653549 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821752613032752809098250916069582968880999653549 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082P08AtanDown ^ 2)) * q11EdgeS005G034082P08AtanH4)) = q11EdgeS005G034082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P08AtanDown ^ 2) 3 2 q11EdgeS005G034082P08AtanH4 q11EdgeS005G034082P08AtanH3 q11EdgeS005G034082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_84a764a1928edbdc : q11EdgeS005G034082P08AtanH2 = N3.frac (1738575474828163525575643631033934361399031410455357722159100044631706967) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G034082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P08AtanH2_exact : hsum (-q11EdgeS005G034082P08AtanDown ^ 2) 2 4 = q11EdgeS005G034082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G034082P08AtanDown = N3.frac (-12718213475) (549755813888) := by simp only [q11EdgeS005G034082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12718213475 : Int) * (-12718213475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161752953995671575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P08AtanDown ^ 2) = (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) := pow_two q11EdgeS005G034082P08AtanDown
  have hBridge8 : (q11EdgeS005G034082P08AtanDown ^ 2) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P08AtanDown ^ 2)) = N3.frac (-161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P08AtanH2 = N3.frac (1738575474828163525575643631033934361399031410455357722159100044631706967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84a764a1928edbdc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P08AtanH3 = N3.frac (821752613032752809098250916069582968880999653549) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_eed92f076d1e27b1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-161752953995671575625 : Int) * (821752613032752809098250916069582968880999653549 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-132920912611709771582969251975210523729610106315937948371211953143125 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P08AtanDown ^ 2)) * q11EdgeS005G034082P08AtanH3) = N3.frac (-132920912611709771582969251975210523729610106315937948371211953143125) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-132920912611709771582969251975210523729610106315937948371211953143125 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1738575474828163525575643631033934361399031410455357722159100044631706967 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082P08AtanDown ^ 2)) * q11EdgeS005G034082P08AtanH3)) = N3.frac (1738575474828163525575643631033934361399031410455357722159100044631706967) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1738575474828163525575643631033934361399031410455357722159100044631706967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1738575474828163525575643631033934361399031410455357722159100044631706967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082P08AtanDown ^ 2)) * q11EdgeS005G034082P08AtanH3)) = q11EdgeS005G034082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P08AtanDown ^ 2) 2 3 q11EdgeS005G034082P08AtanH3 q11EdgeS005G034082P08AtanH2 q11EdgeS005G034082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3bf76777d7a60a67 : q11EdgeS005G034082P08AtanH1 = N3.frac (175161442596627578636427846037054984419923202126481590340712748873669107376900493509137872718141) (((63 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G034082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P08AtanH1_exact : hsum (-q11EdgeS005G034082P08AtanDown ^ 2) 1 5 = q11EdgeS005G034082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G034082P08AtanDown = N3.frac (-12718213475) (549755813888) := by simp only [q11EdgeS005G034082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12718213475 : Int) * (-12718213475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161752953995671575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P08AtanDown ^ 2) = (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) := pow_two q11EdgeS005G034082P08AtanDown
  have hBridge8 : (q11EdgeS005G034082P08AtanDown ^ 2) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P08AtanDown ^ 2)) = N3.frac (-161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P08AtanH1 = N3.frac (175161442596627578636427846037054984419923202126481590340712748873669107376900493509137872718141) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3bf76777d7a60a67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P08AtanH2 = N3.frac (1738575474828163525575643631033934361399031410455357722159100044631706967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84a764a1928edbdc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-161752953995671575625 : Int) * (1738575474828163525575643631033934361399031410455357722159100044631706967 : Int) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (-56243943759576560038778297166087481079903223087582194005508017997354503542676609933235975875 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P08AtanDown ^ 2)) * q11EdgeS005G034082P08AtanH2) = N3.frac (-56243943759576560038778297166087481079903223087582194005508017997354503542676609933235975875) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 312 : Nat) : Int) + (-56243943759576560038778297166087481079903223087582194005508017997354503542676609933235975875 : Int) * 3) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (175161442596627578636427846037054984419923202126481590340712748873669107376900493509137872718141 : Int) * 3 * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082P08AtanDown ^ 2)) * q11EdgeS005G034082P08AtanH2)) = N3.frac (175161442596627578636427846037054984419923202126481590340712748873669107376900493509137872718141) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (175161442596627578636427846037054984419923202126481590340712748873669107376900493509137872718141 : Int) * ((63 * 2 ^ 312 : Nat) : Int) = (175161442596627578636427846037054984419923202126481590340712748873669107376900493509137872718141 : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082P08AtanDown ^ 2)) * q11EdgeS005G034082P08AtanH2)) = q11EdgeS005G034082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P08AtanDown ^ 2) 1 4 q11EdgeS005G034082P08AtanH2 q11EdgeS005G034082P08AtanH1 q11EdgeS005G034082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b8f4640d84c499f9 : q11EdgeS005G034082P08AtanH0 = N3.frac (158840556103096392415684475593778867168442877720067361927127003167071593537357094382193215331198599029247318905926168987) (((63 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G034082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P08AtanH0_exact : hsum (-q11EdgeS005G034082P08AtanDown ^ 2) 0 6 = q11EdgeS005G034082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G034082P08AtanDown = N3.frac (-12718213475) (549755813888) := by simp only [q11EdgeS005G034082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12718213475 : Int) * (-12718213475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161752953995671575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P08AtanDown ^ 2) = (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) := pow_two q11EdgeS005G034082P08AtanDown
  have hBridge8 : (q11EdgeS005G034082P08AtanDown ^ 2) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P08AtanDown ^ 2)) = N3.frac (-161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P08AtanH0 = N3.frac (158840556103096392415684475593778867168442877720067361927127003167071593537357094382193215331198599029247318905926168987) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b8f4640d84c499f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P08AtanH1 = N3.frac (175161442596627578636427846037054984419923202126481590340712748873669107376900493509137872718141) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3bf76777d7a60a67
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-161752953995671575625 : Int) * (175161442596627578636427846037054984419923202126481590340712748873669107376900493509137872718141 : Int) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (-28332880766147768224614090000183693638631018449319038040515838847156645319658803029106208497380834485005150990913125 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P08AtanDown ^ 2)) * q11EdgeS005G034082P08AtanH1) = N3.frac (-28332880766147768224614090000183693638631018449319038040515838847156645319658803029106208497380834485005150990913125) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 390 : Nat) : Int) + (-28332880766147768224614090000183693638631018449319038040515838847156645319658803029106208497380834485005150990913125 : Int) * 1) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (158840556103096392415684475593778867168442877720067361927127003167071593537357094382193215331198599029247318905926168987 : Int) * 1 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082P08AtanDown ^ 2)) * q11EdgeS005G034082P08AtanH1)) = N3.frac (158840556103096392415684475593778867168442877720067361927127003167071593537357094382193215331198599029247318905926168987) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (158840556103096392415684475593778867168442877720067361927127003167071593537357094382193215331198599029247318905926168987 : Int) * ((63 * 2 ^ 390 : Nat) : Int) = (158840556103096392415684475593778867168442877720067361927127003167071593537357094382193215331198599029247318905926168987 : Int) * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082P08AtanDown ^ 2)) * q11EdgeS005G034082P08AtanH1)) = q11EdgeS005G034082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P08AtanDown ^ 2) 0 5 q11EdgeS005G034082P08AtanH1 q11EdgeS005G034082P08AtanH0 q11EdgeS005G034082P08AtanH1_exact hBridge33
theorem q11EdgeS005G034082P08AtanP0_exact : (q11EdgeS005G034082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G034082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G034082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_29fea58908a0e9d1 : q11EdgeS005G034082P08AtanP1 = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G034082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P08AtanP1_exact : (q11EdgeS005G034082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G034082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G034082P08AtanP1 = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_29fea58908a0e9d1
  have hBridge2 : q11EdgeS005G034082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P08AtanDown = N3.frac (-12718213475) (549755813888) := by simp only [q11EdgeS005G034082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12718213475 : Int) * (-12718213475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161752953995671575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P08AtanDown ^ 2) = (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) := pow_two q11EdgeS005G034082P08AtanDown
  have hBridge10 : (q11EdgeS005G034082P08AtanDown ^ 2) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (161752953995671575625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161752953995671575625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P08AtanP0 * (q11EdgeS005G034082P08AtanDown ^ 2)) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161752953995671575625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (161752953995671575625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P08AtanP0 * (q11EdgeS005G034082P08AtanDown ^ 2)) = q11EdgeS005G034082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P08AtanDown ^ 2) 0 q11EdgeS005G034082P08AtanP0 q11EdgeS005G034082P08AtanP1 q11EdgeS005G034082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e8f44c616d79f2a2 : q11EdgeS005G034082P08AtanP2 = N3.frac (26164018126325845142375027757570094140625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G034082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P08AtanP2_exact : (q11EdgeS005G034082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G034082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G034082P08AtanP2 = N3.frac (26164018126325845142375027757570094140625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e8f44c616d79f2a2
  have hBridge2 : q11EdgeS005G034082P08AtanP1 = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_29fea58908a0e9d1
  have hBridge3 : q11EdgeS005G034082P08AtanDown = N3.frac (-12718213475) (549755813888) := by simp only [q11EdgeS005G034082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12718213475 : Int) * (-12718213475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161752953995671575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P08AtanDown ^ 2) = (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) := pow_two q11EdgeS005G034082P08AtanDown
  have hBridge10 : (q11EdgeS005G034082P08AtanDown ^ 2) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161752953995671575625 : Int) * (161752953995671575625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (26164018126325845142375027757570094140625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P08AtanP1 * (q11EdgeS005G034082P08AtanDown ^ 2)) = N3.frac (26164018126325845142375027757570094140625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26164018126325845142375027757570094140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (26164018126325845142375027757570094140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P08AtanP1 * (q11EdgeS005G034082P08AtanDown ^ 2)) = q11EdgeS005G034082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P08AtanDown ^ 2) 1 q11EdgeS005G034082P08AtanP1 q11EdgeS005G034082P08AtanP2 q11EdgeS005G034082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f7f44f7afb070bca : q11EdgeS005G034082P08AtanP3 = N3.frac (4232107220329501644519780698312227173767017170000674072265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G034082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P08AtanP3_exact : (q11EdgeS005G034082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G034082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G034082P08AtanP3 = N3.frac (4232107220329501644519780698312227173767017170000674072265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f7f44f7afb070bca
  have hBridge2 : q11EdgeS005G034082P08AtanP2 = N3.frac (26164018126325845142375027757570094140625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e8f44c616d79f2a2
  have hBridge3 : q11EdgeS005G034082P08AtanDown = N3.frac (-12718213475) (549755813888) := by simp only [q11EdgeS005G034082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12718213475 : Int) * (-12718213475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161752953995671575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P08AtanDown ^ 2) = (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) := pow_two q11EdgeS005G034082P08AtanDown
  have hBridge10 : (q11EdgeS005G034082P08AtanDown ^ 2) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26164018126325845142375027757570094140625 : Int) * (161752953995671575625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4232107220329501644519780698312227173767017170000674072265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P08AtanP2 * (q11EdgeS005G034082P08AtanDown ^ 2)) = N3.frac (4232107220329501644519780698312227173767017170000674072265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4232107220329501644519780698312227173767017170000674072265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4232107220329501644519780698312227173767017170000674072265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P08AtanP2 * (q11EdgeS005G034082P08AtanDown ^ 2)) = q11EdgeS005G034082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P08AtanDown ^ 2) 2 q11EdgeS005G034082P08AtanP2 q11EdgeS005G034082P08AtanP3 q11EdgeS005G034082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b066175814c4b0e4 : q11EdgeS005G034082P08AtanP4 = N3.frac (684555844514707388298844728934443555731657169556858695490499879985424957275390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G034082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P08AtanP4_exact : (q11EdgeS005G034082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G034082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G034082P08AtanP4 = N3.frac (684555844514707388298844728934443555731657169556858695490499879985424957275390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b066175814c4b0e4
  have hBridge2 : q11EdgeS005G034082P08AtanP3 = N3.frac (4232107220329501644519780698312227173767017170000674072265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f7f44f7afb070bca
  have hBridge3 : q11EdgeS005G034082P08AtanDown = N3.frac (-12718213475) (549755813888) := by simp only [q11EdgeS005G034082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12718213475 : Int) * (-12718213475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161752953995671575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P08AtanDown ^ 2) = (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) := pow_two q11EdgeS005G034082P08AtanDown
  have hBridge10 : (q11EdgeS005G034082P08AtanDown ^ 2) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4232107220329501644519780698312227173767017170000674072265625 : Int) * (161752953995671575625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (684555844514707388298844728934443555731657169556858695490499879985424957275390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P08AtanP3 * (q11EdgeS005G034082P08AtanDown ^ 2)) = N3.frac (684555844514707388298844728934443555731657169556858695490499879985424957275390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (684555844514707388298844728934443555731657169556858695490499879985424957275390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (684555844514707388298844728934443555731657169556858695490499879985424957275390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P08AtanP3 * (q11EdgeS005G034082P08AtanDown ^ 2)) = q11EdgeS005G034082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P08AtanDown ^ 2) 3 q11EdgeS005G034082P08AtanP3 q11EdgeS005G034082P08AtanP4 q11EdgeS005G034082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dafd182b7589bdba : q11EdgeS005G034082P08AtanP5 = N3.frac (110728930025255568299517000186970208176799065227410189104321419398296181523154737067852115631103515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G034082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P08AtanP5_exact : (q11EdgeS005G034082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G034082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G034082P08AtanP5 = N3.frac (110728930025255568299517000186970208176799065227410189104321419398296181523154737067852115631103515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dafd182b7589bdba
  have hBridge2 : q11EdgeS005G034082P08AtanP4 = N3.frac (684555844514707388298844728934443555731657169556858695490499879985424957275390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b066175814c4b0e4
  have hBridge3 : q11EdgeS005G034082P08AtanDown = N3.frac (-12718213475) (549755813888) := by simp only [q11EdgeS005G034082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12718213475 : Int) * (-12718213475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161752953995671575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P08AtanDown ^ 2) = (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) := pow_two q11EdgeS005G034082P08AtanDown
  have hBridge10 : (q11EdgeS005G034082P08AtanDown ^ 2) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (684555844514707388298844728934443555731657169556858695490499879985424957275390625 : Int) * (161752953995671575625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (110728930025255568299517000186970208176799065227410189104321419398296181523154737067852115631103515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P08AtanP4 * (q11EdgeS005G034082P08AtanDown ^ 2)) = N3.frac (110728930025255568299517000186970208176799065227410189104321419398296181523154737067852115631103515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110728930025255568299517000186970208176799065227410189104321419398296181523154737067852115631103515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (110728930025255568299517000186970208176799065227410189104321419398296181523154737067852115631103515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P08AtanP4 * (q11EdgeS005G034082P08AtanDown ^ 2)) = q11EdgeS005G034082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P08AtanDown ^ 2) 4 q11EdgeS005G034082P08AtanP4 q11EdgeS005G034082P08AtanP5 q11EdgeS005G034082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4674d8f9e1cddf4a : q11EdgeS005G034082P08AtanP6 = N3.frac (17910731524365100977656645986028876798256041658500998473915066572504805678732315094244130547659360805935919284820556640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G034082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P08AtanP6_exact : (q11EdgeS005G034082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G034082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G034082P08AtanP6 = N3.frac (17910731524365100977656645986028876798256041658500998473915066572504805678732315094244130547659360805935919284820556640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4674d8f9e1cddf4a
  have hBridge2 : q11EdgeS005G034082P08AtanP5 = N3.frac (110728930025255568299517000186970208176799065227410189104321419398296181523154737067852115631103515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dafd182b7589bdba
  have hBridge3 : q11EdgeS005G034082P08AtanDown = N3.frac (-12718213475) (549755813888) := by simp only [q11EdgeS005G034082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12718213475 : Int) * (-12718213475 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161752953995671575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P08AtanDown ^ 2) = (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanDown) := pow_two q11EdgeS005G034082P08AtanDown
  have hBridge10 : (q11EdgeS005G034082P08AtanDown ^ 2) = N3.frac (161752953995671575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110728930025255568299517000186970208176799065227410189104321419398296181523154737067852115631103515625 : Int) * (161752953995671575625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (17910731524365100977656645986028876798256041658500998473915066572504805678732315094244130547659360805935919284820556640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P08AtanP5 * (q11EdgeS005G034082P08AtanDown ^ 2)) = N3.frac (17910731524365100977656645986028876798256041658500998473915066572504805678732315094244130547659360805935919284820556640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17910731524365100977656645986028876798256041658500998473915066572504805678732315094244130547659360805935919284820556640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (17910731524365100977656645986028876798256041658500998473915066572504805678732315094244130547659360805935919284820556640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P08AtanP5 * (q11EdgeS005G034082P08AtanDown ^ 2)) = q11EdgeS005G034082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P08AtanDown ^ 2) 5 q11EdgeS005G034082P08AtanP5 q11EdgeS005G034082P08AtanP6 q11EdgeS005G034082P08AtanP5_exact hBridge19
def q11EdgeS005G034082P08AtanSeries : QI := ⟨((-7937258476124537102489217089139626828556645707613875130144703063701095374068243993137048675490098354979499024002932543859197795907808462329064976169440525 : Rat) / (819 * 2 ^ 507)), ((-7937258475812438461993132709145997343076152252221521798810576804601732548358836892560607354717378471889424389316468543007938140186668585189581381727808243 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS005G034082P08AtanShifted : QI := ⟨((36300974024175734325674070076268463314684024993142897809586083379190395052726426347000538083694077036405072260387154560597595749167124075680831211695907790420915319440527 : Rat) / (390529632568359375 * 2 ^ 507)), ((36300974024324554554814540842530310893931947346881689790322089303911605514214974579068098812273650462158246362847959676324134961137482271876223878187449079297035444452209 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS005G034082P08AtanPositive : QI := ⟨((220727756649287139004011904335308361612831112111702367359533449655079618231620226643949989208188522738821388158612590465834836268662456641998773591390575425136169009251471 : Rat) / (390529632568359375 * 2 ^ 507)), ((220727756649435959233970522961637024436079523467425352365680048181030464332325942731996167362077980338295692084564275557362942922741113085922605263348144587825361663589233 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS005G034082P08AtanValue : QI := ⟨((-1483183828099 : Rat) / 1099511627776), ((-1483183828097 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c88272bb2b8df387 : q11EdgeS005G034082P08AtanSeries.lo = N3.frac (-7937258476124537102489217089139626828556645707613875130144703063701095374068243993137048675490098354979499024002932543859197795907808462329064976169440525) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b6c8f759da392da : q11EdgeS005G034082P08AtanSeries.hi = N3.frac (-7937258475812438461993132709145997343076152252221521798810576804601732548358836892560607354717378471889424389316468543007938140186668585189581381727808243) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P08AtanSeries_exact : atser q11EdgeS005G034082P08AtanRatio = q11EdgeS005G034082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G034082P08AtanRatio q11EdgeS005G034082P08AtanDown q11EdgeS005G034082P08AtanUp q11EdgeS005G034082P08AtanH0 q11EdgeS005G034082P08AtanP6 q11EdgeS005G034082P08AtanSeries
    q11EdgeS005G034082P08AtanDown_exact q11EdgeS005G034082P08AtanUp_exact q11EdgeS005G034082P08AtanH0_exact q11EdgeS005G034082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P08AtanDown = N3.frac (-12718213475) (549755813888) := by simp only [q11EdgeS005G034082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082P08AtanUp = N3.frac (-25436426949) (1099511627776) := by simp only [q11EdgeS005G034082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082P08AtanH0 = N3.frac (158840556103096392415684475593778867168442877720067361927127003167071593537357094382193215331198599029247318905926168987) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b8f4640d84c499f9
  have hBridge7 : q11EdgeS005G034082P08AtanP6 = N3.frac (17910731524365100977656645986028876798256041658500998473915066572504805678732315094244130547659360805935919284820556640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4674d8f9e1cddf4a
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-12718213475 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G034082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (-12718213475 : Int) * (158840556103096392415684475593778867168442877720067361927127003167071593537357094382193215331198599029247318905926168987 : Int) * (((63 * 2 ^ 429 : Nat) : Int) : Int) = (-2020168101006894027245046098845107014591925302187138000369288619715817617216537913658456551278826610074895170416972459765590499825 : Int) * 549755813888 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanH0) = N3.frac (-2020168101006894027245046098845107014591925302187138000369288619715817617216537913658456551278826610074895170416972459765590499825) (((63 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G034082P08AtanDown) = N3.frac (12718213475) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12718213475) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12718213475 : Int) * (17910731524365100977656645986028876798256041658500998473915066572504805678732315094244130547659360805935919284820556640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (227792507020287518073768428902817122634694845521308747091901035687952684085509850749561596070900412311941068634717166423797607421875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G034082P08AtanDown) * q11EdgeS005G034082P08AtanP6) = N3.frac (227792507020287518073768428902817122634694845521308747091901035687952684085509850749561596070900412311941068634717166423797607421875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (227792507020287518073768428902817122634694845521308747091901035687952684085509850749561596070900412311941068634717166423797607421875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (227792507020287518073768428902817122634694845521308747091901035687952684085509850749561596070900412311941068634717166423797607421875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G034082P08AtanDown) * q11EdgeS005G034082P08AtanP6) / (13 : Rat)) = N3.frac (227792507020287518073768428902817122634694845521308747091901035687952684085509850749561596070900412311941068634717166423797607421875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt33 : ((-2020168101006894027245046098845107014591925302187138000369288619715817617216537913658456551278826610074895170416972459765590499825 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (227792507020287518073768428902817122634694845521308747091901035687952684085509850749561596070900412311941068634717166423797607421875 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (-7937258476124537102489217089139626828556645707613875130144703063701095374068243993137048675490098354979499024002932543859197795907808462329064976169440525 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanH0) - (((-q11EdgeS005G034082P08AtanDown) * q11EdgeS005G034082P08AtanP6) / (13 : Rat))) = N3.frac (-7937258476124537102489217089139626828556645707613875130144703063701095374068243993137048675490098354979499024002932543859197795907808462329064976169440525) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt38 : ((-2020168101006894027245046098845107014591925302187138000369288619715817617216537913658456551278826610074895170416972459765590499825 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (227792507020287518073768428902817122634694845521308747091901035687952684085509850749561596070900412311941068634717166423797607421875 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (-7937258476124537102460515233255070601279350885572120172692731513165410471934664462640366637295324113785054262897999091907893221259834099359666477634284275 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanH0) + (((-q11EdgeS005G034082P08AtanDown) * q11EdgeS005G034082P08AtanP6) / (13 : Rat))) = N3.frac (-7937258476124537102460515233255070601279350885572120172692731513165410471934664462640366637295324113785054262897999091907893221259834099359666477634284275) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-25436426949 : Int) * 549755813888 - (-12718213475 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G034082P08AtanUp - q11EdgeS005G034082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt48 : ((-7937258476124537102460515233255070601279350885572120172692731513165410471934664462640366637295324113785054262897999091907893221259834099359666477634284275 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 507 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (-7937258475812438461993132709145997343076152252221521798810576804601732548358836892560607354717378471889424389316468543007938140186668585189581381727808243 : Int) * ((819 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanH0) + (((-q11EdgeS005G034082P08AtanDown) * q11EdgeS005G034082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G034082P08AtanUp - q11EdgeS005G034082P08AtanDown)) = N3.frac (-7937258475812438461993132709145997343076152252221521798810576804601732548358836892560607354717378471889424389316468543007938140186668585189581381727808243) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G034082P08AtanSeries.lo = N3.frac (-7937258476124537102489217089139626828556645707613875130144703063701095374068243993137048675490098354979499024002932543859197795907808462329064976169440525) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c88272bb2b8df387
  have hBridge53 : q11EdgeS005G034082P08AtanSeries.hi = N3.frac (-7937258475812438461993132709145997343076152252221521798810576804601732548358836892560607354717378471889424389316468543007938140186668585189581381727808243) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b6c8f759da392da
  have hInt54 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt56 : (-7937258476124537102489217089139626828556645707613875130144703063701095374068243993137048675490098354979499024002932543859197795907808462329064976169440525 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (-7937258476124537102489217089139626828556645707613875130144703063701095374068243993137048675490098354979499024002932543859197795907808462329064976169440525 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanH0) - (((-q11EdgeS005G034082P08AtanDown) * q11EdgeS005G034082P08AtanP6) / (13 : Rat))) = q11EdgeS005G034082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt60 : (-7937258475812438461993132709145997343076152252221521798810576804601732548358836892560607354717378471889424389316468543007938140186668585189581381727808243 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (-7937258475812438461993132709145997343076152252221521798810576804601732548358836892560607354717378471889424389316468543007938140186668585189581381727808243 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G034082P08AtanDown * q11EdgeS005G034082P08AtanH0) + (((-q11EdgeS005G034082P08AtanDown) * q11EdgeS005G034082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G034082P08AtanUp - q11EdgeS005G034082P08AtanDown)) = q11EdgeS005G034082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d18e6ff890433f56 : q11EdgeS005G034082P08AtanShifted.lo = N3.frac (36300974024175734325674070076268463314684024993142897809586083379190395052726426347000538083694077036405072260387154560597595749167124075680831211695907790420915319440527) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_025740907462bf96 : q11EdgeS005G034082P08AtanShifted.hi = N3.frac (36300974024324554554814540842530310893931947346881689790322089303911605514214974579068098812273650462158246362847959676324134961137482271876223878187449079297035444452209) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P08AtanShifted_exact : atanS q11EdgeS005G034082P08AtanReduced = q11EdgeS005G034082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G034082P08AtanReduced q11EdgeS005G034082P08AtanRatio q11EdgeS005G034082P08AtanIndex q11EdgeS005G034082P08AtanSeries q11EdgeS005G034082P08AtanShifted
    q11EdgeS005G034082P08AtanIndex_exact q11EdgeS005G034082P08AtanRatio_exact q11EdgeS005G034082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082P08AtanSeries.lo = N3.frac (-7937258476124537102489217089139626828556645707613875130144703063701095374068243993137048675490098354979499024002932543859197795907808462329064976169440525) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c88272bb2b8df387
  have hBridge9 : q11EdgeS005G034082P08AtanSeries.hi = N3.frac (-7937258475812438461993132709145997343076152252221521798810576804601732548358836892560607354717378471889424389316468543007938140186668585189581381727808243) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b6c8f759da392da
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (-7937258476124537102489217089139626828556645707613875130144703063701095374068243993137048675490098354979499024002932543859197795907808462329064976169440525 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (36300974024175734325674070076268463314684024993142897809586083379190395052726426347000538083694077036405072260387154560597595749167124075680831211695907790420915319440527 : Int) * 1000000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G034082P08AtanSeries.lo) = N3.frac (36300974024175734325674070076268463314684024993142897809586083379190395052726426347000538083694077036405072260387154560597595749167124075680831211695907790420915319440527) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (-7937258475812438461993132709145997343076152252221521798810576804601732548358836892560607354717378471889424389316468543007938140186668585189581381727808243 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (36300974024324554554814540842530310893931947346881689790322089303911605514214974579068098812273650462158246362847959676324134961137482271876223878187449079297035444452209 : Int) * 1000000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G034082P08AtanSeries.hi) = N3.frac (36300974024324554554814540842530310893931947346881689790322089303911605514214974579068098812273650462158246362847959676324134961137482271876223878187449079297035444452209) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G034082P08AtanShifted.lo = N3.frac (36300974024175734325674070076268463314684024993142897809586083379190395052726426347000538083694077036405072260387154560597595749167124075680831211695907790420915319440527) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d18e6ff890433f56
  have hBridge21 : q11EdgeS005G034082P08AtanShifted.hi = N3.frac (36300974024324554554814540842530310893931947346881689790322089303911605514214974579068098812273650462158246362847959676324134961137482271876223878187449079297035444452209) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_025740907462bf96
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (36300974024175734325674070076268463314684024993142897809586083379190395052726426347000538083694077036405072260387154560597595749167124075680831211695907790420915319440527 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (36300974024175734325674070076268463314684024993142897809586083379190395052726426347000538083694077036405072260387154560597595749167124075680831211695907790420915319440527 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G034082P08AtanSeries.lo) = q11EdgeS005G034082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (36300974024324554554814540842530310893931947346881689790322089303911605514214974579068098812273650462158246362847959676324134961137482271876223878187449079297035444452209 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (36300974024324554554814540842530310893931947346881689790322089303911605514214974579068098812273650462158246362847959676324134961137482271876223878187449079297035444452209 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G034082P08AtanSeries.hi) = q11EdgeS005G034082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G034082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6dccbf24f94eabc0 : q11EdgeS005G034082P08AtanPositive.lo = N3.frac (220727756649287139004011904335308361612831112111702367359533449655079618231620226643949989208188522738821388158612590465834836268662456641998773591390575425136169009251471) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c57a470bd731bd5 : q11EdgeS005G034082P08AtanPositive.hi = N3.frac (220727756649435959233970522961637024436079523467425352365680048181030464332325942731996167362077980338295692084564275557362942922741113085922605263348144587825361663589233) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G034082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P08AtanPositive_exact : atanP q11EdgeS005G034082P08AtanMagnitude = q11EdgeS005G034082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G034082P08AtanMagnitude q11EdgeS005G034082P08AtanReduced q11EdgeS005G034082P08AtanShifted q11EdgeS005G034082P08AtanPositive
    q11EdgeS005G034082P08AtanReduced_exact q11EdgeS005G034082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P08AtanMagnitude = N3.frac (373757013012347804711881) (84305063489450000000000) := by simp only [q11EdgeS005G034082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 84305063489450000000000 < (373757013012347804711881 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G034082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G034082P08AtanShifted.lo = N3.frac (36300974024175734325674070076268463314684024993142897809586083379190395052726426347000538083694077036405072260387154560597595749167124075680831211695907790420915319440527) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d18e6ff890433f56
  have hBridge24 : q11EdgeS005G034082P08AtanShifted.hi = N3.frac (36300974024324554554814540842530310893931947346881689790322089303911605514214974579068098812273650462158246362847959676324134961137482271876223878187449079297035444452209) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_025740907462bf96
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (36300974024324554554814540842530310893931947346881689790322089303911605514214974579068098812273650462158246362847959676324134961137482271876223878187449079297035444452209 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (220727756649287139004011904335308361612831112111702367359533449655079618231620226643949989208188522738821388158612590465834836268662456641998773591390575425136169009251471 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082P08AtanShifted.hi) = N3.frac (220727756649287139004011904335308361612831112111702367359533449655079618231620226643949989208188522738821388158612590465834836268662456641998773591390575425136169009251471) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (36300974024175734325674070076268463314684024993142897809586083379190395052726426347000538083694077036405072260387154560597595749167124075680831211695907790420915319440527 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (220727756649435959233970522961637024436079523467425352365680048181030464332325942731996167362077980338295692084564275557362942922741113085922605263348144587825361663589233 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082P08AtanShifted.lo) = N3.frac (220727756649435959233970522961637024436079523467425352365680048181030464332325942731996167362077980338295692084564275557362942922741113085922605263348144587825361663589233) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G034082P08AtanPositive.lo = N3.frac (220727756649287139004011904335308361612831112111702367359533449655079618231620226643949989208188522738821388158612590465834836268662456641998773591390575425136169009251471) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6dccbf24f94eabc0
  have hBridge46 : q11EdgeS005G034082P08AtanPositive.hi = N3.frac (220727756649435959233970522961637024436079523467425352365680048181030464332325942731996167362077980338295692084564275557362942922741113085922605263348144587825361663589233) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c57a470bd731bd5
  have hInt47 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (220727756649287139004011904335308361612831112111702367359533449655079618231620226643949989208188522738821388158612590465834836268662456641998773591390575425136169009251471 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (220727756649287139004011904335308361612831112111702367359533449655079618231620226643949989208188522738821388158612590465834836268662456641998773591390575425136169009251471 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082P08AtanShifted.hi) = q11EdgeS005G034082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (220727756649435959233970522961637024436079523467425352365680048181030464332325942731996167362077980338295692084564275557362942922741113085922605263348144587825361663589233 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (220727756649435959233970522961637024436079523467425352365680048181030464332325942731996167362077980338295692084564275557362942922741113085922605263348144587825361663589233 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082P08AtanShifted.lo) = q11EdgeS005G034082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G034082P08AtanValue_exact : atanI q11EdgeS005G034082P08AtanArgument = q11EdgeS005G034082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G034082P08AtanArgument q11EdgeS005G034082P08AtanMagnitude q11EdgeS005G034082P08AtanPositive q11EdgeS005G034082P08AtanValue
    q11EdgeS005G034082P08AtanMagnitude_exact q11EdgeS005G034082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P08AtanArgument = N3.frac (-373757013012347804711881) (84305063489450000000000) := by simp only [q11EdgeS005G034082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-373757013012347804711881 : Int) * 1 < (0 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G034082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082P08AtanPositive.lo = N3.frac (220727756649287139004011904335308361612831112111702367359533449655079618231620226643949989208188522738821388158612590465834836268662456641998773591390575425136169009251471) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6dccbf24f94eabc0
  have hBridge10 : q11EdgeS005G034082P08AtanPositive.hi = N3.frac (220727756649435959233970522961637024436079523467425352365680048181030464332325942731996167362077980338295692084564275557362942922741113085922605263348144587825361663589233) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c57a470bd731bd5
  have hBridge11 : (-q11EdgeS005G034082P08AtanPositive.hi) = N3.frac (-220727756649435959233970522961637024436079523467425352365680048181030464332325942731996167362077980338295692084564275557362942922741113085922605263348144587825361663589233) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (220727756649435959233970522961637024436079523467425352365680048181030464332325942731996167362077980338295692084564275557362942922741113085922605263348144587825361663589233) (((390529632568359375 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : (-1483183828099 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) ≤ (-220727756649435959233970522961637024436079523467425352365680048181030464332325942731996167362077980338295692084564275557362942922741113085922605263348144587825361663589233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14662172791896461021174483780937799728191496856732273552705589019437714949311363640223489096637404634127218281659988341461218641267735139731399955116005251095113542664192 rfl
  have hInt14 : (-220727756649435959233970522961637024436079523467425352365680048181030464332325942731996167362077980338295692084564275557362942922741113085922605263348144587825361663589233 : Int) * 1099511627776 < ((-1483183828099 : Int)+1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 148967399221466587778923316615900805353927023389194854290727982176285770112665471104002475601538590526186270139999661204226582451937839622883105910099994748904886457335807 rfl
  have hBridge15 : (rdn (-q11EdgeS005G034082P08AtanPositive.hi)) = N3.frac (-1483183828099) 1099511627776 := root129_rdn_cert (-1483183828099 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G034082P08AtanPositive.lo) = N3.frac (-220727756649287139004011904335308361612831112111702367359533449655079618231620226643949989208188522738821388158612590465834836268662456641998773591390575425136169009251471) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (220727756649287139004011904335308361612831112111702367359533449655079618231620226643949989208188522738821388158612590465834836268662456641998773591390575425136169009251471) (((390529632568359375 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((-1483183828097 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (-220727756649287139004011904335308361612831112111702367359533449655079618231620226643949989208188522738821388158612590465834836268662456641998773591390575425136169009251471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14662174066332819176097834939415740383095194056693056263048992175118548202698806334685675162186760981498374776220433277133913745825986570207416562395586185269917467541503 rfl
  have hInt19 : (-220727756649287139004011904335308361612831112111702367359533449655079618231620226643949989208188522738821388158612590465834836268662456641998773591390575425136169009251471 : Int) * 1099511627776 ≤ (-1483183828097 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 148967397947030229623999965457422864699023326189234071580384579020604936859278028409540289535989234178815113645439216268553887347379588192407089302820413814730082532458496 rfl
  have hBridge20 : (rup (-q11EdgeS005G034082P08AtanPositive.lo)) = N3.frac (-1483183828097) 1099511627776 := root129_rup_cert (-1483183828097 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G034082P08AtanValue.lo = N3.frac (-1483183828099) (1099511627776) := by simp only [q11EdgeS005G034082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G034082P08AtanValue.hi = N3.frac (-1483183828097) (1099511627776) := by simp only [q11EdgeS005G034082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1483183828099 : Int) * 1099511627776 = (-1483183828099 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G034082P08AtanPositive.hi)) = q11EdgeS005G034082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1483183828097 : Int) * 1099511627776 = (-1483183828097 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G034082P08AtanPositive.lo)) = q11EdgeS005G034082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G034082P08 : EV := ⟨⟨((547711025637 : Rat) / 1099511627776), ((68463878205 : Rat) / 137438953472)⟩, ⟨((720836539349 : Rat) / 2199023255552), ((720836539351 : Rat) / 2199023255552)⟩, ⟨((-1483183828099 : Rat) / 1099511627776), ((-1483183828097 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G034082P08AtU_exact : edge q11EdgeS005G034082P08U q11EdgeS005G034082Y = q11EdgeS005G034082P08 := by
  refine q11Edge082_exact q11EdgeS005G034082P08U q11EdgeS005G034082Y q11EdgeS005G034082P08LogArgument q11EdgeS005G034082P08AtanArgument q11EdgeS005G034082P08LogValue q11EdgeS005G034082P08AtanValue q11EdgeS005G034082P08
    q11EdgeS005G034082P08LogArgument_exact q11EdgeS005G034082P08AtanArgument_exact q11EdgeS005G034082P08LogValue_exact q11EdgeS005G034082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P08U = N3.frac (-373757013012347804711881) (276060572069952724405000) := by simp only [q11EdgeS005G034082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-373757013012347804711881 : Int) * 1 < (0 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G034082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (55212114413990544881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 55212114413990544881 ≤ (16861012697890000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G034082P08LogValue.lo = N3.frac (720836539349) (1099511627776) := by simp only [q11EdgeS005G034082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G034082P08LogValue.hi = N3.frac (720836539351) (1099511627776) := by simp only [q11EdgeS005G034082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (720836539349 : Int) * (2199023255552 : Int) = (720836539349 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P08LogValue.lo) = N3.frac (720836539349) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (720836539351 : Int) * (2199023255552 : Int) = (720836539351 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P08LogValue.hi) = N3.frac (720836539351) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G034082P08AtanValue.lo = N3.frac (-1483183828099) (1099511627776) := by simp only [q11EdgeS005G034082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G034082P08AtanValue.hi = N3.frac (-1483183828097) (1099511627776) := by simp only [q11EdgeS005G034082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((720836539351 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1478186716201 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1478186716201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (46697201378678074115370380165120000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-373757013012347804711881 : Int) * (-1478186716201 : Int) * (46697201378678074115370380165120000 : Int) = (42498665517062832962488200793837237 : Int) * 276060572069952724405000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P08LogValue.hi) - (1 : Rat))) = N3.frac (42498665517062832962488200793837237) (46697201378678074115370380165120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16861012697890000000 : Int) * (-1483183828099 : Int) * (474268451502199190234230423552 : Int) = (-195374854366268265468836796875 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G034082Y * q11EdgeS005G034082P08AtanValue.lo) = N3.frac (-195374854366268265468836796875) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (46697201378678074115370380165120000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((42498665517062832962488200793837237 : Int) * 474268451502199190234230423552 + (-195374854366268265468836796875 : Int) * 46697201378678074115370380165120000) * (607063617922814963499814942146560000 : Int) = (302402838132993448712235510319884081 : Int) * 46697201378678074115370380165120000 * 474268451502199190234230423552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P08AtanValue.lo)) = N3.frac (302402838132993448712235510319884081) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((720836539349 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1478186716203 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1478186716203) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-373757013012347804711881 : Int) * (-1478186716203 : Int) * (607063617922814963499814942146560000 : Int) = (552482651722564342538371305929307843 : Int) * 276060572069952724405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P08LogValue.lo) - (1 : Rat))) = N3.frac (552482651722564342538371305929307843) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (16861012697890000000 : Int) * (-1483183828097 : Int) * (474268451502199190234230423552 : Int) = (-195374854366004812145432265625 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G034082Y * q11EdgeS005G034082P08AtanValue.hi) = N3.frac (-195374854366004812145432265625) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((552482651722564342538371305929307843 : Int) * 474268451502199190234230423552 + (-195374854366004812145432265625 : Int) * 607063617922814963499814942146560000) * (607063617922814963499814942146560000 : Int) = (302402838134078182992218005929307843 : Int) * 607063617922814963499814942146560000 * 474268451502199190234230423552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P08AtanValue.hi)) = N3.frac (302402838134078182992218005929307843) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (607063617922814963499814942146560000 : Nat) := by decide +kernel
  have hInt79 : (547711025637 : Int) * 607063617922814963499814942146560000 ≤ (302402838132993448712235510319884081 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (302402838132993448712235510319884081 : Int) * 1099511627776 < ((547711025637 : Int)+1) * 607063617922814963499814942146560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P08AtanValue.lo))) = N3.frac (547711025637) 1099511627776 := root129_rdn_cert (547711025637 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (607063617922814963499814942146560000 : Nat) := by decide +kernel
  have hInt83 : ((547711025640 : Int)-1) * 607063617922814963499814942146560000 < (302402838134078182992218005929307843 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (302402838134078182992218005929307843 : Int) * 1099511627776 ≤ (547711025640 : Int) * 607063617922814963499814942146560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P08AtanValue.hi))) = N3.frac (547711025640) 1099511627776 := root129_rup_cert (547711025640 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G034082P08.g.lo = N3.frac (547711025637) (1099511627776) := by simp only [q11EdgeS005G034082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (547711025637 : Int) * 1099511627776 = (547711025637 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P08AtanValue.lo))) = q11EdgeS005G034082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G034082P08.g.hi = N3.frac (68463878205) (137438953472) := by simp only [q11EdgeS005G034082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (547711025640 : Int) * 137438953472 = (68463878205 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P08AtanValue.hi))) = q11EdgeS005G034082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G034082P08.l.lo = N3.frac (720836539349) (2199023255552) := by simp only [q11EdgeS005G034082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (720836539349 : Int) * 2199023255552 = (720836539349 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P08LogValue.lo) = q11EdgeS005G034082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G034082P08.l.hi = N3.frac (720836539351) (2199023255552) := by simp only [q11EdgeS005G034082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (720836539351 : Int) * 2199023255552 = (720836539351 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P08LogValue.hi) = q11EdgeS005G034082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G034082P08.a.lo = N3.frac (-1483183828099) (1099511627776) := by simp only [q11EdgeS005G034082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1483183828099 : Int) * 1099511627776 = (-1483183828099 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G034082P08AtanValue.lo = q11EdgeS005G034082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G034082P08.a.hi = N3.frac (-1483183828097) (1099511627776) := by simp only [q11EdgeS005G034082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1483183828097 : Int) * 1099511627776 = (-1483183828097 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G034082P08AtanValue.hi = q11EdgeS005G034082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G034082P08_exact : edge (q11EdgeS005G034082X - pinnedEdge 8) q11EdgeS005G034082Y = q11EdgeS005G034082P08 := by
  rw [q11EdgeS005G034082P08U_exact]
  exact q11EdgeS005G034082P08AtU_exact

end Li2Lean.P0.Q11Data
end
