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

def q11EdgeS005G034082P02U : Rat := ((-166711583959883261408131 : Rat) / 276060572069952724405000)
def q11EdgeS005G034082P02LogArgument : Rat := ((34900095956373401340741834194256351556952913161 : Rat) / 76209439451589562229298702971681882604025000000)
def q11EdgeS005G034082P02AtanArgument : Rat := ((-166711583959883261408131 : Rat) / 84305063489450000000000)
theorem q11EdgeS005G034082P02U_exact : q11EdgeS005G034082X - pinnedEdge 2 = q11EdgeS005G034082P02U := by
  have hBridge1 : q11EdgeS005G034082X = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-28681297924906899205631 : Int) * 32 - (16 : Int) * 276060572069952724405000) * (276060572069952724405000 : Int) = (-166711583959883261408131 : Int) * 276060572069952724405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082X - pinnedEdge 2) = N3.frac (-166711583959883261408131) (276060572069952724405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G034082P02U = N3.frac (-166711583959883261408131) (276060572069952724405000) := by simp only [q11EdgeS005G034082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-166711583959883261408131 : Int) * 276060572069952724405000 = (-166711583959883261408131 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G034082X - pinnedEdge 2) = q11EdgeS005G034082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G034082P02LogArgument_exact : q11EdgeS005G034082P02U ^ 2 + q11EdgeS005G034082Y ^ 2 = q11EdgeS005G034082P02LogArgument := by
  have hBridge1 : q11EdgeS005G034082P02U = N3.frac (-166711583959883261408131) (276060572069952724405000) := by simp only [q11EdgeS005G034082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-166711583959883261408131 : Int) * (-166711583959883261408131 : Int) * (76209439451589562229298702971681882604025000000 : Int) = (27792752226413205930480531694256351556952913161 : Int) * 276060572069952724405000 * 276060572069952724405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P02U * q11EdgeS005G034082P02U) = N3.frac (27792752226413205930480531694256351556952913161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P02U ^ 2) = (q11EdgeS005G034082P02U * q11EdgeS005G034082P02U) := pow_two q11EdgeS005G034082P02U
  have hBridge8 : (q11EdgeS005G034082P02U ^ 2) = N3.frac (27792752226413205930480531694256351556952913161) (76209439451589562229298702971681882604025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((27792752226413205930480531694256351556952913161 : Int) * 3048377578063582489171948118867275304161 + (284293749198407816410452100000000000000 : Int) * 76209439451589562229298702971681882604025000000) * (76209439451589562229298702971681882604025000000 : Int) = (34900095956373401340741834194256351556952913161 : Int) * 76209439451589562229298702971681882604025000000 * 3048377578063582489171948118867275304161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G034082P02U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = N3.frac (34900095956373401340741834194256351556952913161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082P02LogArgument = N3.frac (34900095956373401340741834194256351556952913161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (34900095956373401340741834194256351556952913161 : Int) * 76209439451589562229298702971681882604025000000 = (34900095956373401340741834194256351556952913161 : Int) * 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G034082P02U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = q11EdgeS005G034082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G034082P02AtanArgument_exact : q11EdgeS005G034082P02U / q11EdgeS005G034082Y = q11EdgeS005G034082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G034082P02U = N3.frac (-166711583959883261408131) (276060572069952724405000) := by simp only [q11EdgeS005G034082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16861012697890000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-166711583959883261408131 : Int) * 55212114413990544881 * (84305063489450000000000 : Int) = (-166711583959883261408131 : Int) * 276060572069952724405000 * (16861012697890000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P02U / q11EdgeS005G034082Y) = N3.frac (-166711583959883261408131) (84305063489450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G034082P02AtanArgument = N3.frac (-166711583959883261408131) (84305063489450000000000) := by simp only [q11EdgeS005G034082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-166711583959883261408131 : Int) * 84305063489450000000000 = (-166711583959883261408131 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082P02U / q11EdgeS005G034082Y) = q11EdgeS005G034082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G034082P02LogK : Int := -1
def q11EdgeS005G034082P02LogDown : Rat := ((1007042213947 : Rat) / 1099511627776)
def q11EdgeS005G034082P02LogUp : Rat := ((251760553487 : Rat) / 274877906944)
def q11EdgeS005G034082P02LogY : Rat := ((-92469413829 : Rat) / 2106553841723)
theorem q11EdgeS005G034082P02LogK_exact : logRed q11EdgeS005G034082P02LogArgument = q11EdgeS005G034082P02LogK := by
  have hBridge1 : q11EdgeS005G034082P02LogArgument = N3.frac (34900095956373401340741834194256351556952913161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (76209439451589562229298702971681882604025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-37194432210625073486254221668068845693623463559 : Int) * 34900095956373401340741834194256351556952913161 + (17033182011766724987959847379101144572529552151 : Int) * 76209439451589562229298702971681882604025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G034082P02LogArgument.num = (34900095956373401340741834194256351556952913161 : Int) ∧ q11EdgeS005G034082P02LogArgument.den = (76209439451589562229298702971681882604025000000 : Nat) := N3.canonical hInt2 (-37194432210625073486254221668068845693623463559) (17033182011766724987959847379101144572529552151) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 154 ≤ 34900095956373401340741834194256351556952913161 := by decide +kernel
  have hInt6 : (34900095956373401340741834194256351556952913161 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 34900095956373401340741834194256351556952913161 = 154 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 155 ≤ 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hInt9 : (76209439451589562229298702971681882604025000000 : Nat) < 2 ^ (155 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 76209439451589562229298702971681882604025000000 = 155 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (38104719725794781114649351485840941302012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34900095956373401340741834194256351556952913161 : Int) * 2 * (38104719725794781114649351485840941302012500000 : Int) = (34900095956373401340741834194256351556952913161 : Int) * 76209439451589562229298702971681882604025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G034082P02LogArgument / pow2z (-1 : Int)) = N3.frac (34900095956373401340741834194256351556952913161) (38104719725794781114649351485840941302012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (38104719725794781114649351485840941302012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (34900095956373401340741834194256351556952913161 : Int) * 3 ≤ (4 : Int) * 38104719725794781114649351485840941302012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G034082P02LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (38104719725794781114649351485840941302012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 38104719725794781114649351485840941302012500000 ≤ (34900095956373401340741834194256351556952913161 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G034082P02LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (154 : Int) - 155 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G034082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G034082P02LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 34900095956373401340741834194256351556952913161 : Int) - (Nat.log2 76209439451589562229298702971681882604025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G034082P02LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G034082P02LogDown_exact : rdn (q11EdgeS005G034082P02LogArgument / pow2z q11EdgeS005G034082P02LogK) = q11EdgeS005G034082P02LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G034082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G034082P02LogK]
  have hBridge9 : pow2z q11EdgeS005G034082P02LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G034082P02LogArgument = N3.frac (34900095956373401340741834194256351556952913161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38104719725794781114649351485840941302012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (34900095956373401340741834194256351556952913161 : Int) * 2 * (38104719725794781114649351485840941302012500000 : Int) = (34900095956373401340741834194256351556952913161 : Int) * 76209439451589562229298702971681882604025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082P02LogArgument / pow2z q11EdgeS005G034082P02LogK) = N3.frac (34900095956373401340741834194256351556952913161) (38104719725794781114649351485840941302012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (38104719725794781114649351485840941302012500000 : Nat) := by decide +kernel
  have hInt18 : (1007042213947 : Int) * 38104719725794781114649351485840941302012500000 ≤ (34900095956373401340741834194256351556952913161 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (34900095956373401340741834194256351556952913161 : Int) * 1099511627776 < ((1007042213947 : Int)+1) * 38104719725794781114649351485840941302012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G034082P02LogArgument / pow2z q11EdgeS005G034082P02LogK)) = N3.frac (1007042213947) 1099511627776 := root129_rdn_cert (1007042213947 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G034082P02LogDown = N3.frac (1007042213947) (1099511627776) := by simp only [q11EdgeS005G034082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1007042213947 : Int) * 1099511627776 = (1007042213947 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G034082P02LogArgument / pow2z q11EdgeS005G034082P02LogK)) = q11EdgeS005G034082P02LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G034082P02LogUp_exact : rup (q11EdgeS005G034082P02LogArgument / pow2z q11EdgeS005G034082P02LogK) = q11EdgeS005G034082P02LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G034082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G034082P02LogK]
  have hBridge16 : pow2z q11EdgeS005G034082P02LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G034082P02LogArgument = N3.frac (34900095956373401340741834194256351556952913161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (38104719725794781114649351485840941302012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34900095956373401340741834194256351556952913161 : Int) * 2 * (38104719725794781114649351485840941302012500000 : Int) = (34900095956373401340741834194256351556952913161 : Int) * 76209439451589562229298702971681882604025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G034082P02LogArgument / pow2z q11EdgeS005G034082P02LogK) = N3.frac (34900095956373401340741834194256351556952913161) (38104719725794781114649351485840941302012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (38104719725794781114649351485840941302012500000 : Nat) := by decide +kernel
  have hInt25 : ((1007042213948 : Int)-1) * 38104719725794781114649351485840941302012500000 < (34900095956373401340741834194256351556952913161 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (34900095956373401340741834194256351556952913161 : Int) * 1099511627776 ≤ (1007042213948 : Int) * 38104719725794781114649351485840941302012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G034082P02LogArgument / pow2z q11EdgeS005G034082P02LogK)) = N3.frac (1007042213948) 1099511627776 := root129_rup_cert (1007042213948 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G034082P02LogUp = N3.frac (251760553487) (274877906944) := by simp only [q11EdgeS005G034082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1007042213948 : Int) * 274877906944 = (251760553487 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G034082P02LogArgument / pow2z q11EdgeS005G034082P02LogK)) = q11EdgeS005G034082P02LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G034082P02LogY_exact : logCoordinate q11EdgeS005G034082P02LogDown = q11EdgeS005G034082P02LogY := by
  have hBridge1 : q11EdgeS005G034082P02LogDown = N3.frac (1007042213947) (1099511627776) := by simp only [q11EdgeS005G034082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1007042213947 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-92469413829 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082P02LogDown - (1 : Rat)) = N3.frac (-92469413829) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1007042213947 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2106553841723 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082P02LogDown + (1 : Rat)) = N3.frac (2106553841723) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-92469413829 : Int) * 1099511627776 * (2106553841723 : Int) = (-92469413829 : Int) * 1099511627776 * (2106553841723 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G034082P02LogDown - (1 : Rat)) / (q11EdgeS005G034082P02LogDown + (1 : Rat))) = N3.frac (-92469413829) (2106553841723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G034082P02LogDown = ((q11EdgeS005G034082P02LogDown - (1 : Rat)) / (q11EdgeS005G034082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G034082P02LogDown = N3.frac (-92469413829) (2106553841723) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G034082P02LogY = N3.frac (-92469413829) (2106553841723) := by simp only [q11EdgeS005G034082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-92469413829 : Int) * 2106553841723 = (-92469413829 : Int) * 2106553841723 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G034082P02LogDown = q11EdgeS005G034082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G034082P02LogH0 : Rat := ((662926748645980505359182642083713575063128187506031314727492285940666593384747495045439879326150738921542812998827598301779628 : Rat) / 662500739727085891881951253993079280028117837793799005133410330344708762895947798781109979641656818677662232259454962693839865)
def q11EdgeS005G034082P02LogH1 : Rat := ((149466455991060978059050612391063822420654924776124471186937370105129935358099704022812582966561011329 : Rat) / 447880850919239651102681486718575938346334988885158612450556382057700153154339015831203182172516075555)
def q11EdgeS005G034082P02LogH2 : Rat := ((6737896354544056479805065396219836536420549864259139472366849795984233535328 : Rat) / 33643108199526486271712010646621003620140761399121723146153403701995889728265)
def q11EdgeS005G034082P02LogH3 : Rat := ((216937355987874500134585943013101150844653962494535 : Rat) / 1516285494682789019851812985663621014658388336648957)
def q11EdgeS005G034082P02LogH4 : Rat := ((48890215301302141199667188 : Rat) / 439319339719715083425264171)
def q11EdgeS005G034082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082P02LogP1 : Rat := ((8550592493878856441241 : Rat) / 4437569088077930135608729)
def q11EdgeS005G034082P02LogP2 : Rat := ((73112631996377441627572369051936795285620081 : Rat) / 19692019411464792465607960852774298891667380995441)
def q11EdgeS005G034082P02LogP3 : Rat := ((625156322355952063141365148182336752046869512451834343529626160521 : Rat) / 87384696622146717588862365315898710701664315322394086093904944680508804489)
def q11EdgeS005G034082P02LogP4 : Rat := ((5345456957437714445649482272886533128479999935000579124012124438824186271139620670446561 : Rat) / 387775628501506191430893062094005141425398258775029101688793404378961171562198282104937820062784481)
def q11EdgeS005G034082P02LogP5 : Rat := ((45706824136619430932468772955500448714420066474746622774949107553795257770881171620319448372129920062727022201 : Rat) / 1720781142148275043849224036345660467605500877386490922424442416479763020508955321509376570497809918643278525349233669334649)
def q11EdgeS005G034082P02LogP6 : Rat := ((390820427381619049330237075447903659833684871260863299917737136795706577464313911259406998559561680948954097333741015314216058991441 : Rat) / 7636085203744619954867719764537169641954752597572487707045688311358030714908552726600691292018124050483020317610754781817122925185220219048026551121)
theorem q11EdgeS005G034082P02LogH6_exact : hsum (q11EdgeS005G034082P02LogY ^ 2) 6 0 = q11EdgeS005G034082P02LogH6 := by
  have hBridge1 : q11EdgeS005G034082P02LogY = N3.frac (-92469413829) (2106553841723) := by simp only [q11EdgeS005G034082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92469413829 : Int) * (-92469413829 : Int) * (4437569088077930135608729 : Int) = (8550592493878856441241 : Int) * 2106553841723 * 2106553841723 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) = N3.frac (8550592493878856441241) (4437569088077930135608729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P02LogY ^ 2) = (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) := pow_two q11EdgeS005G034082P02LogY
  have hBridge8 : (q11EdgeS005G034082P02LogY ^ 2) = N3.frac (8550592493878856441241) (4437569088077930135608729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G034082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G034082P02LogH5_exact : hsum (q11EdgeS005G034082P02LogY ^ 2) 5 1 = q11EdgeS005G034082P02LogH5 := by
  have hBridge1 : q11EdgeS005G034082P02LogY = N3.frac (-92469413829) (2106553841723) := by simp only [q11EdgeS005G034082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92469413829 : Int) * (-92469413829 : Int) * (4437569088077930135608729 : Int) = (8550592493878856441241 : Int) * 2106553841723 * 2106553841723 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) = N3.frac (8550592493878856441241) (4437569088077930135608729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P02LogY ^ 2) = (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) := pow_two q11EdgeS005G034082P02LogY
  have hBridge8 : (q11EdgeS005G034082P02LogY ^ 2) = N3.frac (8550592493878856441241) (4437569088077930135608729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8550592493878856441241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4437569088077930135608729 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P02LogY ^ 2) * q11EdgeS005G034082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082P02LogY ^ 2) * q11EdgeS005G034082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082P02LogY ^ 2) * q11EdgeS005G034082P02LogH6)) = q11EdgeS005G034082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P02LogY ^ 2) 5 0 q11EdgeS005G034082P02LogH6 q11EdgeS005G034082P02LogH5 q11EdgeS005G034082P02LogH6_exact hBridge32
theorem q11EdgeS005G034082P02LogH4_exact : hsum (q11EdgeS005G034082P02LogY ^ 2) 4 2 = q11EdgeS005G034082P02LogH4 := by
  have hBridge1 : q11EdgeS005G034082P02LogY = N3.frac (-92469413829) (2106553841723) := by simp only [q11EdgeS005G034082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92469413829 : Int) * (-92469413829 : Int) * (4437569088077930135608729 : Int) = (8550592493878856441241 : Int) * 2106553841723 * 2106553841723 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) = N3.frac (8550592493878856441241) (4437569088077930135608729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P02LogY ^ 2) = (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) := pow_two q11EdgeS005G034082P02LogY
  have hBridge8 : (q11EdgeS005G034082P02LogY ^ 2) = N3.frac (8550592493878856441241) (4437569088077930135608729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P02LogH4 = N3.frac (48890215301302141199667188) (439319339719715083425264171) := by simp only [q11EdgeS005G034082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48813259968857231491696019 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8550592493878856441241 : Int) * (1 : Int) * (48813259968857231491696019 : Int) = (8550592493878856441241 : Int) * 4437569088077930135608729 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P02LogY ^ 2) * q11EdgeS005G034082P02LogH5) = N3.frac (8550592493878856441241) (48813259968857231491696019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48813259968857231491696019 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (439319339719715083425264171 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48813259968857231491696019 + (8550592493878856441241 : Int) * 9) * (439319339719715083425264171 : Int) = (48890215301302141199667188 : Int) * 9 * 48813259968857231491696019 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082P02LogY ^ 2) * q11EdgeS005G034082P02LogH5)) = N3.frac (48890215301302141199667188) (439319339719715083425264171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (439319339719715083425264171 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (439319339719715083425264171 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48890215301302141199667188 : Int) * 439319339719715083425264171 = (48890215301302141199667188 : Int) * 439319339719715083425264171 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082P02LogY ^ 2) * q11EdgeS005G034082P02LogH5)) = q11EdgeS005G034082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P02LogY ^ 2) 4 1 q11EdgeS005G034082P02LogH5 q11EdgeS005G034082P02LogH4 q11EdgeS005G034082P02LogH5_exact hBridge32
theorem q11EdgeS005G034082P02LogH3_exact : hsum (q11EdgeS005G034082P02LogY ^ 2) 3 3 = q11EdgeS005G034082P02LogH3 := by
  have hBridge1 : q11EdgeS005G034082P02LogY = N3.frac (-92469413829) (2106553841723) := by simp only [q11EdgeS005G034082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92469413829 : Int) * (-92469413829 : Int) * (4437569088077930135608729 : Int) = (8550592493878856441241 : Int) * 2106553841723 * 2106553841723 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) = N3.frac (8550592493878856441241) (4437569088077930135608729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P02LogY ^ 2) = (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) := pow_two q11EdgeS005G034082P02LogY
  have hBridge8 : (q11EdgeS005G034082P02LogY ^ 2) = N3.frac (8550592493878856441241) (4437569088077930135608729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P02LogH3 = N3.frac (216937355987874500134585943013101150844653962494535) (1516285494682789019851812985663621014658388336648957) := by simp only [q11EdgeS005G034082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P02LogH4 = N3.frac (48890215301302141199667188) (439319339719715083425264171) := by simp only [q11EdgeS005G034082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (439319339719715083425264171 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (216612213526112717121687569380517287808341190949851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8550592493878856441241 : Int) * (48890215301302141199667188 : Int) * (216612213526112717121687569380517287808341190949851 : Int) = (46448923108826144699767661797694719473253077812 : Int) * 4437569088077930135608729 * 439319339719715083425264171 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P02LogY ^ 2) * q11EdgeS005G034082P02LogH4) = N3.frac (46448923108826144699767661797694719473253077812) (216612213526112717121687569380517287808341190949851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (216612213526112717121687569380517287808341190949851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1516285494682789019851812985663621014658388336648957 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 216612213526112717121687569380517287808341190949851 + (46448923108826144699767661797694719473253077812 : Int) * 7) * (1516285494682789019851812985663621014658388336648957 : Int) = (216937355987874500134585943013101150844653962494535 : Int) * 7 * 216612213526112717121687569380517287808341190949851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082P02LogY ^ 2) * q11EdgeS005G034082P02LogH4)) = N3.frac (216937355987874500134585943013101150844653962494535) (1516285494682789019851812985663621014658388336648957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1516285494682789019851812985663621014658388336648957 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1516285494682789019851812985663621014658388336648957 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (216937355987874500134585943013101150844653962494535 : Int) * 1516285494682789019851812985663621014658388336648957 = (216937355987874500134585943013101150844653962494535 : Int) * 1516285494682789019851812985663621014658388336648957 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082P02LogY ^ 2) * q11EdgeS005G034082P02LogH4)) = q11EdgeS005G034082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P02LogY ^ 2) 3 2 q11EdgeS005G034082P02LogH4 q11EdgeS005G034082P02LogH3 q11EdgeS005G034082P02LogH4_exact hBridge32
theorem q11EdgeS005G034082P02LogH2_exact : hsum (q11EdgeS005G034082P02LogY ^ 2) 2 4 = q11EdgeS005G034082P02LogH2 := by
  have hBridge1 : q11EdgeS005G034082P02LogY = N3.frac (-92469413829) (2106553841723) := by simp only [q11EdgeS005G034082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92469413829 : Int) * (-92469413829 : Int) * (4437569088077930135608729 : Int) = (8550592493878856441241 : Int) * 2106553841723 * 2106553841723 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) = N3.frac (8550592493878856441241) (4437569088077930135608729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P02LogY ^ 2) = (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) := pow_two q11EdgeS005G034082P02LogY
  have hBridge8 : (q11EdgeS005G034082P02LogY ^ 2) = N3.frac (8550592493878856441241) (4437569088077930135608729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P02LogH2 = N3.frac (6737896354544056479805065396219836536420549864259139472366849795984233535328) (33643108199526486271712010646621003620140761399121723146153403701995889728265) := by simp only [q11EdgeS005G034082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P02LogH3 = N3.frac (216937355987874500134585943013101150844653962494535) (1516285494682789019851812985663621014658388336648957) := by simp only [q11EdgeS005G034082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1516285494682789019851812985663621014658388336648957 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6728621639905297254342402129324200724028152279824344629230680740399177945653 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8550592493878856441241 : Int) * (216937355987874500134585943013101150844653962494535 : Int) * (6728621639905297254342402129324200724028152279824344629230680740399177945653 : Int) = (1854942927751845092532653379127162478479516886958968627233811117011117935 : Int) * 4437569088077930135608729 * 1516285494682789019851812985663621014658388336648957 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P02LogY ^ 2) * q11EdgeS005G034082P02LogH3) = N3.frac (1854942927751845092532653379127162478479516886958968627233811117011117935) (6728621639905297254342402129324200724028152279824344629230680740399177945653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6728621639905297254342402129324200724028152279824344629230680740399177945653 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (33643108199526486271712010646621003620140761399121723146153403701995889728265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6728621639905297254342402129324200724028152279824344629230680740399177945653 + (1854942927751845092532653379127162478479516886958968627233811117011117935 : Int) * 5) * (33643108199526486271712010646621003620140761399121723146153403701995889728265 : Int) = (6737896354544056479805065396219836536420549864259139472366849795984233535328 : Int) * 5 * 6728621639905297254342402129324200724028152279824344629230680740399177945653 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082P02LogY ^ 2) * q11EdgeS005G034082P02LogH3)) = N3.frac (6737896354544056479805065396219836536420549864259139472366849795984233535328) (33643108199526486271712010646621003620140761399121723146153403701995889728265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33643108199526486271712010646621003620140761399121723146153403701995889728265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33643108199526486271712010646621003620140761399121723146153403701995889728265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6737896354544056479805065396219836536420549864259139472366849795984233535328 : Int) * 33643108199526486271712010646621003620140761399121723146153403701995889728265 = (6737896354544056479805065396219836536420549864259139472366849795984233535328 : Int) * 33643108199526486271712010646621003620140761399121723146153403701995889728265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082P02LogY ^ 2) * q11EdgeS005G034082P02LogH3)) = q11EdgeS005G034082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P02LogY ^ 2) 2 3 q11EdgeS005G034082P02LogH3 q11EdgeS005G034082P02LogH2 q11EdgeS005G034082P02LogH3_exact hBridge32
theorem q11EdgeS005G034082P02LogH1_exact : hsum (q11EdgeS005G034082P02LogY ^ 2) 1 5 = q11EdgeS005G034082P02LogH1 := by
  have hBridge1 : q11EdgeS005G034082P02LogY = N3.frac (-92469413829) (2106553841723) := by simp only [q11EdgeS005G034082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92469413829 : Int) * (-92469413829 : Int) * (4437569088077930135608729 : Int) = (8550592493878856441241 : Int) * 2106553841723 * 2106553841723 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) = N3.frac (8550592493878856441241) (4437569088077930135608729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P02LogY ^ 2) = (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) := pow_two q11EdgeS005G034082P02LogY
  have hBridge8 : (q11EdgeS005G034082P02LogY ^ 2) = N3.frac (8550592493878856441241) (4437569088077930135608729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P02LogH1 = N3.frac (149466455991060978059050612391063822420654924776124471186937370105129935358099704022812582966561011329) (447880850919239651102681486718575938346334988885158612450556382057700153154339015831203182172516075555) := by simp only [q11EdgeS005G034082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P02LogH2 = N3.frac (6737896354544056479805065396219836536420549864259139472366849795984233535328) (33643108199526486271712010646621003620140761399121723146153403701995889728265) := by simp only [q11EdgeS005G034082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33643108199526486271712010646621003620140761399121723146153403701995889728265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (149293616973079883700893828906191979448778329628386204150185460685900051051446338610401060724172025185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8550592493878856441241 : Int) * (6737896354544056479805065396219836536420549864259139472366849795984233535328 : Int) * (149293616973079883700893828906191979448778329628386204150185460685900051051446338610401060724172025185 : Int) = (57613005993698119385594494957280990625531715912755678917303139743294768884455137470507414129662048 : Int) * 4437569088077930135608729 * 33643108199526486271712010646621003620140761399121723146153403701995889728265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P02LogY ^ 2) * q11EdgeS005G034082P02LogH2) = N3.frac (57613005993698119385594494957280990625531715912755678917303139743294768884455137470507414129662048) (149293616973079883700893828906191979448778329628386204150185460685900051051446338610401060724172025185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (149293616973079883700893828906191979448778329628386204150185460685900051051446338610401060724172025185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (447880850919239651102681486718575938346334988885158612450556382057700153154339015831203182172516075555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 149293616973079883700893828906191979448778329628386204150185460685900051051446338610401060724172025185 + (57613005993698119385594494957280990625531715912755678917303139743294768884455137470507414129662048 : Int) * 3) * (447880850919239651102681486718575938346334988885158612450556382057700153154339015831203182172516075555 : Int) = (149466455991060978059050612391063822420654924776124471186937370105129935358099704022812582966561011329 : Int) * 3 * 149293616973079883700893828906191979448778329628386204150185460685900051051446338610401060724172025185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082P02LogY ^ 2) * q11EdgeS005G034082P02LogH2)) = N3.frac (149466455991060978059050612391063822420654924776124471186937370105129935358099704022812582966561011329) (447880850919239651102681486718575938346334988885158612450556382057700153154339015831203182172516075555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (447880850919239651102681486718575938346334988885158612450556382057700153154339015831203182172516075555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (447880850919239651102681486718575938346334988885158612450556382057700153154339015831203182172516075555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (149466455991060978059050612391063822420654924776124471186937370105129935358099704022812582966561011329 : Int) * 447880850919239651102681486718575938346334988885158612450556382057700153154339015831203182172516075555 = (149466455991060978059050612391063822420654924776124471186937370105129935358099704022812582966561011329 : Int) * 447880850919239651102681486718575938346334988885158612450556382057700153154339015831203182172516075555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082P02LogY ^ 2) * q11EdgeS005G034082P02LogH2)) = q11EdgeS005G034082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P02LogY ^ 2) 1 4 q11EdgeS005G034082P02LogH2 q11EdgeS005G034082P02LogH1 q11EdgeS005G034082P02LogH2_exact hBridge32
theorem q11EdgeS005G034082P02LogH0_exact : hsum (q11EdgeS005G034082P02LogY ^ 2) 0 6 = q11EdgeS005G034082P02LogH0 := by
  have hBridge1 : q11EdgeS005G034082P02LogY = N3.frac (-92469413829) (2106553841723) := by simp only [q11EdgeS005G034082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92469413829 : Int) * (-92469413829 : Int) * (4437569088077930135608729 : Int) = (8550592493878856441241 : Int) * 2106553841723 * 2106553841723 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) = N3.frac (8550592493878856441241) (4437569088077930135608729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P02LogY ^ 2) = (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) := pow_two q11EdgeS005G034082P02LogY
  have hBridge8 : (q11EdgeS005G034082P02LogY ^ 2) = N3.frac (8550592493878856441241) (4437569088077930135608729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P02LogH0 = N3.frac (662926748645980505359182642083713575063128187506031314727492285940666593384747495045439879326150738921542812998827598301779628) (662500739727085891881951253993079280028117837793799005133410330344708762895947798781109979641656818677662232259454962693839865) := by simp only [q11EdgeS005G034082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P02LogH1 = N3.frac (149466455991060978059050612391063822420654924776124471186937370105129935358099704022812582966561011329) (447880850919239651102681486718575938346334988885158612450556382057700153154339015831203182172516075555) := by simp only [q11EdgeS005G034082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (447880850919239651102681486718575938346334988885158612450556382057700153154339015831203182172516075555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (662500739727085891881951253993079280028117837793799005133410330344708762895947798781109979641656818677662232259454962693839865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8550592493878856441241 : Int) * (149466455991060978059050612391063822420654924776124471186937370105129935358099704022812582966561011329 : Int) * (662500739727085891881951253993079280028117837793799005133410330344708762895947798781109979641656818677662232259454962693839865 : Int) = (426008918894613477231388090634295035010349712232309594081955595957830488799696264329899684493920243880580739372635607939763 : Int) * 4437569088077930135608729 * 447880850919239651102681486718575938346334988885158612450556382057700153154339015831203182172516075555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P02LogY ^ 2) * q11EdgeS005G034082P02LogH1) = N3.frac (426008918894613477231388090634295035010349712232309594081955595957830488799696264329899684493920243880580739372635607939763) (662500739727085891881951253993079280028117837793799005133410330344708762895947798781109979641656818677662232259454962693839865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (662500739727085891881951253993079280028117837793799005133410330344708762895947798781109979641656818677662232259454962693839865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (662500739727085891881951253993079280028117837793799005133410330344708762895947798781109979641656818677662232259454962693839865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 662500739727085891881951253993079280028117837793799005133410330344708762895947798781109979641656818677662232259454962693839865 + (426008918894613477231388090634295035010349712232309594081955595957830488799696264329899684493920243880580739372635607939763 : Int) * 1) * (662500739727085891881951253993079280028117837793799005133410330344708762895947798781109979641656818677662232259454962693839865 : Int) = (662926748645980505359182642083713575063128187506031314727492285940666593384747495045439879326150738921542812998827598301779628 : Int) * 1 * 662500739727085891881951253993079280028117837793799005133410330344708762895947798781109979641656818677662232259454962693839865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082P02LogY ^ 2) * q11EdgeS005G034082P02LogH1)) = N3.frac (662926748645980505359182642083713575063128187506031314727492285940666593384747495045439879326150738921542812998827598301779628) (662500739727085891881951253993079280028117837793799005133410330344708762895947798781109979641656818677662232259454962693839865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (662500739727085891881951253993079280028117837793799005133410330344708762895947798781109979641656818677662232259454962693839865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (662500739727085891881951253993079280028117837793799005133410330344708762895947798781109979641656818677662232259454962693839865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (662926748645980505359182642083713575063128187506031314727492285940666593384747495045439879326150738921542812998827598301779628 : Int) * 662500739727085891881951253993079280028117837793799005133410330344708762895947798781109979641656818677662232259454962693839865 = (662926748645980505359182642083713575063128187506031314727492285940666593384747495045439879326150738921542812998827598301779628 : Int) * 662500739727085891881951253993079280028117837793799005133410330344708762895947798781109979641656818677662232259454962693839865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082P02LogY ^ 2) * q11EdgeS005G034082P02LogH1)) = q11EdgeS005G034082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P02LogY ^ 2) 0 5 q11EdgeS005G034082P02LogH1 q11EdgeS005G034082P02LogH0 q11EdgeS005G034082P02LogH1_exact hBridge32
theorem q11EdgeS005G034082P02LogP0_exact : (q11EdgeS005G034082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G034082P02LogP0 := by
  have hBridge1 : q11EdgeS005G034082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G034082P02LogP1_exact : (q11EdgeS005G034082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G034082P02LogP1 := by
  have hBridge1 : q11EdgeS005G034082P02LogP1 = N3.frac (8550592493878856441241) (4437569088077930135608729) := by simp only [q11EdgeS005G034082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P02LogY = N3.frac (-92469413829) (2106553841723) := by simp only [q11EdgeS005G034082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92469413829 : Int) * (-92469413829 : Int) * (4437569088077930135608729 : Int) = (8550592493878856441241 : Int) * 2106553841723 * 2106553841723 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) = N3.frac (8550592493878856441241) (4437569088077930135608729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P02LogY ^ 2) = (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) := pow_two q11EdgeS005G034082P02LogY
  have hBridge10 : (q11EdgeS005G034082P02LogY ^ 2) = N3.frac (8550592493878856441241) (4437569088077930135608729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8550592493878856441241 : Int) * (4437569088077930135608729 : Int) = (8550592493878856441241 : Int) * 1 * 4437569088077930135608729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P02LogP0 * (q11EdgeS005G034082P02LogY ^ 2)) = N3.frac (8550592493878856441241) (4437569088077930135608729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8550592493878856441241 : Int) * 4437569088077930135608729 = (8550592493878856441241 : Int) * 4437569088077930135608729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P02LogP0 * (q11EdgeS005G034082P02LogY ^ 2)) = q11EdgeS005G034082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P02LogY ^ 2) 0 q11EdgeS005G034082P02LogP0 q11EdgeS005G034082P02LogP1 q11EdgeS005G034082P02LogP0_exact hBridge19
theorem q11EdgeS005G034082P02LogP2_exact : (q11EdgeS005G034082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G034082P02LogP2 := by
  have hBridge1 : q11EdgeS005G034082P02LogP2 = N3.frac (73112631996377441627572369051936795285620081) (19692019411464792465607960852774298891667380995441) := by simp only [q11EdgeS005G034082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P02LogP1 = N3.frac (8550592493878856441241) (4437569088077930135608729) := by simp only [q11EdgeS005G034082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P02LogY = N3.frac (-92469413829) (2106553841723) := by simp only [q11EdgeS005G034082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92469413829 : Int) * (-92469413829 : Int) * (4437569088077930135608729 : Int) = (8550592493878856441241 : Int) * 2106553841723 * 2106553841723 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) = N3.frac (8550592493878856441241) (4437569088077930135608729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P02LogY ^ 2) = (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) := pow_two q11EdgeS005G034082P02LogY
  have hBridge10 : (q11EdgeS005G034082P02LogY ^ 2) = N3.frac (8550592493878856441241) (4437569088077930135608729) := hBridge9.trans hBridge8
  have hInt11 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19692019411464792465607960852774298891667380995441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8550592493878856441241 : Int) * (8550592493878856441241 : Int) * (19692019411464792465607960852774298891667380995441 : Int) = (73112631996377441627572369051936795285620081 : Int) * 4437569088077930135608729 * 4437569088077930135608729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P02LogP1 * (q11EdgeS005G034082P02LogY ^ 2)) = N3.frac (73112631996377441627572369051936795285620081) (19692019411464792465607960852774298891667380995441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19692019411464792465607960852774298891667380995441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19692019411464792465607960852774298891667380995441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (73112631996377441627572369051936795285620081 : Int) * 19692019411464792465607960852774298891667380995441 = (73112631996377441627572369051936795285620081 : Int) * 19692019411464792465607960852774298891667380995441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P02LogP1 * (q11EdgeS005G034082P02LogY ^ 2)) = q11EdgeS005G034082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P02LogY ^ 2) 1 q11EdgeS005G034082P02LogP1 q11EdgeS005G034082P02LogP2 q11EdgeS005G034082P02LogP1_exact hBridge19
theorem q11EdgeS005G034082P02LogP3_exact : (q11EdgeS005G034082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G034082P02LogP3 := by
  have hBridge1 : q11EdgeS005G034082P02LogP3 = N3.frac (625156322355952063141365148182336752046869512451834343529626160521) (87384696622146717588862365315898710701664315322394086093904944680508804489) := by simp only [q11EdgeS005G034082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P02LogP2 = N3.frac (73112631996377441627572369051936795285620081) (19692019411464792465607960852774298891667380995441) := by simp only [q11EdgeS005G034082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P02LogY = N3.frac (-92469413829) (2106553841723) := by simp only [q11EdgeS005G034082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92469413829 : Int) * (-92469413829 : Int) * (4437569088077930135608729 : Int) = (8550592493878856441241 : Int) * 2106553841723 * 2106553841723 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) = N3.frac (8550592493878856441241) (4437569088077930135608729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P02LogY ^ 2) = (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) := pow_two q11EdgeS005G034082P02LogY
  have hBridge10 : (q11EdgeS005G034082P02LogY ^ 2) = N3.frac (8550592493878856441241) (4437569088077930135608729) := hBridge9.trans hBridge8
  have hInt11 : (19692019411464792465607960852774298891667380995441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (87384696622146717588862365315898710701664315322394086093904944680508804489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (73112631996377441627572369051936795285620081 : Int) * (8550592493878856441241 : Int) * (87384696622146717588862365315898710701664315322394086093904944680508804489 : Int) = (625156322355952063141365148182336752046869512451834343529626160521 : Int) * 19692019411464792465607960852774298891667380995441 * 4437569088077930135608729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P02LogP2 * (q11EdgeS005G034082P02LogY ^ 2)) = N3.frac (625156322355952063141365148182336752046869512451834343529626160521) (87384696622146717588862365315898710701664315322394086093904944680508804489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87384696622146717588862365315898710701664315322394086093904944680508804489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (87384696622146717588862365315898710701664315322394086093904944680508804489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (625156322355952063141365148182336752046869512451834343529626160521 : Int) * 87384696622146717588862365315898710701664315322394086093904944680508804489 = (625156322355952063141365148182336752046869512451834343529626160521 : Int) * 87384696622146717588862365315898710701664315322394086093904944680508804489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P02LogP2 * (q11EdgeS005G034082P02LogY ^ 2)) = q11EdgeS005G034082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P02LogY ^ 2) 2 q11EdgeS005G034082P02LogP2 q11EdgeS005G034082P02LogP3 q11EdgeS005G034082P02LogP2_exact hBridge19
theorem q11EdgeS005G034082P02LogP4_exact : (q11EdgeS005G034082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G034082P02LogP4 := by
  have hBridge1 : q11EdgeS005G034082P02LogP4 = N3.frac (5345456957437714445649482272886533128479999935000579124012124438824186271139620670446561) (387775628501506191430893062094005141425398258775029101688793404378961171562198282104937820062784481) := by simp only [q11EdgeS005G034082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P02LogP3 = N3.frac (625156322355952063141365148182336752046869512451834343529626160521) (87384696622146717588862365315898710701664315322394086093904944680508804489) := by simp only [q11EdgeS005G034082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P02LogY = N3.frac (-92469413829) (2106553841723) := by simp only [q11EdgeS005G034082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92469413829 : Int) * (-92469413829 : Int) * (4437569088077930135608729 : Int) = (8550592493878856441241 : Int) * 2106553841723 * 2106553841723 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) = N3.frac (8550592493878856441241) (4437569088077930135608729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P02LogY ^ 2) = (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) := pow_two q11EdgeS005G034082P02LogY
  have hBridge10 : (q11EdgeS005G034082P02LogY ^ 2) = N3.frac (8550592493878856441241) (4437569088077930135608729) := hBridge9.trans hBridge8
  have hInt11 : (87384696622146717588862365315898710701664315322394086093904944680508804489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (387775628501506191430893062094005141425398258775029101688793404378961171562198282104937820062784481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (625156322355952063141365148182336752046869512451834343529626160521 : Int) * (8550592493878856441241 : Int) * (387775628501506191430893062094005141425398258775029101688793404378961171562198282104937820062784481 : Int) = (5345456957437714445649482272886533128479999935000579124012124438824186271139620670446561 : Int) * 87384696622146717588862365315898710701664315322394086093904944680508804489 * 4437569088077930135608729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P02LogP3 * (q11EdgeS005G034082P02LogY ^ 2)) = N3.frac (5345456957437714445649482272886533128479999935000579124012124438824186271139620670446561) (387775628501506191430893062094005141425398258775029101688793404378961171562198282104937820062784481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (387775628501506191430893062094005141425398258775029101688793404378961171562198282104937820062784481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (387775628501506191430893062094005141425398258775029101688793404378961171562198282104937820062784481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5345456957437714445649482272886533128479999935000579124012124438824186271139620670446561 : Int) * 387775628501506191430893062094005141425398258775029101688793404378961171562198282104937820062784481 = (5345456957437714445649482272886533128479999935000579124012124438824186271139620670446561 : Int) * 387775628501506191430893062094005141425398258775029101688793404378961171562198282104937820062784481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P02LogP3 * (q11EdgeS005G034082P02LogY ^ 2)) = q11EdgeS005G034082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P02LogY ^ 2) 3 q11EdgeS005G034082P02LogP3 q11EdgeS005G034082P02LogP4 q11EdgeS005G034082P02LogP3_exact hBridge19
theorem q11EdgeS005G034082P02LogP5_exact : (q11EdgeS005G034082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G034082P02LogP5 := by
  have hBridge1 : q11EdgeS005G034082P02LogP5 = N3.frac (45706824136619430932468772955500448714420066474746622774949107553795257770881171620319448372129920062727022201) (1720781142148275043849224036345660467605500877386490922424442416479763020508955321509376570497809918643278525349233669334649) := by simp only [q11EdgeS005G034082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P02LogP4 = N3.frac (5345456957437714445649482272886533128479999935000579124012124438824186271139620670446561) (387775628501506191430893062094005141425398258775029101688793404378961171562198282104937820062784481) := by simp only [q11EdgeS005G034082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P02LogY = N3.frac (-92469413829) (2106553841723) := by simp only [q11EdgeS005G034082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92469413829 : Int) * (-92469413829 : Int) * (4437569088077930135608729 : Int) = (8550592493878856441241 : Int) * 2106553841723 * 2106553841723 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) = N3.frac (8550592493878856441241) (4437569088077930135608729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P02LogY ^ 2) = (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) := pow_two q11EdgeS005G034082P02LogY
  have hBridge10 : (q11EdgeS005G034082P02LogY ^ 2) = N3.frac (8550592493878856441241) (4437569088077930135608729) := hBridge9.trans hBridge8
  have hInt11 : (387775628501506191430893062094005141425398258775029101688793404378961171562198282104937820062784481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1720781142148275043849224036345660467605500877386490922424442416479763020508955321509376570497809918643278525349233669334649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5345456957437714445649482272886533128479999935000579124012124438824186271139620670446561 : Int) * (8550592493878856441241 : Int) * (1720781142148275043849224036345660467605500877386490922424442416479763020508955321509376570497809918643278525349233669334649 : Int) = (45706824136619430932468772955500448714420066474746622774949107553795257770881171620319448372129920062727022201 : Int) * 387775628501506191430893062094005141425398258775029101688793404378961171562198282104937820062784481 * 4437569088077930135608729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P02LogP4 * (q11EdgeS005G034082P02LogY ^ 2)) = N3.frac (45706824136619430932468772955500448714420066474746622774949107553795257770881171620319448372129920062727022201) (1720781142148275043849224036345660467605500877386490922424442416479763020508955321509376570497809918643278525349233669334649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1720781142148275043849224036345660467605500877386490922424442416479763020508955321509376570497809918643278525349233669334649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1720781142148275043849224036345660467605500877386490922424442416479763020508955321509376570497809918643278525349233669334649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (45706824136619430932468772955500448714420066474746622774949107553795257770881171620319448372129920062727022201 : Int) * 1720781142148275043849224036345660467605500877386490922424442416479763020508955321509376570497809918643278525349233669334649 = (45706824136619430932468772955500448714420066474746622774949107553795257770881171620319448372129920062727022201 : Int) * 1720781142148275043849224036345660467605500877386490922424442416479763020508955321509376570497809918643278525349233669334649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P02LogP4 * (q11EdgeS005G034082P02LogY ^ 2)) = q11EdgeS005G034082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P02LogY ^ 2) 4 q11EdgeS005G034082P02LogP4 q11EdgeS005G034082P02LogP5 q11EdgeS005G034082P02LogP4_exact hBridge19
theorem q11EdgeS005G034082P02LogP6_exact : (q11EdgeS005G034082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G034082P02LogP6 := by
  have hBridge1 : q11EdgeS005G034082P02LogP6 = N3.frac (390820427381619049330237075447903659833684871260863299917737136795706577464313911259406998559561680948954097333741015314216058991441) (7636085203744619954867719764537169641954752597572487707045688311358030714908552726600691292018124050483020317610754781817122925185220219048026551121) := by simp only [q11EdgeS005G034082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P02LogP5 = N3.frac (45706824136619430932468772955500448714420066474746622774949107553795257770881171620319448372129920062727022201) (1720781142148275043849224036345660467605500877386490922424442416479763020508955321509376570497809918643278525349233669334649) := by simp only [q11EdgeS005G034082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P02LogY = N3.frac (-92469413829) (2106553841723) := by simp only [q11EdgeS005G034082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92469413829 : Int) * (-92469413829 : Int) * (4437569088077930135608729 : Int) = (8550592493878856441241 : Int) * 2106553841723 * 2106553841723 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) = N3.frac (8550592493878856441241) (4437569088077930135608729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P02LogY ^ 2) = (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) := pow_two q11EdgeS005G034082P02LogY
  have hBridge10 : (q11EdgeS005G034082P02LogY ^ 2) = N3.frac (8550592493878856441241) (4437569088077930135608729) := hBridge9.trans hBridge8
  have hInt11 : (1720781142148275043849224036345660467605500877386490922424442416479763020508955321509376570497809918643278525349233669334649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7636085203744619954867719764537169641954752597572487707045688311358030714908552726600691292018124050483020317610754781817122925185220219048026551121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45706824136619430932468772955500448714420066474746622774949107553795257770881171620319448372129920062727022201 : Int) * (8550592493878856441241 : Int) * (7636085203744619954867719764537169641954752597572487707045688311358030714908552726600691292018124050483020317610754781817122925185220219048026551121 : Int) = (390820427381619049330237075447903659833684871260863299917737136795706577464313911259406998559561680948954097333741015314216058991441 : Int) * 1720781142148275043849224036345660467605500877386490922424442416479763020508955321509376570497809918643278525349233669334649 * 4437569088077930135608729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P02LogP5 * (q11EdgeS005G034082P02LogY ^ 2)) = N3.frac (390820427381619049330237075447903659833684871260863299917737136795706577464313911259406998559561680948954097333741015314216058991441) (7636085203744619954867719764537169641954752597572487707045688311358030714908552726600691292018124050483020317610754781817122925185220219048026551121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7636085203744619954867719764537169641954752597572487707045688311358030714908552726600691292018124050483020317610754781817122925185220219048026551121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7636085203744619954867719764537169641954752597572487707045688311358030714908552726600691292018124050483020317610754781817122925185220219048026551121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (390820427381619049330237075447903659833684871260863299917737136795706577464313911259406998559561680948954097333741015314216058991441 : Int) * 7636085203744619954867719764537169641954752597572487707045688311358030714908552726600691292018124050483020317610754781817122925185220219048026551121 = (390820427381619049330237075447903659833684871260863299917737136795706577464313911259406998559561680948954097333741015314216058991441 : Int) * 7636085203744619954867719764537169641954752597572487707045688311358030714908552726600691292018124050483020317610754781817122925185220219048026551121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P02LogP5 * (q11EdgeS005G034082P02LogY ^ 2)) = q11EdgeS005G034082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P02LogY ^ 2) 5 q11EdgeS005G034082P02LogP5 q11EdgeS005G034082P02LogP6 q11EdgeS005G034082P02LogP5_exact hBridge19
def q11EdgeS005G034082P02LogPositive : QI := ⟨((-429356956201 : Rat) / 549755813888), ((-53669619525 : Rat) / 68719476736)⟩
theorem q11EdgeS005G034082P02LogPositive_exact : logPos q11EdgeS005G034082P02LogArgument q11EdgeS005G034082P02LogK = q11EdgeS005G034082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G034082P02LogArgument q11EdgeS005G034082P02LogK q11EdgeS005G034082P02LogDown q11EdgeS005G034082P02LogUp q11EdgeS005G034082P02LogY q11EdgeS005G034082P02LogH0 q11EdgeS005G034082P02LogP6 q11EdgeS005G034082P02LogPositive
    q11EdgeS005G034082P02LogDown_exact q11EdgeS005G034082P02LogUp_exact q11EdgeS005G034082P02LogY_exact q11EdgeS005G034082P02LogH0_exact q11EdgeS005G034082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P02LogDown = N3.frac (1007042213947) (1099511627776) := by simp only [q11EdgeS005G034082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082P02LogUp = N3.frac (251760553487) (274877906944) := by simp only [q11EdgeS005G034082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082P02LogY = N3.frac (-92469413829) (2106553841723) := by simp only [q11EdgeS005G034082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G034082P02LogH0 = N3.frac (662926748645980505359182642083713575063128187506031314727492285940666593384747495045439879326150738921542812998827598301779628) (662500739727085891881951253993079280028117837793799005133410330344708762895947798781109979641656818677662232259454962693839865) := by simp only [q11EdgeS005G034082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082P02LogP6 = N3.frac (390820427381619049330237075447903659833684871260863299917737136795706577464313911259406998559561680948954097333741015314216058991441) (7636085203744619954867719764537169641954752597572487707045688311358030714908552726600691292018124050483020317610754781817122925185220219048026551121) := by simp only [q11EdgeS005G034082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1007042213947 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G034082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2106553841723 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-92469413829 : Int) * 1 < (0 : Int) * 2106553841723 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G034082P02LogY) = N3.frac (92469413829) (2106553841723) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-92469413829) (2106553841723))
  have hInt18 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (662500739727085891881951253993079280028117837793799005133410330344708762895947798781109979641656818677662232259454962693839865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1395593478416422112103518232504538501397742538665471456970680929528180767344041554431612604376306490270187796170738754152806012682317687395 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-92469413829 : Int) * (662926748645980505359182642083713575063128187506031314727492285940666593384747495045439879326150738921542812998827598301779628 : Int) * (1395593478416422112103518232504538501397742538665471456970680929528180767344041554431612604376306490270187796170738754152806012682317687395 : Int) = (-61300447858858636767524812016032501433617455169769917074969426552052697763809889936027907360749654338970279538329349679193438048693675612 : Int) * 2106553841723 * 662500739727085891881951253993079280028117837793799005133410330344708762895947798781109979641656818677662232259454962693839865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogH0) = N3.frac (-61300447858858636767524812016032501433617455169769917074969426552052697763809889936027907360749654338970279538329349679193438048693675612) (1395593478416422112103518232504538501397742538665471456970680929528180767344041554431612604376306490270187796170738754152806012682317687395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1395593478416422112103518232504538501397742538665471456970680929528180767344041554431612604376306490270187796170738754152806012682317687395 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1395593478416422112103518232504538501397742538665471456970680929528180767344041554431612604376306490270187796170738754152806012682317687395 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-61300447858858636767524812016032501433617455169769917074969426552052697763809889936027907360749654338970279538329349679193438048693675612 : Int) * (1395593478416422112103518232504538501397742538665471456970680929528180767344041554431612604376306490270187796170738754152806012682317687395 : Int) = (-122600895717717273535049624032065002867234910339539834149938853104105395527619779872055814721499308677940559076658699358386876097387351224 : Int) * 1 * 1395593478416422112103518232504538501397742538665471456970680929528180767344041554431612604376306490270187796170738754152806012682317687395 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogH0)) = N3.frac (-122600895717717273535049624032065002867234910339539834149938853104105395527619779872055814721499308677940559076658699358386876097387351224) (1395593478416422112103518232504538501397742538665471456970680929528180767344041554431612604376306490270187796170738754152806012682317687395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7636085203744619954867719764537169641954752597572487707045688311358030714908552726600691292018124050483020317610754781817122925185220219048026551121 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16085824621672386351319201944266751686288752483754337383247286086974096177798443916850592735788331664288588043843199118178552964871861163775395913105648602221483 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (92469413829 : Int) * (390820427381619049330237075447903659833684871260863299917737136795706577464313911259406998559561680948954097333741015314216058991441 : Int) * (16085824621672386351319201944266751686288752483754337383247286086974096177798443916850592735788331664288588043843199118178552964871861163775395913105648602221483 : Int) = (36138935832377574780547257412270899051684651674597357491891776959603774542004888539807688318942915980519701851078843469800871225597034198037589 : Int) * 2106553841723 * 7636085203744619954867719764537169641954752597572487707045688311358030714908552726600691292018124050483020317610754781817122925185220219048026551121 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G034082P02LogY) * q11EdgeS005G034082P02LogP6) = N3.frac (36138935832377574780547257412270899051684651674597357491891776959603774542004888539807688318942915980519701851078843469800871225597034198037589) (16085824621672386351319201944266751686288752483754337383247286086974096177798443916850592735788331664288588043843199118178552964871861163775395913105648602221483) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2106553841723 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-92469413829 : Int) * (-92469413829 : Int) * (4437569088077930135608729 : Int) = (8550592493878856441241 : Int) * 2106553841723 * 2106553841723 := by decide +kernel
  have hBridge37 : (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) = N3.frac (8550592493878856441241) (4437569088077930135608729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G034082P02LogY ^ 2) = (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogY) := pow_two q11EdgeS005G034082P02LogY
  have hBridge39 : (q11EdgeS005G034082P02LogY ^ 2) = N3.frac (8550592493878856441241) (4437569088077930135608729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4437569088077930135608729 - (8550592493878856441241 : Int) * 1) * (4437569088077930135608729 : Int) = (4429018495584051279167488 : Int) * 1 * 4437569088077930135608729 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G034082P02LogY ^ 2)) = N3.frac (4429018495584051279167488) (4437569088077930135608729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16085824621672386351319201944266751686288752483754337383247286086974096177798443916850592735788331664288588043843199118178552964871861163775395913105648602221483 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4437569088077930135608729 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (16054829423955363642858080509151330142691621303297248474701618622134613994927273568471340988866570588785309171905390076161351614701421305297730935024695981899776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4429018495584051279167488 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (36138935832377574780547257412270899051684651674597357491891776959603774542004888539807688318942915980519701851078843469800871225597034198037589 : Int) * 4437569088077930135608729 * (16054829423955363642858080509151330142691621303297248474701618622134613994927273568471340988866570588785309171905390076161351614701421305297730935024695981899776 : Int) = (36138935832377574780547257412270899051684651674597357491891776959603774542004888539807688318942915980519701851078843469800871225597034198037589 : Int) * 16085824621672386351319201944266751686288752483754337383247286086974096177798443916850592735788331664288588043843199118178552964871861163775395913105648602221483 * (4429018495584051279167488 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G034082P02LogY) * q11EdgeS005G034082P02LogP6) / ((1 : Rat) - (q11EdgeS005G034082P02LogY ^ 2))) = N3.frac (36138935832377574780547257412270899051684651674597357491891776959603774542004888539807688318942915980519701851078843469800871225597034198037589) (16054829423955363642858080509151330142691621303297248474701618622134613994927273568471340988866570588785309171905390076161351614701421305297730935024695981899776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (16054829423955363642858080509151330142691621303297248474701618622134613994927273568471340988866570588785309171905390076161351614701421305297730935024695981899776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (8027414711977681821429040254575665071345810651648624237350809311067306997463636784235670494433285294392654585952695038080675807350710652648865467512347990949888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (36138935832377574780547257412270899051684651674597357491891776959603774542004888539807688318942915980519701851078843469800871225597034198037589 : Int) * (8027414711977681821429040254575665071345810651648624237350809311067306997463636784235670494433285294392654585952695038080675807350710652648865467512347990949888 : Int) = (36138935832377574780547257412270899051684651674597357491891776959603774542004888539807688318942915980519701851078843469800871225597034198037589 : Int) * 1 * 16054829423955363642858080509151330142691621303297248474701618622134613994927273568471340988866570588785309171905390076161351614701421305297730935024695981899776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G034082P02LogY) * q11EdgeS005G034082P02LogP6) / ((1 : Rat) - (q11EdgeS005G034082P02LogY ^ 2)))) = N3.frac (36138935832377574780547257412270899051684651674597357491891776959603774542004888539807688318942915980519701851078843469800871225597034198037589) (8027414711977681821429040254575665071345810651648624237350809311067306997463636784235670494433285294392654585952695038080675807350710652648865467512347990949888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G034082P02LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G034082P02LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G034082P02LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G034082P02LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((251760553487 : Int) * 1099511627776 - (1007042213947 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G034082P02LogUp - q11EdgeS005G034082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1007042213947 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1007042213947 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1007042213947 : Int) = (1 : Int) * 1099511627776 * (1007042213947 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082P02LogUp - q11EdgeS005G034082P02LogDown) / q11EdgeS005G034082P02LogDown) = N3.frac (1) (1007042213947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1395593478416422112103518232504538501397742538665471456970680929528180767344041554431612604376306490270187796170738754152806012682317687395 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (8027414711977681821429040254575665071345810651648624237350809311067306997463636784235670494433285294392654585952695038080675807350710652648865467512347990949888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (40137073559888409107145201272878325356729053258243121186754046555336534987318183921178352472166426471963272929763475190403379036753553263244327337561739954749440 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-122600895717717273535049624032065002867234910339539834149938853104105395527619779872055814721499308677940559076658699358386876097387351224 : Int) * 8027414711977681821429040254575665071345810651648624237350809311067306997463636784235670494433285294392654585952695038080675807350710652648865467512347990949888 - (36138935832377574780547257412270899051684651674597357491891776959603774542004888539807688318942915980519701851078843469800871225597034198037589 : Int) * 1395593478416422112103518232504538501397742538665471456970680929528180767344041554431612604376306490270187796170738754152806012682317687395) * (40137073559888409107145201272878325356729053258243121186754046555336534987318183921178352472166426471963272929763475190403379036753553263244327337561739954749440 : Int) = (-3525984640967151567959103778584756926732693170244874316973893363810420380825567417619986695868055354252742367365248481088694894134319598028953530742304939394473 : Int) * 1395593478416422112103518232504538501397742538665471456970680929528180767344041554431612604376306490270187796170738754152806012682317687395 * 8027414711977681821429040254575665071345810651648624237350809311067306997463636784235670494433285294392654585952695038080675807350710652648865467512347990949888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P02LogY) * q11EdgeS005G034082P02LogP6) / ((1 : Rat) - (q11EdgeS005G034082P02LogY ^ 2))))) = N3.frac (-3525984640967151567959103778584756926732693170244874316973893363810420380825567417619986695868055354252742367365248481088694894134319598028953530742304939394473) (40137073559888409107145201272878325356729053258243121186754046555336534987318183921178352472166426471963272929763475190403379036753553263244327337561739954749440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G034082P02LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (40137073559888409107145201272878325356729053258243121186754046555336534987318183921178352472166426471963272929763475190403379036753553263244327337561739954749440 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (3827769618977394972528953673637230430291085553955375784564404159101155756694620506398997542587893149563147824264857787170732406306605650257523282772230144000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-3525984640967151567959103778584756926732693170244874316973893363810420380825567417619986695868055354252742367365248481088694894134319598028953530742304939394473 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 40137073559888409107145201272878325356729053258243121186754046555336534987318183921178352472166426471963272929763475190403379036753553263244327337561739954749440) * (3827769618977394972528953673637230430291085553955375784564404159101155756694620506398997542587893149563147824264857787170732406306605650257523282772230144000000000000000000000 : Int) = (-2989471818440525963677202213522431132532851391182444617943559612199565841650771666326519698215321297851765534003826173677935851380972665442872986981241373299280124208433961817 : Int) * 40137073559888409107145201272878325356729053258243121186754046555336534987318183921178352472166426471963272929763475190403379036753553263244327337561739954749440 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P02LogY) * q11EdgeS005G034082P02LogP6) / ((1 : Rat) - (q11EdgeS005G034082P02LogY ^ 2))))) + ((q11EdgeS005G034082P02LogK : Rat) * L2.hi)) = N3.frac (-2989471818440525963677202213522431132532851391182444617943559612199565841650771666326519698215321297851765534003826173677935851380972665442872986981241373299280124208433961817) (3827769618977394972528953673637230430291085553955375784564404159101155756694620506398997542587893149563147824264857787170732406306605650257523282772230144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1395593478416422112103518232504538501397742538665471456970680929528180767344041554431612604376306490270187796170738754152806012682317687395 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (8027414711977681821429040254575665071345810651648624237350809311067306997463636784235670494433285294392654585952695038080675807350710652648865467512347990949888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (40137073559888409107145201272878325356729053258243121186754046555336534987318183921178352472166426471963272929763475190403379036753553263244327337561739954749440 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-122600895717717273535049624032065002867234910339539834149938853104105395527619779872055814721499308677940559076658699358386876097387351224 : Int) * 8027414711977681821429040254575665071345810651648624237350809311067306997463636784235670494433285294392654585952695038080675807350710652648865467512347990949888 + (36138935832377574780547257412270899051684651674597357491891776959603774542004888539807688318942915980519701851078843469800871225597034198037589 : Int) * 1395593478416422112103518232504538501397742538665471456970680929528180767344041554431612604376306490270187796170738754152806012682317687395) * (40137073559888409107145201272878325356729053258243121186754046555336534987318183921178352472166426471963272929763475190403379036753553263244327337561739954749440 : Int) = (-3525984640967151206569745454809009121260119047535883800127376617836845461907797821582241275819169956175859177936088675891676383345884900020241274771962959018583 : Int) * 1395593478416422112103518232504538501397742538665471456970680929528180767344041554431612604376306490270187796170738754152806012682317687395 * 8027414711977681821429040254575665071345810651648624237350809311067306997463636784235670494433285294392654585952695038080675807350710652648865467512347990949888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P02LogY) * q11EdgeS005G034082P02LogP6) / ((1 : Rat) - (q11EdgeS005G034082P02LogY ^ 2))))) = N3.frac (-3525984640967151206569745454809009121260119047535883800127376617836845461907797821582241275819169956175859177936088675891676383345884900020241274771962959018583) (40137073559888409107145201272878325356729053258243121186754046555336534987318183921178352472166426471963272929763475190403379036753553263244327337561739954749440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (40137073559888409107145201272878325356729053258243121186754046555336534987318183921178352472166426471963272929763475190403379036753553263244327337561739954749440 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1007042213947 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (40137073559888409107145201272878325356729053258243121186754046555336534987318183921178352472166426471963272929763475190403379036753553263244327337561739954749440 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-3525984640967151206569745454809009121260119047535883800127376617836845461907797821582241275819169956175859177936088675891676383345884900020241274771962959018583 : Int) * 1007042213947 + (1 : Int) * 40137073559888409107145201272878325356729053258243121186754046555336534987318183921178352472166426471963272929763475190403379036753553263244327337561739954749440) * (40137073559888409107145201272878325356729053258243121186754046555336534987318183921178352472166426471963272929763475190403379036753553263244327337561739954749440 : Int) = (-3525984640927294810279688047036311477539662955042909889740368016788006507862793905240256240137931315108055763640928995636795888093962873556805035280014066367063 : Int) * 40137073559888409107145201272878325356729053258243121186754046555336534987318183921178352472166426471963272929763475190403379036753553263244327337561739954749440 * 1007042213947 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P02LogY) * q11EdgeS005G034082P02LogP6) / ((1 : Rat) - (q11EdgeS005G034082P02LogY ^ 2))))) + ((q11EdgeS005G034082P02LogUp - q11EdgeS005G034082P02LogDown) / q11EdgeS005G034082P02LogDown)) = N3.frac (-3525984640927294810279688047036311477539662955042909889740368016788006507862793905240256240137931315108055763640928995636795888093962873556805035280014066367063) (40137073559888409107145201272878325356729053258243121186754046555336534987318183921178352472166426471963272929763475190403379036753553263244327337561739954749440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G034082P02LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (40137073559888409107145201272878325356729053258243121186754046555336534987318183921178352472166426471963272929763475190403379036753553263244327337561739954749440 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (3827769618977394972528953673637230430291085553955375784564404159101155756694620506398997542587893149563147824264857787170732406306605650257523282772230144000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-3525984640927294810279688047036311477539662955042909889740368016788006507862793905240256240137931315108055763640928995636795888093962873556805035280014066367063 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 40137073559888409107145201272878325356729053258243121186754046555336534987318183921178352472166426471963272929763475190403379036753553263244327337561739954749440) * (3827769618977394972528953673637230430291085553955375784564404159101155756694620506398997542587893149563147824264857787170732406306605650257523282772230144000000000000000000000 : Int) = (-2989471818436724927059965808616317140003919256890333912320862316030222179946753306290140171054920695218683625186870043466691050911562703774615094897210799808121226108767200423 : Int) * 40137073559888409107145201272878325356729053258243121186754046555336534987318183921178352472166426471963272929763475190403379036753553263244327337561739954749440 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P02LogY) * q11EdgeS005G034082P02LogP6) / ((1 : Rat) - (q11EdgeS005G034082P02LogY ^ 2))))) + ((q11EdgeS005G034082P02LogUp - q11EdgeS005G034082P02LogDown) / q11EdgeS005G034082P02LogDown)) + ((q11EdgeS005G034082P02LogK : Rat) * L2.lo)) = N3.frac (-2989471818436724927059965808616317140003919256890333912320862316030222179946753306290140171054920695218683625186870043466691050911562703774615094897210799808121226108767200423) (3827769618977394972528953673637230430291085553955375784564404159101155756694620506398997542587893149563147824264857787170732406306605650257523282772230144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3827769618977394972528953673637230430291085553955375784564404159101155756694620506398997542587893149563147824264857787170732406306605650257523282772230144000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-858713912402 : Int) * 3827769618977394972528953673637230430291085553955375784564404159101155756694620506398997542587893149563147824264857787170732406306605650257523282772230144000000000000000000000 ≤ (-2989471818440525963677202213522431132532851391182444617943559612199565841650771666326519698215321297851765534003826173677935851380972665442872986981241373299280124208433961817 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-2989471818440525963677202213522431132532851391182444617943559612199565841650771666326519698215321297851765534003826173677935851380972665442872986981241373299280124208433961817 : Int) * 1099511627776 < ((-858713912402 : Int)+1) * 3827769618977394972528953673637230430291085553955375784564404159101155756694620506398997542587893149563147824264857787170732406306605650257523282772230144000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P02LogY) * q11EdgeS005G034082P02LogP6) / ((1 : Rat) - (q11EdgeS005G034082P02LogY ^ 2))))) + ((q11EdgeS005G034082P02LogK : Rat) * L2.hi))) = N3.frac (-858713912402) 1099511627776 := root129_rdn_cert (-858713912402 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3827769618977394972528953673637230430291085553955375784564404159101155756694620506398997542587893149563147824264857787170732406306605650257523282772230144000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-858713912400 : Int)-1) * 3827769618977394972528953673637230430291085553955375784564404159101155756694620506398997542587893149563147824264857787170732406306605650257523282772230144000000000000000000000 < (-2989471818436724927059965808616317140003919256890333912320862316030222179946753306290140171054920695218683625186870043466691050911562703774615094897210799808121226108767200423 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-2989471818436724927059965808616317140003919256890333912320862316030222179946753306290140171054920695218683625186870043466691050911562703774615094897210799808121226108767200423 : Int) * 1099511627776 ≤ (-858713912400 : Int) * 3827769618977394972528953673637230430291085553955375784564404159101155756694620506398997542587893149563147824264857787170732406306605650257523282772230144000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P02LogY) * q11EdgeS005G034082P02LogP6) / ((1 : Rat) - (q11EdgeS005G034082P02LogY ^ 2))))) + ((q11EdgeS005G034082P02LogUp - q11EdgeS005G034082P02LogDown) / q11EdgeS005G034082P02LogDown)) + ((q11EdgeS005G034082P02LogK : Rat) * L2.lo))) = N3.frac (-858713912400) 1099511627776 := root129_rup_cert (-858713912400 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G034082P02LogPositive.lo = N3.frac (-429356956201) (549755813888) := by simp only [q11EdgeS005G034082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G034082P02LogPositive.hi = N3.frac (-53669619525) (68719476736) := by simp only [q11EdgeS005G034082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-858713912402 : Int) * 549755813888 = (-429356956201 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P02LogY) * q11EdgeS005G034082P02LogP6) / ((1 : Rat) - (q11EdgeS005G034082P02LogY ^ 2))))) + ((q11EdgeS005G034082P02LogK : Rat) * L2.hi))) = q11EdgeS005G034082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-858713912400 : Int) * 68719476736 = (-53669619525 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G034082P02LogY * q11EdgeS005G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P02LogY) * q11EdgeS005G034082P02LogP6) / ((1 : Rat) - (q11EdgeS005G034082P02LogY ^ 2))))) + ((q11EdgeS005G034082P02LogUp - q11EdgeS005G034082P02LogDown) / q11EdgeS005G034082P02LogDown)) + ((q11EdgeS005G034082P02LogK : Rat) * L2.lo))) = q11EdgeS005G034082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G034082P02LogValue : QI := ⟨((-429356956201 : Rat) / 549755813888), ((-53669619525 : Rat) / 68719476736)⟩
theorem q11EdgeS005G034082P02LogValue_exact : logI q11EdgeS005G034082P02LogArgument = q11EdgeS005G034082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G034082P02LogArgument q11EdgeS005G034082P02LogK q11EdgeS005G034082P02LogPositive q11EdgeS005G034082P02LogValue q11EdgeS005G034082P02LogK_exact q11EdgeS005G034082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P02LogArgument = N3.frac (34900095956373401340741834194256351556952913161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (76209439451589562229298702971681882604025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 76209439451589562229298702971681882604025000000 < (34900095956373401340741834194256351556952913161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G034082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082P02LogPositive.lo = N3.frac (-429356956201) (549755813888) := by simp only [q11EdgeS005G034082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G034082P02LogPositive.hi = N3.frac (-53669619525) (68719476736) := by simp only [q11EdgeS005G034082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G034082P02LogValue.lo = N3.frac (-429356956201) (549755813888) := by simp only [q11EdgeS005G034082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G034082P02LogValue.hi = N3.frac (-53669619525) (68719476736) := by simp only [q11EdgeS005G034082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-429356956201 : Int) * 549755813888 = (-429356956201 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082P02LogPositive.lo = q11EdgeS005G034082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-53669619525 : Int) * 68719476736 = (-53669619525 : Int) * 68719476736 := by decide +kernel
  have hBridge20 : q11EdgeS005G034082P02LogPositive.hi = q11EdgeS005G034082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G034082P02AtanMagnitude : Rat := ((166711583959883261408131 : Rat) / 84305063489450000000000)
def q11EdgeS005G034082P02AtanReduced : Rat := ((84305063489450000000000 : Rat) / 166711583959883261408131)
def q11EdgeS005G034082P02AtanRatio : Rat := ((1898543019016738591869 : Rat) / 417728231409216522816262)
def q11EdgeS005G034082P02AtanDown : Rat := ((4997196665 : Rat) / 1099511627776)
def q11EdgeS005G034082P02AtanUp : Rat := ((2498598333 : Rat) / 549755813888)
def q11EdgeS005G034082P02AtanIndex : Nat := 2
theorem q11EdgeS005G034082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G034082P02AtanArgument = q11EdgeS005G034082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G034082P02AtanArgument = N3.frac (-166711583959883261408131) (84305063489450000000000) := by simp only [q11EdgeS005G034082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-166711583959883261408131 : Int) * 1 < (0 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G034082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G034082P02AtanArgument) = N3.frac (166711583959883261408131) (84305063489450000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-166711583959883261408131) (84305063489450000000000))
  have hBridge8 : q11EdgeS005G034082P02AtanMagnitude = N3.frac (166711583959883261408131) (84305063489450000000000) := by simp only [q11EdgeS005G034082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (166711583959883261408131 : Int) * 84305063489450000000000 = (166711583959883261408131 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G034082P02AtanArgument) = q11EdgeS005G034082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G034082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G034082P02AtanMagnitude = q11EdgeS005G034082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G034082P02AtanMagnitude = N3.frac (166711583959883261408131) (84305063489450000000000) := by simp only [q11EdgeS005G034082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 84305063489450000000000 < (166711583959883261408131 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G034082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (166711583959883261408131 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (166711583959883261408131 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 84305063489450000000000 * (166711583959883261408131 : Int) = (84305063489450000000000 : Int) * 1 * (166711583959883261408131 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G034082P02AtanMagnitude) = N3.frac (84305063489450000000000) (166711583959883261408131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G034082P02AtanReduced = N3.frac (84305063489450000000000) (166711583959883261408131) := by simp only [q11EdgeS005G034082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (166711583959883261408131 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (166711583959883261408131 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (84305063489450000000000 : Int) * 166711583959883261408131 = (84305063489450000000000 : Int) * 166711583959883261408131 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G034082P02AtanMagnitude) = q11EdgeS005G034082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G034082P02AtanIndex_exact : atIdx q11EdgeS005G034082P02AtanReduced = q11EdgeS005G034082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G034082P02AtanReduced = N3.frac (84305063489450000000000) (166711583959883261408131) := by simp only [q11EdgeS005G034082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (166711583959883261408131 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 166711583959883261408131 ≤ (84305063489450000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (166711583959883261408131 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 166711583959883261408131 ≤ (84305063489450000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (166711583959883261408131 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (84305063489450000000000 : Int) * 8 < (5 : Int) * 166711583959883261408131 := by decide +kernel
  have hBridge37 : q11EdgeS005G034082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G034082P02AtanIndex]
theorem q11EdgeS005G034082P02AtanRatio_exact : (q11EdgeS005G034082P02AtanReduced - (q11EdgeS005G034082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G034082P02AtanReduced * ((q11EdgeS005G034082P02AtanIndex : Rat) / 4)) = q11EdgeS005G034082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G034082P02AtanReduced = N3.frac (84305063489450000000000) (166711583959883261408131) := by simp only [q11EdgeS005G034082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G034082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G034082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G034082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G034082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (166711583959883261408131 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (333423167919766522816262 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((84305063489450000000000 : Int) * 2 - (1 : Int) * 166711583959883261408131) * (333423167919766522816262 : Int) = (1898543019016738591869 : Int) * 166711583959883261408131 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082P02AtanReduced - ((q11EdgeS005G034082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1898543019016738591869) (333423167919766522816262) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (166711583959883261408131 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (166711583959883261408131 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84305063489450000000000 : Int) * (1 : Int) * (166711583959883261408131 : Int) = (42152531744725000000000 : Int) * 166711583959883261408131 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P02AtanReduced * ((q11EdgeS005G034082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (42152531744725000000000) (166711583959883261408131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (166711583959883261408131 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (166711583959883261408131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 166711583959883261408131 + (42152531744725000000000 : Int) * 1) * (166711583959883261408131 : Int) = (208864115704608261408131 : Int) * 1 * 166711583959883261408131 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G034082P02AtanReduced * ((q11EdgeS005G034082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (208864115704608261408131) (166711583959883261408131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (333423167919766522816262 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (166711583959883261408131 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (417728231409216522816262 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (208864115704608261408131 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1898543019016738591869 : Int) * 166711583959883261408131 * (417728231409216522816262 : Int) = (1898543019016738591869 : Int) * 333423167919766522816262 * (208864115704608261408131 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G034082P02AtanReduced - ((q11EdgeS005G034082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082P02AtanReduced * ((q11EdgeS005G034082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1898543019016738591869) (417728231409216522816262) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G034082P02AtanRatio = N3.frac (1898543019016738591869) (417728231409216522816262) := by simp only [q11EdgeS005G034082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (417728231409216522816262 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (417728231409216522816262 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1898543019016738591869 : Int) * 417728231409216522816262 = (1898543019016738591869 : Int) * 417728231409216522816262 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G034082P02AtanReduced - ((q11EdgeS005G034082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082P02AtanReduced * ((q11EdgeS005G034082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G034082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G034082P02AtanDown_exact : rdn q11EdgeS005G034082P02AtanRatio = q11EdgeS005G034082P02AtanDown := by
  have hBridge1 : q11EdgeS005G034082P02AtanRatio = N3.frac (1898543019016738591869) (417728231409216522816262) := by simp only [q11EdgeS005G034082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (417728231409216522816262 : Nat) := by decide +kernel
  have hInt3 : (4997196665 : Int) * 417728231409216522816262 ≤ (1898543019016738591869 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1898543019016738591869 : Int) * 1099511627776 < ((4997196665 : Int)+1) * 417728231409216522816262 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G034082P02AtanRatio) = N3.frac (4997196665) 1099511627776 := root129_rdn_cert (4997196665 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082P02AtanDown = N3.frac (4997196665) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4997196665 : Int) * 1099511627776 = (4997196665 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G034082P02AtanRatio) = q11EdgeS005G034082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G034082P02AtanUp_exact : rup q11EdgeS005G034082P02AtanRatio = q11EdgeS005G034082P02AtanUp := by
  have hBridge1 : q11EdgeS005G034082P02AtanRatio = N3.frac (1898543019016738591869) (417728231409216522816262) := by simp only [q11EdgeS005G034082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (417728231409216522816262 : Nat) := by decide +kernel
  have hInt3 : ((4997196666 : Int)-1) * 417728231409216522816262 < (1898543019016738591869 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1898543019016738591869 : Int) * 1099511627776 ≤ (4997196666 : Int) * 417728231409216522816262 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G034082P02AtanRatio) = N3.frac (4997196666) 1099511627776 := root129_rup_cert (4997196666 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082P02AtanUp = N3.frac (2498598333) (549755813888) := by simp only [q11EdgeS005G034082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4997196666 : Int) * 549755813888 = (2498598333 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G034082P02AtanRatio) = q11EdgeS005G034082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G034082P02AtanH0 : Rat := ((1789486844169945018078228636293158800348099464295619334990689095858178686912527682960204975575178715315931303311939515996593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G034082P02AtanH1 : Rat := ((493406890125899630490535267856970853830701909737633442257699129677352219644531296186737597941644671 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G034082P02AtanH2 : Rat := ((1224406950373753614985272145500971976057388107393257839271860177175457215893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G034082P02AtanH3 : Rat := ((144686337561660384200646630590608924723657099800799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G034082P02AtanH4 : Rat := ((13297959267990342737667911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G034082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082P02AtanP1 : Rat := ((24971974508687122225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G034082P02AtanP2 : Rat := ((623599510862519439437632617552088950625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G034082P02AtanP3 : Rat := ((15572511088888593617703777607712217510060936080651365140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G034082P02AtanP4 : Rat := ((388876349947973500341504535138808138922109325387840352612407280652213687890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G034082P02AtanP5 : Rat := ((9711010297932086959613710731648399942698005203438495359964507667992503681061304312586361806640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G034082P02AtanP6 : Rat := ((242503101613558211673625818408593130246479873169033985913358205852270317888419624091788624364560949046421426025390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G034082P02AtanH6_exact : hsum (-q11EdgeS005G034082P02AtanDown ^ 2) 6 0 = q11EdgeS005G034082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G034082P02AtanDown = N3.frac (4997196665) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4997196665 : Int) * (4997196665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24971974508687122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P02AtanDown ^ 2) = (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) := pow_two q11EdgeS005G034082P02AtanDown
  have hBridge8 : (q11EdgeS005G034082P02AtanDown ^ 2) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P02AtanDown ^ 2)) = N3.frac (-24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G034082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G034082P02AtanH5_exact : hsum (-q11EdgeS005G034082P02AtanDown ^ 2) 5 1 = q11EdgeS005G034082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G034082P02AtanDown = N3.frac (4997196665) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4997196665 : Int) * (4997196665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24971974508687122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P02AtanDown ^ 2) = (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) := pow_two q11EdgeS005G034082P02AtanDown
  have hBridge8 : (q11EdgeS005G034082P02AtanDown ^ 2) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P02AtanDown ^ 2)) = N3.frac (-24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-24971974508687122225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P02AtanDown ^ 2)) * q11EdgeS005G034082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082P02AtanDown ^ 2)) * q11EdgeS005G034082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082P02AtanDown ^ 2)) * q11EdgeS005G034082P02AtanH6)) = q11EdgeS005G034082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P02AtanDown ^ 2) 5 0 q11EdgeS005G034082P02AtanH6 q11EdgeS005G034082P02AtanH5 q11EdgeS005G034082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f496727196f0b03e : q11EdgeS005G034082P02AtanH4 = N3.frac (13297959267990342737667911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G034082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P02AtanH4_exact : hsum (-q11EdgeS005G034082P02AtanDown ^ 2) 4 2 = q11EdgeS005G034082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G034082P02AtanDown = N3.frac (4997196665) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4997196665 : Int) * (4997196665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24971974508687122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P02AtanDown ^ 2) = (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) := pow_two q11EdgeS005G034082P02AtanDown
  have hBridge8 : (q11EdgeS005G034082P02AtanDown ^ 2) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P02AtanDown ^ 2)) = N3.frac (-24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P02AtanH4 = N3.frac (13297959267990342737667911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f496727196f0b03e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-24971974508687122225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-24971974508687122225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P02AtanDown ^ 2)) * q11EdgeS005G034082P02AtanH5) = N3.frac (-24971974508687122225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-24971974508687122225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297959267990342737667911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082P02AtanDown ^ 2)) * q11EdgeS005G034082P02AtanH5)) = N3.frac (13297959267990342737667911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297959267990342737667911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297959267990342737667911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082P02AtanDown ^ 2)) * q11EdgeS005G034082P02AtanH5)) = q11EdgeS005G034082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P02AtanDown ^ 2) 4 1 q11EdgeS005G034082P02AtanH5 q11EdgeS005G034082P02AtanH4 q11EdgeS005G034082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_569d41a96b58cca7 : q11EdgeS005G034082P02AtanH3 = N3.frac (144686337561660384200646630590608924723657099800799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G034082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P02AtanH3_exact : hsum (-q11EdgeS005G034082P02AtanDown ^ 2) 3 3 = q11EdgeS005G034082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G034082P02AtanDown = N3.frac (4997196665) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4997196665 : Int) * (4997196665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24971974508687122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P02AtanDown ^ 2) = (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) := pow_two q11EdgeS005G034082P02AtanDown
  have hBridge8 : (q11EdgeS005G034082P02AtanDown ^ 2) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P02AtanDown ^ 2)) = N3.frac (-24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P02AtanH3 = N3.frac (144686337561660384200646630590608924723657099800799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_569d41a96b58cca7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P02AtanH4 = N3.frac (13297959267990342737667911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f496727196f0b03e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-24971974508687122225 : Int) * (13297959267990342737667911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-332076299857814502595406900442031754317421975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P02AtanDown ^ 2)) * q11EdgeS005G034082P02AtanH4) = N3.frac (-332076299857814502595406900442031754317421975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-332076299857814502595406900442031754317421975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144686337561660384200646630590608924723657099800799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082P02AtanDown ^ 2)) * q11EdgeS005G034082P02AtanH4)) = N3.frac (144686337561660384200646630590608924723657099800799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144686337561660384200646630590608924723657099800799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144686337561660384200646630590608924723657099800799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082P02AtanDown ^ 2)) * q11EdgeS005G034082P02AtanH4)) = q11EdgeS005G034082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P02AtanDown ^ 2) 3 2 q11EdgeS005G034082P02AtanH4 q11EdgeS005G034082P02AtanH3 q11EdgeS005G034082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a089ecdd2595d810 : q11EdgeS005G034082P02AtanH2 = N3.frac (1224406950373753614985272145500971976057388107393257839271860177175457215893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G034082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P02AtanH2_exact : hsum (-q11EdgeS005G034082P02AtanDown ^ 2) 2 4 = q11EdgeS005G034082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G034082P02AtanDown = N3.frac (4997196665) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4997196665 : Int) * (4997196665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24971974508687122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P02AtanDown ^ 2) = (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) := pow_two q11EdgeS005G034082P02AtanDown
  have hBridge8 : (q11EdgeS005G034082P02AtanDown ^ 2) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P02AtanDown ^ 2)) = N3.frac (-24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P02AtanH2 = N3.frac (1224406950373753614985272145500971976057388107393257839271860177175457215893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a089ecdd2595d810
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P02AtanH3 = N3.frac (144686337561660384200646630590608924723657099800799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_569d41a96b58cca7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-24971974508687122225 : Int) * (144686337561660384200646630590608924723657099800799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-3613103533345083190604502774111082211646628309219741282584064065657775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P02AtanDown ^ 2)) * q11EdgeS005G034082P02AtanH3) = N3.frac (-3613103533345083190604502774111082211646628309219741282584064065657775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-3613103533345083190604502774111082211646628309219741282584064065657775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224406950373753614985272145500971976057388107393257839271860177175457215893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082P02AtanDown ^ 2)) * q11EdgeS005G034082P02AtanH3)) = N3.frac (1224406950373753614985272145500971976057388107393257839271860177175457215893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224406950373753614985272145500971976057388107393257839271860177175457215893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224406950373753614985272145500971976057388107393257839271860177175457215893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082P02AtanDown ^ 2)) * q11EdgeS005G034082P02AtanH3)) = q11EdgeS005G034082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P02AtanDown ^ 2) 2 3 q11EdgeS005G034082P02AtanH3 q11EdgeS005G034082P02AtanH2 q11EdgeS005G034082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d00e3c5918d918fe : q11EdgeS005G034082P02AtanH1 = N3.frac (493406890125899630490535267856970853830701909737633442257699129677352219644531296186737597941644671) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G034082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P02AtanH1_exact : hsum (-q11EdgeS005G034082P02AtanDown ^ 2) 1 5 = q11EdgeS005G034082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G034082P02AtanDown = N3.frac (4997196665) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4997196665 : Int) * (4997196665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24971974508687122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P02AtanDown ^ 2) = (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) := pow_two q11EdgeS005G034082P02AtanDown
  have hBridge8 : (q11EdgeS005G034082P02AtanDown ^ 2) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P02AtanDown ^ 2)) = N3.frac (-24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P02AtanH1 = N3.frac (493406890125899630490535267856970853830701909737633442257699129677352219644531296186737597941644671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d00e3c5918d918fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P02AtanH2 = N3.frac (1224406950373753614985272145500971976057388107393257839271860177175457215893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a089ecdd2595d810
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-24971974508687122225 : Int) * (1224406950373753614985272145500971976057388107393257839271860177175457215893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-6115171830598542714746268195684642522834926753347600067481729580537010796670868566644140704385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P02AtanDown ^ 2)) * q11EdgeS005G034082P02AtanH2) = N3.frac (-6115171830598542714746268195684642522834926753347600067481729580537010796670868566644140704385) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-6115171830598542714746268195684642522834926753347600067481729580537010796670868566644140704385 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493406890125899630490535267856970853830701909737633442257699129677352219644531296186737597941644671 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082P02AtanDown ^ 2)) * q11EdgeS005G034082P02AtanH2)) = N3.frac (493406890125899630490535267856970853830701909737633442257699129677352219644531296186737597941644671) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493406890125899630490535267856970853830701909737633442257699129677352219644531296186737597941644671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493406890125899630490535267856970853830701909737633442257699129677352219644531296186737597941644671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082P02AtanDown ^ 2)) * q11EdgeS005G034082P02AtanH2)) = q11EdgeS005G034082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P02AtanDown ^ 2) 1 4 q11EdgeS005G034082P02AtanH2 q11EdgeS005G034082P02AtanH1 q11EdgeS005G034082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_517a488c8ff2ebda : q11EdgeS005G034082P02AtanH0 = N3.frac (1789486844169945018078228636293158800348099464295619334990689095858178686912527682960204975575178715315931303311939515996593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G034082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P02AtanH0_exact : hsum (-q11EdgeS005G034082P02AtanDown ^ 2) 0 6 = q11EdgeS005G034082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G034082P02AtanDown = N3.frac (4997196665) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4997196665 : Int) * (4997196665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24971974508687122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P02AtanDown ^ 2) = (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) := pow_two q11EdgeS005G034082P02AtanDown
  have hBridge8 : (q11EdgeS005G034082P02AtanDown ^ 2) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P02AtanDown ^ 2)) = N3.frac (-24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P02AtanH0 = N3.frac (1789486844169945018078228636293158800348099464295619334990689095858178686912527682960204975575178715315931303311939515996593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_517a488c8ff2ebda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P02AtanH1 = N3.frac (493406890125899630490535267856970853830701909737633442257699129677352219644531296186737597941644671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d00e3c5918d918fe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-24971974508687122225 : Int) * (493406890125899630490535267856970853830701909737633442257699129677352219644531296186737597941644671 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-12321344282634553323349904928428562386650135032559400957838224490115145143264918139254247956801869149594865174496912975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P02AtanDown ^ 2)) * q11EdgeS005G034082P02AtanH1) = N3.frac (-12321344282634553323349904928428562386650135032559400957838224490115145143264918139254247956801869149594865174496912975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-12321344282634553323349904928428562386650135032559400957838224490115145143264918139254247956801869149594865174496912975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789486844169945018078228636293158800348099464295619334990689095858178686912527682960204975575178715315931303311939515996593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082P02AtanDown ^ 2)) * q11EdgeS005G034082P02AtanH1)) = N3.frac (1789486844169945018078228636293158800348099464295619334990689095858178686912527682960204975575178715315931303311939515996593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789486844169945018078228636293158800348099464295619334990689095858178686912527682960204975575178715315931303311939515996593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789486844169945018078228636293158800348099464295619334990689095858178686912527682960204975575178715315931303311939515996593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082P02AtanDown ^ 2)) * q11EdgeS005G034082P02AtanH1)) = q11EdgeS005G034082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P02AtanDown ^ 2) 0 5 q11EdgeS005G034082P02AtanH1 q11EdgeS005G034082P02AtanH0 q11EdgeS005G034082P02AtanH1_exact hBridge33
theorem q11EdgeS005G034082P02AtanP0_exact : (q11EdgeS005G034082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G034082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G034082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e3fcab12c5768b70 : q11EdgeS005G034082P02AtanP1 = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G034082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P02AtanP1_exact : (q11EdgeS005G034082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G034082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G034082P02AtanP1 = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e3fcab12c5768b70
  have hBridge2 : q11EdgeS005G034082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P02AtanDown = N3.frac (4997196665) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4997196665 : Int) * (4997196665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24971974508687122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P02AtanDown ^ 2) = (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) := pow_two q11EdgeS005G034082P02AtanDown
  have hBridge10 : (q11EdgeS005G034082P02AtanDown ^ 2) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (24971974508687122225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24971974508687122225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P02AtanP0 * (q11EdgeS005G034082P02AtanDown ^ 2)) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24971974508687122225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (24971974508687122225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P02AtanP0 * (q11EdgeS005G034082P02AtanDown ^ 2)) = q11EdgeS005G034082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P02AtanDown ^ 2) 0 q11EdgeS005G034082P02AtanP0 q11EdgeS005G034082P02AtanP1 q11EdgeS005G034082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_16699ff02b8406f6 : q11EdgeS005G034082P02AtanP2 = N3.frac (623599510862519439437632617552088950625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G034082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P02AtanP2_exact : (q11EdgeS005G034082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G034082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G034082P02AtanP2 = N3.frac (623599510862519439437632617552088950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_16699ff02b8406f6
  have hBridge2 : q11EdgeS005G034082P02AtanP1 = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e3fcab12c5768b70
  have hBridge3 : q11EdgeS005G034082P02AtanDown = N3.frac (4997196665) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4997196665 : Int) * (4997196665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24971974508687122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P02AtanDown ^ 2) = (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) := pow_two q11EdgeS005G034082P02AtanDown
  have hBridge10 : (q11EdgeS005G034082P02AtanDown ^ 2) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24971974508687122225 : Int) * (24971974508687122225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (623599510862519439437632617552088950625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P02AtanP1 * (q11EdgeS005G034082P02AtanDown ^ 2)) = N3.frac (623599510862519439437632617552088950625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (623599510862519439437632617552088950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (623599510862519439437632617552088950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P02AtanP1 * (q11EdgeS005G034082P02AtanDown ^ 2)) = q11EdgeS005G034082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P02AtanDown ^ 2) 1 q11EdgeS005G034082P02AtanP1 q11EdgeS005G034082P02AtanP2 q11EdgeS005G034082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7e40a23108b324ea : q11EdgeS005G034082P02AtanP3 = N3.frac (15572511088888593617703777607712217510060936080651365140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G034082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P02AtanP3_exact : (q11EdgeS005G034082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G034082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G034082P02AtanP3 = N3.frac (15572511088888593617703777607712217510060936080651365140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e40a23108b324ea
  have hBridge2 : q11EdgeS005G034082P02AtanP2 = N3.frac (623599510862519439437632617552088950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_16699ff02b8406f6
  have hBridge3 : q11EdgeS005G034082P02AtanDown = N3.frac (4997196665) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4997196665 : Int) * (4997196665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24971974508687122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P02AtanDown ^ 2) = (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) := pow_two q11EdgeS005G034082P02AtanDown
  have hBridge10 : (q11EdgeS005G034082P02AtanDown ^ 2) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (623599510862519439437632617552088950625 : Int) * (24971974508687122225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (15572511088888593617703777607712217510060936080651365140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P02AtanP2 * (q11EdgeS005G034082P02AtanDown ^ 2)) = N3.frac (15572511088888593617703777607712217510060936080651365140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15572511088888593617703777607712217510060936080651365140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (15572511088888593617703777607712217510060936080651365140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P02AtanP2 * (q11EdgeS005G034082P02AtanDown ^ 2)) = q11EdgeS005G034082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P02AtanDown ^ 2) 2 q11EdgeS005G034082P02AtanP2 q11EdgeS005G034082P02AtanP3 q11EdgeS005G034082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_29e738a15021828d : q11EdgeS005G034082P02AtanP4 = N3.frac (388876349947973500341504535138808138922109325387840352612407280652213687890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G034082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P02AtanP4_exact : (q11EdgeS005G034082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G034082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G034082P02AtanP4 = N3.frac (388876349947973500341504535138808138922109325387840352612407280652213687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_29e738a15021828d
  have hBridge2 : q11EdgeS005G034082P02AtanP3 = N3.frac (15572511088888593617703777607712217510060936080651365140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e40a23108b324ea
  have hBridge3 : q11EdgeS005G034082P02AtanDown = N3.frac (4997196665) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4997196665 : Int) * (4997196665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24971974508687122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P02AtanDown ^ 2) = (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) := pow_two q11EdgeS005G034082P02AtanDown
  have hBridge10 : (q11EdgeS005G034082P02AtanDown ^ 2) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15572511088888593617703777607712217510060936080651365140625 : Int) * (24971974508687122225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (388876349947973500341504535138808138922109325387840352612407280652213687890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P02AtanP3 * (q11EdgeS005G034082P02AtanDown ^ 2)) = N3.frac (388876349947973500341504535138808138922109325387840352612407280652213687890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (388876349947973500341504535138808138922109325387840352612407280652213687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (388876349947973500341504535138808138922109325387840352612407280652213687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P02AtanP3 * (q11EdgeS005G034082P02AtanDown ^ 2)) = q11EdgeS005G034082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P02AtanDown ^ 2) 3 q11EdgeS005G034082P02AtanP3 q11EdgeS005G034082P02AtanP4 q11EdgeS005G034082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b94020107a543f5f : q11EdgeS005G034082P02AtanP5 = N3.frac (9711010297932086959613710731648399942698005203438495359964507667992503681061304312586361806640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G034082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P02AtanP5_exact : (q11EdgeS005G034082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G034082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G034082P02AtanP5 = N3.frac (9711010297932086959613710731648399942698005203438495359964507667992503681061304312586361806640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b94020107a543f5f
  have hBridge2 : q11EdgeS005G034082P02AtanP4 = N3.frac (388876349947973500341504535138808138922109325387840352612407280652213687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_29e738a15021828d
  have hBridge3 : q11EdgeS005G034082P02AtanDown = N3.frac (4997196665) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4997196665 : Int) * (4997196665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24971974508687122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P02AtanDown ^ 2) = (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) := pow_two q11EdgeS005G034082P02AtanDown
  have hBridge10 : (q11EdgeS005G034082P02AtanDown ^ 2) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (388876349947973500341504535138808138922109325387840352612407280652213687890625 : Int) * (24971974508687122225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9711010297932086959613710731648399942698005203438495359964507667992503681061304312586361806640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P02AtanP4 * (q11EdgeS005G034082P02AtanDown ^ 2)) = N3.frac (9711010297932086959613710731648399942698005203438495359964507667992503681061304312586361806640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9711010297932086959613710731648399942698005203438495359964507667992503681061304312586361806640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9711010297932086959613710731648399942698005203438495359964507667992503681061304312586361806640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P02AtanP4 * (q11EdgeS005G034082P02AtanDown ^ 2)) = q11EdgeS005G034082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P02AtanDown ^ 2) 4 q11EdgeS005G034082P02AtanP4 q11EdgeS005G034082P02AtanP5 q11EdgeS005G034082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e52d510973bced74 : q11EdgeS005G034082P02AtanP6 = N3.frac (242503101613558211673625818408593130246479873169033985913358205852270317888419624091788624364560949046421426025390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G034082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P02AtanP6_exact : (q11EdgeS005G034082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G034082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G034082P02AtanP6 = N3.frac (242503101613558211673625818408593130246479873169033985913358205852270317888419624091788624364560949046421426025390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e52d510973bced74
  have hBridge2 : q11EdgeS005G034082P02AtanP5 = N3.frac (9711010297932086959613710731648399942698005203438495359964507667992503681061304312586361806640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b94020107a543f5f
  have hBridge3 : q11EdgeS005G034082P02AtanDown = N3.frac (4997196665) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4997196665 : Int) * (4997196665 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (24971974508687122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P02AtanDown ^ 2) = (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanDown) := pow_two q11EdgeS005G034082P02AtanDown
  have hBridge10 : (q11EdgeS005G034082P02AtanDown ^ 2) = N3.frac (24971974508687122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9711010297932086959613710731648399942698005203438495359964507667992503681061304312586361806640625 : Int) * (24971974508687122225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (242503101613558211673625818408593130246479873169033985913358205852270317888419624091788624364560949046421426025390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P02AtanP5 * (q11EdgeS005G034082P02AtanDown ^ 2)) = N3.frac (242503101613558211673625818408593130246479873169033985913358205852270317888419624091788624364560949046421426025390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (242503101613558211673625818408593130246479873169033985913358205852270317888419624091788624364560949046421426025390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (242503101613558211673625818408593130246479873169033985913358205852270317888419624091788624364560949046421426025390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P02AtanP5 * (q11EdgeS005G034082P02AtanDown ^ 2)) = q11EdgeS005G034082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P02AtanDown ^ 2) 5 q11EdgeS005G034082P02AtanP5 q11EdgeS005G034082P02AtanP6 q11EdgeS005G034082P02AtanP5_exact hBridge19
def q11EdgeS005G034082P02AtanSeries : QI := ⟨((140539355253885421488188126440432819381129850864978056092481928236539838966064192771625503812415021223319280824504555725022361107618366745979598770922134177235 : Rat) / (9009 * 2 ^ 520)), ((140539355282009254177984900454629233091557191004291283273128766970794117127692395353982328662935052225127753529941443665332610475490378302195922897135662529069 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G034082P02AtanShifted : QI := ⟨((6903492814599343928019036753752589565566833069714476365625713449755722574720186595034214128919488537927299485988691399455530828375671038149850258240236200779878746118196788463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1380698562922550883298272916915894075181882707415259256558659860861383715286048347605080636311712074182501460480399375508706175650809307678153925789850814906293107212992282781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G034082P02AtanPositive : QI := ⟨((3251576032769548502696320808657185616204003855371126055018896604473139715550891982916640553228265396114833904719171243373339667441137111403266828605872173922403876733436919651 : Rat) / (859165191650390625 * 2 ^ 520)), ((16257880163861153002027656814079149746629971809164249794167868197398899506185652487412336992209923096221735790663571871334129232427324028956558609398933447128649765376580944657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G034082P02AtanValue : QI := ⟨((-1212325726635 : Rat) / 1099511627776), ((-1212325726633 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3e34e7263569029c : q11EdgeS005G034082P02AtanSeries.lo = N3.frac (140539355253885421488188126440432819381129850864978056092481928236539838966064192771625503812415021223319280824504555725022361107618366745979598770922134177235) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1edf7e050f8544b4 : q11EdgeS005G034082P02AtanSeries.hi = N3.frac (140539355282009254177984900454629233091557191004291283273128766970794117127692395353982328662935052225127753529941443665332610475490378302195922897135662529069) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P02AtanSeries_exact : atser q11EdgeS005G034082P02AtanRatio = q11EdgeS005G034082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G034082P02AtanRatio q11EdgeS005G034082P02AtanDown q11EdgeS005G034082P02AtanUp q11EdgeS005G034082P02AtanH0 q11EdgeS005G034082P02AtanP6 q11EdgeS005G034082P02AtanSeries
    q11EdgeS005G034082P02AtanDown_exact q11EdgeS005G034082P02AtanUp_exact q11EdgeS005G034082P02AtanH0_exact q11EdgeS005G034082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P02AtanDown = N3.frac (4997196665) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082P02AtanUp = N3.frac (2498598333) (549755813888) := by simp only [q11EdgeS005G034082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082P02AtanH0 = N3.frac (1789486844169945018078228636293158800348099464295619334990689095858178686912527682960204975575178715315931303311939515996593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_517a488c8ff2ebda
  have hBridge7 : q11EdgeS005G034082P02AtanP6 = N3.frac (242503101613558211673625818408593130246479873169033985913358205852270317888419624091788624364560949046421426025390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e52d510973bced74
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4997196665 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G034082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (4997196665 : Int) * (1789486844169945018078228636293158800348099464295619334990689095858178686912527682960204975575178715315931303311939515996593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (8942417689747423937573888850391671119414923482066355514924989355874355847213362484008913631660689532955756330279527604019888690962345 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanH0) = N3.frac (8942417689747423937573888850391671119414923482066355514924989355874355847213362484008913631660689532955756330279527604019888690962345) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4997196665 : Int) * (242503101613558211673625818408593130246479873169033985913358205852270317888419624091788624364560949046421426025390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1211835690635429214158807008209317197809619850189919615677890605235348715230500387632039767559521718764012080318626236572265625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanP6) = N3.frac (1211835690635429214158807008209317197809619850189919615677890605235348715230500387632039767559521718764012080318626236572265625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1211835690635429214158807008209317197809619850189919615677890605235348715230500387632039767559521718764012080318626236572265625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1211835690635429214158807008209317197809619850189919615677890605235348715230500387632039767559521718764012080318626236572265625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanP6) / (13 : Rat)) = N3.frac (1211835690635429214158807008209317197809619850189919615677890605235348715230500387632039767559521718764012080318626236572265625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((8942417689747423937573888850391671119414923482066355514924989355874355847213362484008913631660689532955756330279527604019888690962345 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1211835690635429214158807008209317197809619850189919615677890605235348715230500387632039767559521718764012080318626236572265625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (140539355253885421488188126440432819381129850864978056092481928236539838966064192771625503812415021223319280824504555725022361107618366745979598770922134177235 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanH0) - ((q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanP6) / (13 : Rat))) = N3.frac (140539355253885421488188126440432819381129850864978056092481928236539838966064192771625503812415021223319280824504555725022361107618366745979598770922134177235) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((8942417689747423937573888850391671119414923482066355514924989355874355847213362484008913631660689532955756330279527604019888690962345 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1211835690635429214158807008209317197809619850189919615677890605235348715230500387632039767559521718764012080318626236572265625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (140539355253885421488188126442112423648350555755802162605860041872703972078427421358955060191271214542628754361762562842859858209825287489301214734811294333485 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanH0) + ((q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanP6) / (13 : Rat))) = N3.frac (140539355253885421488188126442112423648350555755802162605860041872703972078427421358955060191271214542628754361762562842859858209825287489301214734811294333485) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((2498598333 : Int) * 1099511627776 - (4997196665 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G034082P02AtanUp - q11EdgeS005G034082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((140539355253885421488188126442112423648350555755802162605860041872703972078427421358955060191271214542628754361762562842859858209825287489301214734811294333485 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (140539355282009254177984900454629233091557191004291283273128766970794117127692395353982328662935052225127753529941443665332610475490378302195922897135662529069 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanH0) + ((q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G034082P02AtanUp - q11EdgeS005G034082P02AtanDown)) = N3.frac (140539355282009254177984900454629233091557191004291283273128766970794117127692395353982328662935052225127753529941443665332610475490378302195922897135662529069) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G034082P02AtanSeries.lo = N3.frac (140539355253885421488188126440432819381129850864978056092481928236539838966064192771625503812415021223319280824504555725022361107618366745979598770922134177235) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e34e7263569029c
  have hBridge52 : q11EdgeS005G034082P02AtanSeries.hi = N3.frac (140539355282009254177984900454629233091557191004291283273128766970794117127692395353982328662935052225127753529941443665332610475490378302195922897135662529069) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1edf7e050f8544b4
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (140539355253885421488188126440432819381129850864978056092481928236539838966064192771625503812415021223319280824504555725022361107618366745979598770922134177235 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (140539355253885421488188126440432819381129850864978056092481928236539838966064192771625503812415021223319280824504555725022361107618366745979598770922134177235 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanH0) - ((q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanP6) / (13 : Rat))) = q11EdgeS005G034082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (140539355282009254177984900454629233091557191004291283273128766970794117127692395353982328662935052225127753529941443665332610475490378302195922897135662529069 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (140539355282009254177984900454629233091557191004291283273128766970794117127692395353982328662935052225127753529941443665332610475490378302195922897135662529069 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanH0) + ((q11EdgeS005G034082P02AtanDown * q11EdgeS005G034082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G034082P02AtanUp - q11EdgeS005G034082P02AtanDown)) = q11EdgeS005G034082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a4700e6699e2dde6 : q11EdgeS005G034082P02AtanShifted.lo = N3.frac (6903492814599343928019036753752589565566833069714476365625713449755722574720186595034214128919488537927299485988691399455530828375671038149850258240236200779878746118196788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00c13fa62fc611c1 : q11EdgeS005G034082P02AtanShifted.hi = N3.frac (1380698562922550883298272916915894075181882707415259256558659860861383715286048347605080636311712074182501460480399375508706175650809307678153925789850814906293107212992282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P02AtanShifted_exact : atanS q11EdgeS005G034082P02AtanReduced = q11EdgeS005G034082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G034082P02AtanReduced q11EdgeS005G034082P02AtanRatio q11EdgeS005G034082P02AtanIndex q11EdgeS005G034082P02AtanSeries q11EdgeS005G034082P02AtanShifted
    q11EdgeS005G034082P02AtanIndex_exact q11EdgeS005G034082P02AtanRatio_exact q11EdgeS005G034082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082P02AtanSeries.lo = N3.frac (140539355253885421488188126440432819381129850864978056092481928236539838966064192771625503812415021223319280824504555725022361107618366745979598770922134177235) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e34e7263569029c
  have hBridge9 : q11EdgeS005G034082P02AtanSeries.hi = N3.frac (140539355282009254177984900454629233091557191004291283273128766970794117127692395353982328662935052225127753529941443665332610475490378302195922897135662529069) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1edf7e050f8544b4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (140539355253885421488188126440432819381129850864978056092481928236539838966064192771625503812415021223319280824504555725022361107618366745979598770922134177235 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6903492814599343928019036753752589565566833069714476365625713449755722574720186595034214128919488537927299485988691399455530828375671038149850258240236200779878746118196788463 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G034082P02AtanSeries.lo) = N3.frac (6903492814599343928019036753752589565566833069714476365625713449755722574720186595034214128919488537927299485988691399455530828375671038149850258240236200779878746118196788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (140539355282009254177984900454629233091557191004291283273128766970794117127692395353982328662935052225127753529941443665332610475490378302195922897135662529069 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1380698562922550883298272916915894075181882707415259256558659860861383715286048347605080636311712074182501460480399375508706175650809307678153925789850814906293107212992282781 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G034082P02AtanSeries.hi) = N3.frac (1380698562922550883298272916915894075181882707415259256558659860861383715286048347605080636311712074182501460480399375508706175650809307678153925789850814906293107212992282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G034082P02AtanShifted.lo = N3.frac (6903492814599343928019036753752589565566833069714476365625713449755722574720186595034214128919488537927299485988691399455530828375671038149850258240236200779878746118196788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4700e6699e2dde6
  have hBridge21 : q11EdgeS005G034082P02AtanShifted.hi = N3.frac (1380698562922550883298272916915894075181882707415259256558659860861383715286048347605080636311712074182501460480399375508706175650809307678153925789850814906293107212992282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00c13fa62fc611c1
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6903492814599343928019036753752589565566833069714476365625713449755722574720186595034214128919488537927299485988691399455530828375671038149850258240236200779878746118196788463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6903492814599343928019036753752589565566833069714476365625713449755722574720186595034214128919488537927299485988691399455530828375671038149850258240236200779878746118196788463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G034082P02AtanSeries.lo) = q11EdgeS005G034082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1380698562922550883298272916915894075181882707415259256558659860861383715286048347605080636311712074182501460480399375508706175650809307678153925789850814906293107212992282781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1380698562922550883298272916915894075181882707415259256558659860861383715286048347605080636311712074182501460480399375508706175650809307678153925789850814906293107212992282781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G034082P02AtanSeries.hi) = q11EdgeS005G034082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G034082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_894773546e5f7248 : q11EdgeS005G034082P02AtanPositive.lo = N3.frac (3251576032769548502696320808657185616204003855371126055018896604473139715550891982916640553228265396114833904719171243373339667441137111403266828605872173922403876733436919651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4eca323606896edc : q11EdgeS005G034082P02AtanPositive.hi = N3.frac (16257880163861153002027656814079149746629971809164249794167868197398899506185652487412336992209923096221735790663571871334129232427324028956558609398933447128649765376580944657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P02AtanPositive_exact : atanP q11EdgeS005G034082P02AtanMagnitude = q11EdgeS005G034082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G034082P02AtanMagnitude q11EdgeS005G034082P02AtanReduced q11EdgeS005G034082P02AtanShifted q11EdgeS005G034082P02AtanPositive
    q11EdgeS005G034082P02AtanReduced_exact q11EdgeS005G034082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P02AtanMagnitude = N3.frac (166711583959883261408131) (84305063489450000000000) := by simp only [q11EdgeS005G034082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 84305063489450000000000 < (166711583959883261408131 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G034082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G034082P02AtanShifted.lo = N3.frac (6903492814599343928019036753752589565566833069714476365625713449755722574720186595034214128919488537927299485988691399455530828375671038149850258240236200779878746118196788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4700e6699e2dde6
  have hBridge24 : q11EdgeS005G034082P02AtanShifted.hi = N3.frac (1380698562922550883298272916915894075181882707415259256558659860861383715286048347605080636311712074182501460480399375508706175650809307678153925789850814906293107212992282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00c13fa62fc611c1
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1380698562922550883298272916915894075181882707415259256558659860861383715286048347605080636311712074182501460480399375508706175650809307678153925789850814906293107212992282781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3251576032769548502696320808657185616204003855371126055018896604473139715550891982916640553228265396114833904719171243373339667441137111403266828605872173922403876733436919651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082P02AtanShifted.hi) = N3.frac (3251576032769548502696320808657185616204003855371126055018896604473139715550891982916640553228265396114833904719171243373339667441137111403266828605872173922403876733436919651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6903492814599343928019036753752589565566833069714476365625713449755722574720186595034214128919488537927299485988691399455530828375671038149850258240236200779878746118196788463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16257880163861153002027656814079149746629971809164249794167868197398899506185652487412336992209923096221735790663571871334129232427324028956558609398933447128649765376580944657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082P02AtanShifted.lo) = N3.frac (16257880163861153002027656814079149746629971809164249794167868197398899506185652487412336992209923096221735790663571871334129232427324028956558609398933447128649765376580944657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G034082P02AtanPositive.lo = N3.frac (3251576032769548502696320808657185616204003855371126055018896604473139715550891982916640553228265396114833904719171243373339667441137111403266828605872173922403876733436919651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_894773546e5f7248
  have hBridge46 : q11EdgeS005G034082P02AtanPositive.hi = N3.frac (16257880163861153002027656814079149746629971809164249794167868197398899506185652487412336992209923096221735790663571871334129232427324028956558609398933447128649765376580944657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eca323606896edc
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3251576032769548502696320808657185616204003855371126055018896604473139715550891982916640553228265396114833904719171243373339667441137111403266828605872173922403876733436919651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3251576032769548502696320808657185616204003855371126055018896604473139715550891982916640553228265396114833904719171243373339667441137111403266828605872173922403876733436919651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082P02AtanShifted.hi) = q11EdgeS005G034082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16257880163861153002027656814079149746629971809164249794167868197398899506185652487412336992209923096221735790663571871334129232427324028956558609398933447128649765376580944657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16257880163861153002027656814079149746629971809164249794167868197398899506185652487412336992209923096221735790663571871334129232427324028956558609398933447128649765376580944657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082P02AtanShifted.lo) = q11EdgeS005G034082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G034082P02AtanValue_exact : atanI q11EdgeS005G034082P02AtanArgument = q11EdgeS005G034082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G034082P02AtanArgument q11EdgeS005G034082P02AtanMagnitude q11EdgeS005G034082P02AtanPositive q11EdgeS005G034082P02AtanValue
    q11EdgeS005G034082P02AtanMagnitude_exact q11EdgeS005G034082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P02AtanArgument = N3.frac (-166711583959883261408131) (84305063489450000000000) := by simp only [q11EdgeS005G034082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-166711583959883261408131 : Int) * 1 < (0 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G034082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082P02AtanPositive.lo = N3.frac (3251576032769548502696320808657185616204003855371126055018896604473139715550891982916640553228265396114833904719171243373339667441137111403266828605872173922403876733436919651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_894773546e5f7248
  have hBridge10 : q11EdgeS005G034082P02AtanPositive.hi = N3.frac (16257880163861153002027656814079149746629971809164249794167868197398899506185652487412336992209923096221735790663571871334129232427324028956558609398933447128649765376580944657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eca323606896edc
  have hBridge11 : (-q11EdgeS005G034082P02AtanPositive.hi) = N3.frac (-16257880163861153002027656814079149746629971809164249794167868197398899506185652487412336992209923096221735790663571871334129232427324028956558609398933447128649765376580944657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (16257880163861153002027656814079149746629971809164249794167868197398899506185652487412336992209923096221735790663571871334129232427324028956558609398933447128649765376580944657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1212325726635 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-16257880163861153002027656814079149746629971809164249794167868197398899506185652487412336992209923096221735790663571871334129232427324028956558609398933447128649765376580944657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9068014309223196486583867216200130523996320439186815278755649410594840912766214079129294279864015076015342012943299118320823126904223805192023135799417105794999910758160007168 rfl
  have hInt14 : (-16257880163861153002027656814079149746629971809164249794167868197398899506185652487412336992209923096221735790663571871334129232427324028956558609398933447128649765376580944657 : Int) * 1099511627776 < ((-1212325726635 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5676973684044974566890545773159789857163543657214170065471836556994193773138642453342395851018020199870827055709295221540196005206716947816695216726927086205000089241839992831 rfl
  have hBridge15 : (rdn (-q11EdgeS005G034082P02AtanPositive.hi)) = N3.frac (-1212325726635) 1099511627776 := root129_rdn_cert (-1212325726635 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G034082P02AtanPositive.lo) = N3.frac (-3251576032769548502696320808657185616204003855371126055018896604473139715550891982916640553228265396114833904719171243373339667441137111403266828605872173922403876733436919651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (3251576032769548502696320808657185616204003855371126055018896604473139715550891982916640553228265396114833904719171243373339667441137111403266828605872173922403876733436919651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1212325726633 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (-3251576032769548502696320808657185616204003855371126055018896604473139715550891982916640553228265396114833904719171243373339667441137111403266828605872173922403876733436919651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1813602881299382197511927697765815769515986990921968586781918221212165998228831993626738459949662087316230921138562952079284115114957408202603737191056723525918827513668173823 rfl
  have hInt19 : (-3251576032769548502696320808657185616204003855371126055018896604473139715550891982916640553228265396114833904719171243373339667441137111403266828605872173922403876733436919651 : Int) * 1099511627776 ≤ (-1212325726633 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1135394717354252013182954900106168306715985828358228482063578972305640938952139312867599566226744967861002892591955915892919711307230742399139933314212114874081172486331826176 rfl
  have hBridge20 : (rup (-q11EdgeS005G034082P02AtanPositive.lo)) = N3.frac (-1212325726633) 1099511627776 := root129_rup_cert (-1212325726633 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G034082P02AtanValue.lo = N3.frac (-1212325726635) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G034082P02AtanValue.hi = N3.frac (-1212325726633) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1212325726635 : Int) * 1099511627776 = (-1212325726635 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G034082P02AtanPositive.hi)) = q11EdgeS005G034082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1212325726633 : Int) * 1099511627776 = (-1212325726633 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G034082P02AtanPositive.lo)) = q11EdgeS005G034082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G034082P02 : EV := ⟨⟨((138262143705 : Rat) / 274877906944), ((276524287411 : Rat) / 549755813888)⟩, ⟨((-429356956201 : Rat) / 1099511627776), ((-53669619525 : Rat) / 137438953472)⟩, ⟨((-1212325726635 : Rat) / 1099511627776), ((-1212325726633 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G034082P02AtU_exact : edge q11EdgeS005G034082P02U q11EdgeS005G034082Y = q11EdgeS005G034082P02 := by
  refine q11Edge082_exact q11EdgeS005G034082P02U q11EdgeS005G034082Y q11EdgeS005G034082P02LogArgument q11EdgeS005G034082P02AtanArgument q11EdgeS005G034082P02LogValue q11EdgeS005G034082P02AtanValue q11EdgeS005G034082P02
    q11EdgeS005G034082P02LogArgument_exact q11EdgeS005G034082P02AtanArgument_exact q11EdgeS005G034082P02LogValue_exact q11EdgeS005G034082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P02U = N3.frac (-166711583959883261408131) (276060572069952724405000) := by simp only [q11EdgeS005G034082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-166711583959883261408131 : Int) * 1 < (0 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G034082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (55212114413990544881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 55212114413990544881 ≤ (16861012697890000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G034082P02LogValue.lo = N3.frac (-429356956201) (549755813888) := by simp only [q11EdgeS005G034082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G034082P02LogValue.hi = N3.frac (-53669619525) (68719476736) := by simp only [q11EdgeS005G034082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-429356956201 : Int) * (1099511627776 : Int) = (-429356956201 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P02LogValue.lo) = N3.frac (-429356956201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-53669619525 : Int) * (137438953472 : Int) = (-53669619525 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P02LogValue.hi) = N3.frac (-53669619525) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G034082P02AtanValue.lo = N3.frac (-1212325726635) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G034082P02AtanValue.hi = N3.frac (-1212325726633) (1099511627776) := by simp only [q11EdgeS005G034082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-53669619525 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-191108572997 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P02LogValue.hi) - (1 : Rat)) = N3.frac (-191108572997) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (37941476120175935218738433884160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-166711583959883261408131 : Int) * (-191108572997 : Int) * (37941476120175935218738433884160000 : Int) = (31860012912642844582414236222838607 : Int) * 276060572069952724405000 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P02LogValue.hi) - (1 : Rat))) = N3.frac (31860012912642844582414236222838607) (37941476120175935218738433884160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16861012697890000000 : Int) * (-1212325726635 : Int) * (474268451502199190234230423552 : Int) = (-159695620865401999853907421875 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G034082Y * q11EdgeS005G034082P02AtanValue.lo) = N3.frac (-159695620865401999853907421875) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (37941476120175935218738433884160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (37941476120175935218738433884160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((31860012912642844582414236222838607 : Int) * 474268451502199190234230423552 + (-159695620865401999853907421875 : Int) * 37941476120175935218738433884160000) * (37941476120175935218738433884160000 : Int) = (19084363243410684594101642472838607 : Int) * 37941476120175935218738433884160000 * 474268451502199190234230423552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P02AtanValue.lo)) = N3.frac (19084363243410684594101642472838607) (37941476120175935218738433884160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-429356956201 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1528868583977 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1528868583977) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (303531808961407481749907471073280000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-166711583959883261408131 : Int) * (-1528868583977 : Int) * (303531808961407481749907471073280000 : Int) = (254880103301309468243273773044116987 : Int) * 276060572069952724405000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P02LogValue.lo) - (1 : Rat))) = N3.frac (254880103301309468243273773044116987) (303531808961407481749907471073280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (16861012697890000000 : Int) * (-1212325726633 : Int) * (474268451502199190234230423552 : Int) = (-159695620865138546530502890625 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G034082Y * q11EdgeS005G034082P02AtanValue.hi) = N3.frac (-159695620865138546530502890625) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (303531808961407481749907471073280000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (303531808961407481749907471073280000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((254880103301309468243273773044116987 : Int) * 474268451502199190234230423552 + (-159695620865138546530502890625 : Int) * 303531808961407481749907471073280000) * (303531808961407481749907471073280000 : Int) = (152674905947620798463751923044116987 : Int) * 303531808961407481749907471073280000 * 474268451502199190234230423552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P02AtanValue.hi)) = N3.frac (152674905947620798463751923044116987) (303531808961407481749907471073280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (37941476120175935218738433884160000 : Nat) := by decide +kernel
  have hInt79 : (553048574820 : Int) * 37941476120175935218738433884160000 ≤ (19084363243410684594101642472838607 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (19084363243410684594101642472838607 : Int) * 1099511627776 < ((553048574820 : Int)+1) * 37941476120175935218738433884160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P02AtanValue.lo))) = N3.frac (553048574820) 1099511627776 := root129_rdn_cert (553048574820 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (303531808961407481749907471073280000 : Nat) := by decide +kernel
  have hInt83 : ((553048574822 : Int)-1) * 303531808961407481749907471073280000 < (152674905947620798463751923044116987 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (152674905947620798463751923044116987 : Int) * 1099511627776 ≤ (553048574822 : Int) * 303531808961407481749907471073280000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P02AtanValue.hi))) = N3.frac (553048574822) 1099511627776 := root129_rup_cert (553048574822 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G034082P02.g.lo = N3.frac (138262143705) (274877906944) := by simp only [q11EdgeS005G034082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (553048574820 : Int) * 274877906944 = (138262143705 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P02AtanValue.lo))) = q11EdgeS005G034082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G034082P02.g.hi = N3.frac (276524287411) (549755813888) := by simp only [q11EdgeS005G034082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (553048574822 : Int) * 549755813888 = (276524287411 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P02AtanValue.hi))) = q11EdgeS005G034082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G034082P02.l.lo = N3.frac (-429356956201) (1099511627776) := by simp only [q11EdgeS005G034082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-429356956201 : Int) * 1099511627776 = (-429356956201 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P02LogValue.lo) = q11EdgeS005G034082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G034082P02.l.hi = N3.frac (-53669619525) (137438953472) := by simp only [q11EdgeS005G034082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-53669619525 : Int) * 137438953472 = (-53669619525 : Int) * 137438953472 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P02LogValue.hi) = q11EdgeS005G034082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G034082P02.a.lo = N3.frac (-1212325726635) (1099511627776) := by simp only [q11EdgeS005G034082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1212325726635 : Int) * 1099511627776 = (-1212325726635 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G034082P02AtanValue.lo = q11EdgeS005G034082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G034082P02.a.hi = N3.frac (-1212325726633) (1099511627776) := by simp only [q11EdgeS005G034082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1212325726633 : Int) * 1099511627776 = (-1212325726633 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G034082P02AtanValue.hi = q11EdgeS005G034082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G034082P02_exact : edge (q11EdgeS005G034082X - pinnedEdge 2) q11EdgeS005G034082Y = q11EdgeS005G034082P02 := by
  rw [q11EdgeS005G034082P02U_exact]
  exact q11EdgeS005G034082P02AtU_exact

end Li2Lean.P0.Q11Data
end
