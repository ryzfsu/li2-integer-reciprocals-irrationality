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

def q11EdgeS005G034082P00U : Rat := ((-97696440942395080306881 : Rat) / 276060572069952724405000)
def q11EdgeS005G034082P00LogArgument : Rat := ((16651938302771085137362552293892689185135948161 : Rat) / 76209439451589562229298702971681882604025000000)
def q11EdgeS005G034082P00AtanArgument : Rat := ((-97696440942395080306881 : Rat) / 84305063489450000000000)
theorem q11EdgeS005G034082P00U_exact : q11EdgeS005G034082X - pinnedEdge 0 = q11EdgeS005G034082P00U := by
  have hBridge1 : q11EdgeS005G034082X = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-28681297924906899205631 : Int) * 32 - (8 : Int) * 276060572069952724405000) * (276060572069952724405000 : Int) = (-97696440942395080306881 : Int) * 276060572069952724405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082X - pinnedEdge 0) = N3.frac (-97696440942395080306881) (276060572069952724405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G034082P00U = N3.frac (-97696440942395080306881) (276060572069952724405000) := by simp only [q11EdgeS005G034082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-97696440942395080306881 : Int) * 276060572069952724405000 = (-97696440942395080306881 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G034082X - pinnedEdge 0) = q11EdgeS005G034082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G034082P00LogArgument_exact : q11EdgeS005G034082P00U ^ 2 + q11EdgeS005G034082Y ^ 2 = q11EdgeS005G034082P00LogArgument := by
  have hBridge1 : q11EdgeS005G034082P00U = N3.frac (-97696440942395080306881) (276060572069952724405000) := by simp only [q11EdgeS005G034082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-97696440942395080306881 : Int) * (-97696440942395080306881 : Int) * (76209439451589562229298702971681882604025000000 : Int) = (9544594572810889727101249793892689185135948161 : Int) * 276060572069952724405000 * 276060572069952724405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P00U * q11EdgeS005G034082P00U) = N3.frac (9544594572810889727101249793892689185135948161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P00U ^ 2) = (q11EdgeS005G034082P00U * q11EdgeS005G034082P00U) := pow_two q11EdgeS005G034082P00U
  have hBridge8 : (q11EdgeS005G034082P00U ^ 2) = N3.frac (9544594572810889727101249793892689185135948161) (76209439451589562229298702971681882604025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9544594572810889727101249793892689185135948161 : Int) * 3048377578063582489171948118867275304161 + (284293749198407816410452100000000000000 : Int) * 76209439451589562229298702971681882604025000000) * (76209439451589562229298702971681882604025000000 : Int) = (16651938302771085137362552293892689185135948161 : Int) * 76209439451589562229298702971681882604025000000 * 3048377578063582489171948118867275304161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G034082P00U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = N3.frac (16651938302771085137362552293892689185135948161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082P00LogArgument = N3.frac (16651938302771085137362552293892689185135948161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16651938302771085137362552293892689185135948161 : Int) * 76209439451589562229298702971681882604025000000 = (16651938302771085137362552293892689185135948161 : Int) * 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G034082P00U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = q11EdgeS005G034082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G034082P00AtanArgument_exact : q11EdgeS005G034082P00U / q11EdgeS005G034082Y = q11EdgeS005G034082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G034082P00U = N3.frac (-97696440942395080306881) (276060572069952724405000) := by simp only [q11EdgeS005G034082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16861012697890000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-97696440942395080306881 : Int) * 55212114413990544881 * (84305063489450000000000 : Int) = (-97696440942395080306881 : Int) * 276060572069952724405000 * (16861012697890000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P00U / q11EdgeS005G034082Y) = N3.frac (-97696440942395080306881) (84305063489450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G034082P00AtanArgument = N3.frac (-97696440942395080306881) (84305063489450000000000) := by simp only [q11EdgeS005G034082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-97696440942395080306881 : Int) * 84305063489450000000000 = (-97696440942395080306881 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082P00U / q11EdgeS005G034082Y) = q11EdgeS005G034082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G034082P00LogK : Int := -2
def q11EdgeS005G034082P00LogDown : Rat := ((960983307089 : Rat) / 1099511627776)
def q11EdgeS005G034082P00LogUp : Rat := ((480491653545 : Rat) / 549755813888)
def q11EdgeS005G034082P00LogY : Rat := ((-138528320687 : Rat) / 2060494934865)
theorem q11EdgeS005G034082P00LogK_exact : logRed q11EdgeS005G034082P00LogArgument = q11EdgeS005G034082P00LogK := by
  have hBridge1 : q11EdgeS005G034082P00LogArgument = N3.frac (16651938302771085137362552293892689185135948161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (76209439451589562229298702971681882604025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-4443254048388825178230158934009141187673298559 : Int) * 16651938302771085137362552293892689185135948161 + (970861258260643487076204202378054057322871956 : Int) * 76209439451589562229298702971681882604025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G034082P00LogArgument.num = (16651938302771085137362552293892689185135948161 : Int) ∧ q11EdgeS005G034082P00LogArgument.den = (76209439451589562229298702971681882604025000000 : Nat) := N3.canonical hInt2 (-4443254048388825178230158934009141187673298559) (970861258260643487076204202378054057322871956) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 153 ≤ 16651938302771085137362552293892689185135948161 := by decide +kernel
  have hInt6 : (16651938302771085137362552293892689185135948161 : Nat) < 2 ^ (153 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 16651938302771085137362552293892689185135948161 = 153 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 155 ≤ 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hInt9 : (76209439451589562229298702971681882604025000000 : Nat) < 2 ^ (155 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 76209439451589562229298702971681882604025000000 = 155 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16651938302771085137362552293892689185135948161 : Int) * 4 * (19052359862897390557324675742920470651006250000 : Int) = (16651938302771085137362552293892689185135948161 : Int) * 76209439451589562229298702971681882604025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G034082P00LogArgument / pow2z (-2 : Int)) = N3.frac (16651938302771085137362552293892689185135948161) (19052359862897390557324675742920470651006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (19052359862897390557324675742920470651006250000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (16651938302771085137362552293892689185135948161 : Int) * 3 ≤ (4 : Int) * 19052359862897390557324675742920470651006250000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G034082P00LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (19052359862897390557324675742920470651006250000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 19052359862897390557324675742920470651006250000 ≤ (16651938302771085137362552293892689185135948161 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G034082P00LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (153 : Int) - 155 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G034082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G034082P00LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16651938302771085137362552293892689185135948161 : Int) - (Nat.log2 76209439451589562229298702971681882604025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G034082P00LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS005G034082P00LogDown_exact : rdn (q11EdgeS005G034082P00LogArgument / pow2z q11EdgeS005G034082P00LogK) = q11EdgeS005G034082P00LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G034082P00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G034082P00LogK]
  have hBridge9 : pow2z q11EdgeS005G034082P00LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G034082P00LogArgument = N3.frac (16651938302771085137362552293892689185135948161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (16651938302771085137362552293892689185135948161 : Int) * 4 * (19052359862897390557324675742920470651006250000 : Int) = (16651938302771085137362552293892689185135948161 : Int) * 76209439451589562229298702971681882604025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082P00LogArgument / pow2z q11EdgeS005G034082P00LogK) = N3.frac (16651938302771085137362552293892689185135948161) (19052359862897390557324675742920470651006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (19052359862897390557324675742920470651006250000 : Nat) := by decide +kernel
  have hInt18 : (960983307089 : Int) * 19052359862897390557324675742920470651006250000 ≤ (16651938302771085137362552293892689185135948161 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (16651938302771085137362552293892689185135948161 : Int) * 1099511627776 < ((960983307089 : Int)+1) * 19052359862897390557324675742920470651006250000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G034082P00LogArgument / pow2z q11EdgeS005G034082P00LogK)) = N3.frac (960983307089) 1099511627776 := root129_rdn_cert (960983307089 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G034082P00LogDown = N3.frac (960983307089) (1099511627776) := by simp only [q11EdgeS005G034082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (960983307089 : Int) * 1099511627776 = (960983307089 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G034082P00LogArgument / pow2z q11EdgeS005G034082P00LogK)) = q11EdgeS005G034082P00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G034082P00LogUp_exact : rup (q11EdgeS005G034082P00LogArgument / pow2z q11EdgeS005G034082P00LogK) = q11EdgeS005G034082P00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G034082P00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G034082P00LogK]
  have hBridge16 : pow2z q11EdgeS005G034082P00LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G034082P00LogArgument = N3.frac (16651938302771085137362552293892689185135948161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16651938302771085137362552293892689185135948161 : Int) * 4 * (19052359862897390557324675742920470651006250000 : Int) = (16651938302771085137362552293892689185135948161 : Int) * 76209439451589562229298702971681882604025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G034082P00LogArgument / pow2z q11EdgeS005G034082P00LogK) = N3.frac (16651938302771085137362552293892689185135948161) (19052359862897390557324675742920470651006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (19052359862897390557324675742920470651006250000 : Nat) := by decide +kernel
  have hInt25 : ((960983307090 : Int)-1) * 19052359862897390557324675742920470651006250000 < (16651938302771085137362552293892689185135948161 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (16651938302771085137362552293892689185135948161 : Int) * 1099511627776 ≤ (960983307090 : Int) * 19052359862897390557324675742920470651006250000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G034082P00LogArgument / pow2z q11EdgeS005G034082P00LogK)) = N3.frac (960983307090) 1099511627776 := root129_rup_cert (960983307090 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G034082P00LogUp = N3.frac (480491653545) (549755813888) := by simp only [q11EdgeS005G034082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (960983307090 : Int) * 549755813888 = (480491653545 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G034082P00LogArgument / pow2z q11EdgeS005G034082P00LogK)) = q11EdgeS005G034082P00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G034082P00LogY_exact : logCoordinate q11EdgeS005G034082P00LogDown = q11EdgeS005G034082P00LogY := by
  have hBridge1 : q11EdgeS005G034082P00LogDown = N3.frac (960983307089) (1099511627776) := by simp only [q11EdgeS005G034082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((960983307089 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-138528320687 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082P00LogDown - (1 : Rat)) = N3.frac (-138528320687) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((960983307089 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2060494934865 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082P00LogDown + (1 : Rat)) = N3.frac (2060494934865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-138528320687 : Int) * 1099511627776 * (2060494934865 : Int) = (-138528320687 : Int) * 1099511627776 * (2060494934865 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G034082P00LogDown - (1 : Rat)) / (q11EdgeS005G034082P00LogDown + (1 : Rat))) = N3.frac (-138528320687) (2060494934865) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G034082P00LogDown = ((q11EdgeS005G034082P00LogDown - (1 : Rat)) / (q11EdgeS005G034082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G034082P00LogDown = N3.frac (-138528320687) (2060494934865) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G034082P00LogY = N3.frac (-138528320687) (2060494934865) := by simp only [q11EdgeS005G034082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-138528320687 : Int) * 2060494934865 = (-138528320687 : Int) * 2060494934865 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G034082P00LogDown = q11EdgeS005G034082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G034082P00LogH0 : Rat := ((11820050826520934418203662606574569306825143973254655962582871359910918242550512068784772037998564720856514540922286276718652 : Rat) / 11802220614133796593747282571521482606027201384207575885665238519610220140438627654745328458429718692053867577328730439453125)
def q11EdgeS005G034082P00LogH1 : Rat := ((929136192373668385449638275724177999403509168517070854936645822570616183180218409607536757872520983 : Rat) / 2779845287654473374722145346355882949926710430479126094406990717582919410924551564350423955426953125)
def q11EdgeS005G034082P00LogH2 : Rat := ((131374878851181706482577904281682671517979463301742341729805139471015294432 : Rat) / 654753039783092644309077135788611596492962931325740980101780015617742453125)
def q11EdgeS005G034082P00LogH3 : Rat := ((22108847328917341082891005742532205235021338479103 : Rat) / 154217770682814505191617583358022801809422059233125)
def q11EdgeS005G034082P00LogH4 : Rat := ((578700543251095917624916 : Rat) / 5189114793627502946472275)
def q11EdgeS005G034082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082P00LogP1 : Rat := ((19190095632360312151969 : Rat) / 4245639376604320592568225)
def q11EdgeS005G034082P00LogP2 : Rat := ((368259770379134328731443479045672531750576961 : Rat) / 18025453716173123983435821431457210601101279650625)
def q11EdgeS005G034082P00LogP3 : Rat := ((7066940211126637136079441301289792645859766681117857215575262186209 : Rat) / 76529576078543296088073950936331225564112550414696997674234027799476390625)
def q11EdgeS005G034082P00LogP4 : Rat := ((135615258479692741539234373945360620406506174355382451480880341378682098601682356383995521 : Rat) / 324916981673899485357133871651986318822602517848209543502115798159042528549622910118880722062890625)
def q11EdgeS005G034082P00LogP5 : Rat := ((2602469779432566465736816783063030303048613550840672373103367143076810924953478198384288977842160483481967330849 : Rat) / 1379480331522132069399033027840173291613568992959327051571261645149246509921398037567635793842434652317984522025436025390625)
def q11EdgeS005G034082P00LogP6 : Rat := ((49941643947638598659347402209232406559514151465501301004759257148654388661641515042253290461985956939956585628311734878751958189791681 : Rat) / 5856776014761546300694565603983316180284290639615768814298075707395653360715428900810845523195057202460224672435966471878008574200092916777587890625)
theorem q11EdgeS005G034082P00LogH6_exact : hsum (q11EdgeS005G034082P00LogY ^ 2) 6 0 = q11EdgeS005G034082P00LogH6 := by
  have hBridge1 : q11EdgeS005G034082P00LogY = N3.frac (-138528320687) (2060494934865) := by simp only [q11EdgeS005G034082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138528320687 : Int) * (-138528320687 : Int) * (4245639376604320592568225 : Int) = (19190095632360312151969 : Int) * 2060494934865 * 2060494934865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) = N3.frac (19190095632360312151969) (4245639376604320592568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P00LogY ^ 2) = (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) := pow_two q11EdgeS005G034082P00LogY
  have hBridge8 : (q11EdgeS005G034082P00LogY ^ 2) = N3.frac (19190095632360312151969) (4245639376604320592568225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G034082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G034082P00LogH5_exact : hsum (q11EdgeS005G034082P00LogY ^ 2) 5 1 = q11EdgeS005G034082P00LogH5 := by
  have hBridge1 : q11EdgeS005G034082P00LogY = N3.frac (-138528320687) (2060494934865) := by simp only [q11EdgeS005G034082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138528320687 : Int) * (-138528320687 : Int) * (4245639376604320592568225 : Int) = (19190095632360312151969 : Int) * 2060494934865 * 2060494934865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) = N3.frac (19190095632360312151969) (4245639376604320592568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P00LogY ^ 2) = (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) := pow_two q11EdgeS005G034082P00LogY
  have hBridge8 : (q11EdgeS005G034082P00LogY ^ 2) = N3.frac (19190095632360312151969) (4245639376604320592568225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19190095632360312151969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4245639376604320592568225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P00LogY ^ 2) * q11EdgeS005G034082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082P00LogY ^ 2) * q11EdgeS005G034082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082P00LogY ^ 2) * q11EdgeS005G034082P00LogH6)) = q11EdgeS005G034082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P00LogY ^ 2) 5 0 q11EdgeS005G034082P00LogH6 q11EdgeS005G034082P00LogH5 q11EdgeS005G034082P00LogH6_exact hBridge32
theorem q11EdgeS005G034082P00LogH4_exact : hsum (q11EdgeS005G034082P00LogY ^ 2) 4 2 = q11EdgeS005G034082P00LogH4 := by
  have hBridge1 : q11EdgeS005G034082P00LogY = N3.frac (-138528320687) (2060494934865) := by simp only [q11EdgeS005G034082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138528320687 : Int) * (-138528320687 : Int) * (4245639376604320592568225 : Int) = (19190095632360312151969 : Int) * 2060494934865 * 2060494934865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) = N3.frac (19190095632360312151969) (4245639376604320592568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P00LogY ^ 2) = (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) := pow_two q11EdgeS005G034082P00LogY
  have hBridge8 : (q11EdgeS005G034082P00LogY ^ 2) = N3.frac (19190095632360312151969) (4245639376604320592568225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P00LogH4 = N3.frac (578700543251095917624916) (5189114793627502946472275) := by simp only [q11EdgeS005G034082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46702033142647526518250475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19190095632360312151969 : Int) * (1 : Int) * (46702033142647526518250475 : Int) = (19190095632360312151969 : Int) * 4245639376604320592568225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P00LogY ^ 2) * q11EdgeS005G034082P00LogH5) = N3.frac (19190095632360312151969) (46702033142647526518250475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46702033142647526518250475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5189114793627502946472275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46702033142647526518250475 + (19190095632360312151969 : Int) * 9) * (5189114793627502946472275 : Int) = (578700543251095917624916 : Int) * 9 * 46702033142647526518250475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082P00LogY ^ 2) * q11EdgeS005G034082P00LogH5)) = N3.frac (578700543251095917624916) (5189114793627502946472275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5189114793627502946472275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5189114793627502946472275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (578700543251095917624916 : Int) * 5189114793627502946472275 = (578700543251095917624916 : Int) * 5189114793627502946472275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082P00LogY ^ 2) * q11EdgeS005G034082P00LogH5)) = q11EdgeS005G034082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P00LogY ^ 2) 4 1 q11EdgeS005G034082P00LogH5 q11EdgeS005G034082P00LogH4 q11EdgeS005G034082P00LogH5_exact hBridge32
theorem q11EdgeS005G034082P00LogH3_exact : hsum (q11EdgeS005G034082P00LogY ^ 2) 3 3 = q11EdgeS005G034082P00LogH3 := by
  have hBridge1 : q11EdgeS005G034082P00LogY = N3.frac (-138528320687) (2060494934865) := by simp only [q11EdgeS005G034082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138528320687 : Int) * (-138528320687 : Int) * (4245639376604320592568225 : Int) = (19190095632360312151969 : Int) * 2060494934865 * 2060494934865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) = N3.frac (19190095632360312151969) (4245639376604320592568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P00LogY ^ 2) = (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) := pow_two q11EdgeS005G034082P00LogY
  have hBridge8 : (q11EdgeS005G034082P00LogY ^ 2) = N3.frac (19190095632360312151969) (4245639376604320592568225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P00LogH3 = N3.frac (22108847328917341082891005742532205235021338479103) (154217770682814505191617583358022801809422059233125) := by simp only [q11EdgeS005G034082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P00LogH4 = N3.frac (578700543251095917624916) (5189114793627502946472275) := by simp only [q11EdgeS005G034082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5189114793627502946472275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22031110097544929313088226194003257401346008461875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19190095632360312151969 : Int) * (578700543251095917624916 : Int) * (22031110097544929313088226194003257401346008461875 : Int) = (11105318767487395686111364075563976239332859604 : Int) * 4245639376604320592568225 * 5189114793627502946472275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P00LogY ^ 2) * q11EdgeS005G034082P00LogH4) = N3.frac (11105318767487395686111364075563976239332859604) (22031110097544929313088226194003257401346008461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22031110097544929313088226194003257401346008461875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (154217770682814505191617583358022801809422059233125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22031110097544929313088226194003257401346008461875 + (11105318767487395686111364075563976239332859604 : Int) * 7) * (154217770682814505191617583358022801809422059233125 : Int) = (22108847328917341082891005742532205235021338479103 : Int) * 7 * 22031110097544929313088226194003257401346008461875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082P00LogY ^ 2) * q11EdgeS005G034082P00LogH4)) = N3.frac (22108847328917341082891005742532205235021338479103) (154217770682814505191617583358022801809422059233125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (154217770682814505191617583358022801809422059233125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (154217770682814505191617583358022801809422059233125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22108847328917341082891005742532205235021338479103 : Int) * 154217770682814505191617583358022801809422059233125 = (22108847328917341082891005742532205235021338479103 : Int) * 154217770682814505191617583358022801809422059233125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082P00LogY ^ 2) * q11EdgeS005G034082P00LogH4)) = q11EdgeS005G034082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P00LogY ^ 2) 3 2 q11EdgeS005G034082P00LogH4 q11EdgeS005G034082P00LogH3 q11EdgeS005G034082P00LogH4_exact hBridge32
theorem q11EdgeS005G034082P00LogH2_exact : hsum (q11EdgeS005G034082P00LogY ^ 2) 2 4 = q11EdgeS005G034082P00LogH2 := by
  have hBridge1 : q11EdgeS005G034082P00LogY = N3.frac (-138528320687) (2060494934865) := by simp only [q11EdgeS005G034082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138528320687 : Int) * (-138528320687 : Int) * (4245639376604320592568225 : Int) = (19190095632360312151969 : Int) * 2060494934865 * 2060494934865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) = N3.frac (19190095632360312151969) (4245639376604320592568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P00LogY ^ 2) = (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) := pow_two q11EdgeS005G034082P00LogY
  have hBridge8 : (q11EdgeS005G034082P00LogY ^ 2) = N3.frac (19190095632360312151969) (4245639376604320592568225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P00LogH2 = N3.frac (131374878851181706482577904281682671517979463301742341729805139471015294432) (654753039783092644309077135788611596492962931325740980101780015617742453125) := by simp only [q11EdgeS005G034082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P00LogH3 = N3.frac (22108847328917341082891005742532205235021338479103) (154217770682814505191617583358022801809422059233125) := by simp only [q11EdgeS005G034082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (154217770682814505191617583358022801809422059233125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (654753039783092644309077135788611596492962931325740980101780015617742453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19190095632360312151969 : Int) * (22108847328917341082891005742532205235021338479103 : Int) * (654753039783092644309077135788611596492962931325740980101780015617742453125 : Int) = (424270894563177620762477123960352219386877036594145709449136347466803807 : Int) * 4245639376604320592568225 * 154217770682814505191617583358022801809422059233125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P00LogY ^ 2) * q11EdgeS005G034082P00LogH3) = N3.frac (424270894563177620762477123960352219386877036594145709449136347466803807) (654753039783092644309077135788611596492962931325740980101780015617742453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (654753039783092644309077135788611596492962931325740980101780015617742453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (654753039783092644309077135788611596492962931325740980101780015617742453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 654753039783092644309077135788611596492962931325740980101780015617742453125 + (424270894563177620762477123960352219386877036594145709449136347466803807 : Int) * 5) * (654753039783092644309077135788611596492962931325740980101780015617742453125 : Int) = (131374878851181706482577904281682671517979463301742341729805139471015294432 : Int) * 5 * 654753039783092644309077135788611596492962931325740980101780015617742453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082P00LogY ^ 2) * q11EdgeS005G034082P00LogH3)) = N3.frac (131374878851181706482577904281682671517979463301742341729805139471015294432) (654753039783092644309077135788611596492962931325740980101780015617742453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (654753039783092644309077135788611596492962931325740980101780015617742453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (654753039783092644309077135788611596492962931325740980101780015617742453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (131374878851181706482577904281682671517979463301742341729805139471015294432 : Int) * 654753039783092644309077135788611596492962931325740980101780015617742453125 = (131374878851181706482577904281682671517979463301742341729805139471015294432 : Int) * 654753039783092644309077135788611596492962931325740980101780015617742453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082P00LogY ^ 2) * q11EdgeS005G034082P00LogH3)) = q11EdgeS005G034082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P00LogY ^ 2) 2 3 q11EdgeS005G034082P00LogH3 q11EdgeS005G034082P00LogH2 q11EdgeS005G034082P00LogH3_exact hBridge32
theorem q11EdgeS005G034082P00LogH1_exact : hsum (q11EdgeS005G034082P00LogY ^ 2) 1 5 = q11EdgeS005G034082P00LogH1 := by
  have hBridge1 : q11EdgeS005G034082P00LogY = N3.frac (-138528320687) (2060494934865) := by simp only [q11EdgeS005G034082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138528320687 : Int) * (-138528320687 : Int) * (4245639376604320592568225 : Int) = (19190095632360312151969 : Int) * 2060494934865 * 2060494934865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) = N3.frac (19190095632360312151969) (4245639376604320592568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P00LogY ^ 2) = (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) := pow_two q11EdgeS005G034082P00LogY
  have hBridge8 : (q11EdgeS005G034082P00LogY ^ 2) = N3.frac (19190095632360312151969) (4245639376604320592568225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P00LogH1 = N3.frac (929136192373668385449638275724177999403509168517070854936645822570616183180218409607536757872520983) (2779845287654473374722145346355882949926710430479126094406990717582919410924551564350423955426953125) := by simp only [q11EdgeS005G034082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P00LogH2 = N3.frac (131374878851181706482577904281682671517979463301742341729805139471015294432) (654753039783092644309077135788611596492962931325740980101780015617742453125) := by simp only [q11EdgeS005G034082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (654753039783092644309077135788611596492962931325740980101780015617742453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2779845287654473374722145346355882949926710430479126094406990717582919410924551564350423955426953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19190095632360312151969 : Int) * (131374878851181706482577904281682671517979463301742341729805139471015294432 : Int) * (2779845287654473374722145346355882949926710430479126094406990717582919410924551564350423955426953125 : Int) = (2521096488843927208923160272217016094605691690695490134315583376309712872034554824062106063536608 : Int) * 4245639376604320592568225 * 654753039783092644309077135788611596492962931325740980101780015617742453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P00LogY ^ 2) * q11EdgeS005G034082P00LogH2) = N3.frac (2521096488843927208923160272217016094605691690695490134315583376309712872034554824062106063536608) (2779845287654473374722145346355882949926710430479126094406990717582919410924551564350423955426953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2779845287654473374722145346355882949926710430479126094406990717582919410924551564350423955426953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2779845287654473374722145346355882949926710430479126094406990717582919410924551564350423955426953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2779845287654473374722145346355882949926710430479126094406990717582919410924551564350423955426953125 + (2521096488843927208923160272217016094605691690695490134315583376309712872034554824062106063536608 : Int) * 3) * (2779845287654473374722145346355882949926710430479126094406990717582919410924551564350423955426953125 : Int) = (929136192373668385449638275724177999403509168517070854936645822570616183180218409607536757872520983 : Int) * 3 * 2779845287654473374722145346355882949926710430479126094406990717582919410924551564350423955426953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082P00LogY ^ 2) * q11EdgeS005G034082P00LogH2)) = N3.frac (929136192373668385449638275724177999403509168517070854936645822570616183180218409607536757872520983) (2779845287654473374722145346355882949926710430479126094406990717582919410924551564350423955426953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2779845287654473374722145346355882949926710430479126094406990717582919410924551564350423955426953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2779845287654473374722145346355882949926710430479126094406990717582919410924551564350423955426953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (929136192373668385449638275724177999403509168517070854936645822570616183180218409607536757872520983 : Int) * 2779845287654473374722145346355882949926710430479126094406990717582919410924551564350423955426953125 = (929136192373668385449638275724177999403509168517070854936645822570616183180218409607536757872520983 : Int) * 2779845287654473374722145346355882949926710430479126094406990717582919410924551564350423955426953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082P00LogY ^ 2) * q11EdgeS005G034082P00LogH2)) = q11EdgeS005G034082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P00LogY ^ 2) 1 4 q11EdgeS005G034082P00LogH2 q11EdgeS005G034082P00LogH1 q11EdgeS005G034082P00LogH2_exact hBridge32
theorem q11EdgeS005G034082P00LogH0_exact : hsum (q11EdgeS005G034082P00LogY ^ 2) 0 6 = q11EdgeS005G034082P00LogH0 := by
  have hBridge1 : q11EdgeS005G034082P00LogY = N3.frac (-138528320687) (2060494934865) := by simp only [q11EdgeS005G034082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138528320687 : Int) * (-138528320687 : Int) * (4245639376604320592568225 : Int) = (19190095632360312151969 : Int) * 2060494934865 * 2060494934865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) = N3.frac (19190095632360312151969) (4245639376604320592568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P00LogY ^ 2) = (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) := pow_two q11EdgeS005G034082P00LogY
  have hBridge8 : (q11EdgeS005G034082P00LogY ^ 2) = N3.frac (19190095632360312151969) (4245639376604320592568225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P00LogH0 = N3.frac (11820050826520934418203662606574569306825143973254655962582871359910918242550512068784772037998564720856514540922286276718652) (11802220614133796593747282571521482606027201384207575885665238519610220140438627654745328458429718692053867577328730439453125) := by simp only [q11EdgeS005G034082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P00LogH1 = N3.frac (929136192373668385449638275724177999403509168517070854936645822570616183180218409607536757872520983) (2779845287654473374722145346355882949926710430479126094406990717582919410924551564350423955426953125) := by simp only [q11EdgeS005G034082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2779845287654473374722145346355882949926710430479126094406990717582919410924551564350423955426953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11802220614133796593747282571521482606027201384207575885665238519610220140438627654745328458429718692053867577328730439453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19190095632360312151969 : Int) * (929136192373668385449638275724177999403509168517070854936645822570616183180218409607536757872520983 : Int) * (11802220614133796593747282571521482606027201384207575885665238519610220140438627654745328458429718692053867577328730439453125 : Int) = (17830212387137824456380035053086700797942589047080076917632840300698102111884414039443579568846028802646963593555837265527 : Int) * 4245639376604320592568225 * 2779845287654473374722145346355882949926710430479126094406990717582919410924551564350423955426953125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P00LogY ^ 2) * q11EdgeS005G034082P00LogH1) = N3.frac (17830212387137824456380035053086700797942589047080076917632840300698102111884414039443579568846028802646963593555837265527) (11802220614133796593747282571521482606027201384207575885665238519610220140438627654745328458429718692053867577328730439453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11802220614133796593747282571521482606027201384207575885665238519610220140438627654745328458429718692053867577328730439453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11802220614133796593747282571521482606027201384207575885665238519610220140438627654745328458429718692053867577328730439453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11802220614133796593747282571521482606027201384207575885665238519610220140438627654745328458429718692053867577328730439453125 + (17830212387137824456380035053086700797942589047080076917632840300698102111884414039443579568846028802646963593555837265527 : Int) * 1) * (11802220614133796593747282571521482606027201384207575885665238519610220140438627654745328458429718692053867577328730439453125 : Int) = (11820050826520934418203662606574569306825143973254655962582871359910918242550512068784772037998564720856514540922286276718652 : Int) * 1 * 11802220614133796593747282571521482606027201384207575885665238519610220140438627654745328458429718692053867577328730439453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082P00LogY ^ 2) * q11EdgeS005G034082P00LogH1)) = N3.frac (11820050826520934418203662606574569306825143973254655962582871359910918242550512068784772037998564720856514540922286276718652) (11802220614133796593747282571521482606027201384207575885665238519610220140438627654745328458429718692053867577328730439453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11802220614133796593747282571521482606027201384207575885665238519610220140438627654745328458429718692053867577328730439453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11802220614133796593747282571521482606027201384207575885665238519610220140438627654745328458429718692053867577328730439453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11820050826520934418203662606574569306825143973254655962582871359910918242550512068784772037998564720856514540922286276718652 : Int) * 11802220614133796593747282571521482606027201384207575885665238519610220140438627654745328458429718692053867577328730439453125 = (11820050826520934418203662606574569306825143973254655962582871359910918242550512068784772037998564720856514540922286276718652 : Int) * 11802220614133796593747282571521482606027201384207575885665238519610220140438627654745328458429718692053867577328730439453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082P00LogY ^ 2) * q11EdgeS005G034082P00LogH1)) = q11EdgeS005G034082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P00LogY ^ 2) 0 5 q11EdgeS005G034082P00LogH1 q11EdgeS005G034082P00LogH0 q11EdgeS005G034082P00LogH1_exact hBridge32
theorem q11EdgeS005G034082P00LogP0_exact : (q11EdgeS005G034082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G034082P00LogP0 := by
  have hBridge1 : q11EdgeS005G034082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G034082P00LogP1_exact : (q11EdgeS005G034082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G034082P00LogP1 := by
  have hBridge1 : q11EdgeS005G034082P00LogP1 = N3.frac (19190095632360312151969) (4245639376604320592568225) := by simp only [q11EdgeS005G034082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P00LogY = N3.frac (-138528320687) (2060494934865) := by simp only [q11EdgeS005G034082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138528320687 : Int) * (-138528320687 : Int) * (4245639376604320592568225 : Int) = (19190095632360312151969 : Int) * 2060494934865 * 2060494934865 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) = N3.frac (19190095632360312151969) (4245639376604320592568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P00LogY ^ 2) = (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) := pow_two q11EdgeS005G034082P00LogY
  have hBridge10 : (q11EdgeS005G034082P00LogY ^ 2) = N3.frac (19190095632360312151969) (4245639376604320592568225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (19190095632360312151969 : Int) * (4245639376604320592568225 : Int) = (19190095632360312151969 : Int) * 1 * 4245639376604320592568225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P00LogP0 * (q11EdgeS005G034082P00LogY ^ 2)) = N3.frac (19190095632360312151969) (4245639376604320592568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19190095632360312151969 : Int) * 4245639376604320592568225 = (19190095632360312151969 : Int) * 4245639376604320592568225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P00LogP0 * (q11EdgeS005G034082P00LogY ^ 2)) = q11EdgeS005G034082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P00LogY ^ 2) 0 q11EdgeS005G034082P00LogP0 q11EdgeS005G034082P00LogP1 q11EdgeS005G034082P00LogP0_exact hBridge19
theorem q11EdgeS005G034082P00LogP2_exact : (q11EdgeS005G034082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G034082P00LogP2 := by
  have hBridge1 : q11EdgeS005G034082P00LogP2 = N3.frac (368259770379134328731443479045672531750576961) (18025453716173123983435821431457210601101279650625) := by simp only [q11EdgeS005G034082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P00LogP1 = N3.frac (19190095632360312151969) (4245639376604320592568225) := by simp only [q11EdgeS005G034082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P00LogY = N3.frac (-138528320687) (2060494934865) := by simp only [q11EdgeS005G034082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138528320687 : Int) * (-138528320687 : Int) * (4245639376604320592568225 : Int) = (19190095632360312151969 : Int) * 2060494934865 * 2060494934865 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) = N3.frac (19190095632360312151969) (4245639376604320592568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P00LogY ^ 2) = (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) := pow_two q11EdgeS005G034082P00LogY
  have hBridge10 : (q11EdgeS005G034082P00LogY ^ 2) = N3.frac (19190095632360312151969) (4245639376604320592568225) := hBridge9.trans hBridge8
  have hInt11 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18025453716173123983435821431457210601101279650625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19190095632360312151969 : Int) * (19190095632360312151969 : Int) * (18025453716173123983435821431457210601101279650625 : Int) = (368259770379134328731443479045672531750576961 : Int) * 4245639376604320592568225 * 4245639376604320592568225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P00LogP1 * (q11EdgeS005G034082P00LogY ^ 2)) = N3.frac (368259770379134328731443479045672531750576961) (18025453716173123983435821431457210601101279650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18025453716173123983435821431457210601101279650625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18025453716173123983435821431457210601101279650625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (368259770379134328731443479045672531750576961 : Int) * 18025453716173123983435821431457210601101279650625 = (368259770379134328731443479045672531750576961 : Int) * 18025453716173123983435821431457210601101279650625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P00LogP1 * (q11EdgeS005G034082P00LogY ^ 2)) = q11EdgeS005G034082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P00LogY ^ 2) 1 q11EdgeS005G034082P00LogP1 q11EdgeS005G034082P00LogP2 q11EdgeS005G034082P00LogP1_exact hBridge19
theorem q11EdgeS005G034082P00LogP3_exact : (q11EdgeS005G034082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G034082P00LogP3 := by
  have hBridge1 : q11EdgeS005G034082P00LogP3 = N3.frac (7066940211126637136079441301289792645859766681117857215575262186209) (76529576078543296088073950936331225564112550414696997674234027799476390625) := by simp only [q11EdgeS005G034082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P00LogP2 = N3.frac (368259770379134328731443479045672531750576961) (18025453716173123983435821431457210601101279650625) := by simp only [q11EdgeS005G034082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P00LogY = N3.frac (-138528320687) (2060494934865) := by simp only [q11EdgeS005G034082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138528320687 : Int) * (-138528320687 : Int) * (4245639376604320592568225 : Int) = (19190095632360312151969 : Int) * 2060494934865 * 2060494934865 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) = N3.frac (19190095632360312151969) (4245639376604320592568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P00LogY ^ 2) = (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) := pow_two q11EdgeS005G034082P00LogY
  have hBridge10 : (q11EdgeS005G034082P00LogY ^ 2) = N3.frac (19190095632360312151969) (4245639376604320592568225) := hBridge9.trans hBridge8
  have hInt11 : (18025453716173123983435821431457210601101279650625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (76529576078543296088073950936331225564112550414696997674234027799476390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (368259770379134328731443479045672531750576961 : Int) * (19190095632360312151969 : Int) * (76529576078543296088073950936331225564112550414696997674234027799476390625 : Int) = (7066940211126637136079441301289792645859766681117857215575262186209 : Int) * 18025453716173123983435821431457210601101279650625 * 4245639376604320592568225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P00LogP2 * (q11EdgeS005G034082P00LogY ^ 2)) = N3.frac (7066940211126637136079441301289792645859766681117857215575262186209) (76529576078543296088073950936331225564112550414696997674234027799476390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76529576078543296088073950936331225564112550414696997674234027799476390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (76529576078543296088073950936331225564112550414696997674234027799476390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7066940211126637136079441301289792645859766681117857215575262186209 : Int) * 76529576078543296088073950936331225564112550414696997674234027799476390625 = (7066940211126637136079441301289792645859766681117857215575262186209 : Int) * 76529576078543296088073950936331225564112550414696997674234027799476390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P00LogP2 * (q11EdgeS005G034082P00LogY ^ 2)) = q11EdgeS005G034082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P00LogY ^ 2) 2 q11EdgeS005G034082P00LogP2 q11EdgeS005G034082P00LogP3 q11EdgeS005G034082P00LogP2_exact hBridge19
theorem q11EdgeS005G034082P00LogP4_exact : (q11EdgeS005G034082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G034082P00LogP4 := by
  have hBridge1 : q11EdgeS005G034082P00LogP4 = N3.frac (135615258479692741539234373945360620406506174355382451480880341378682098601682356383995521) (324916981673899485357133871651986318822602517848209543502115798159042528549622910118880722062890625) := by simp only [q11EdgeS005G034082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P00LogP3 = N3.frac (7066940211126637136079441301289792645859766681117857215575262186209) (76529576078543296088073950936331225564112550414696997674234027799476390625) := by simp only [q11EdgeS005G034082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P00LogY = N3.frac (-138528320687) (2060494934865) := by simp only [q11EdgeS005G034082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138528320687 : Int) * (-138528320687 : Int) * (4245639376604320592568225 : Int) = (19190095632360312151969 : Int) * 2060494934865 * 2060494934865 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) = N3.frac (19190095632360312151969) (4245639376604320592568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P00LogY ^ 2) = (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) := pow_two q11EdgeS005G034082P00LogY
  have hBridge10 : (q11EdgeS005G034082P00LogY ^ 2) = N3.frac (19190095632360312151969) (4245639376604320592568225) := hBridge9.trans hBridge8
  have hInt11 : (76529576078543296088073950936331225564112550414696997674234027799476390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (324916981673899485357133871651986318822602517848209543502115798159042528549622910118880722062890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7066940211126637136079441301289792645859766681117857215575262186209 : Int) * (19190095632360312151969 : Int) * (324916981673899485357133871651986318822602517848209543502115798159042528549622910118880722062890625 : Int) = (135615258479692741539234373945360620406506174355382451480880341378682098601682356383995521 : Int) * 76529576078543296088073950936331225564112550414696997674234027799476390625 * 4245639376604320592568225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P00LogP3 * (q11EdgeS005G034082P00LogY ^ 2)) = N3.frac (135615258479692741539234373945360620406506174355382451480880341378682098601682356383995521) (324916981673899485357133871651986318822602517848209543502115798159042528549622910118880722062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (324916981673899485357133871651986318822602517848209543502115798159042528549622910118880722062890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (324916981673899485357133871651986318822602517848209543502115798159042528549622910118880722062890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (135615258479692741539234373945360620406506174355382451480880341378682098601682356383995521 : Int) * 324916981673899485357133871651986318822602517848209543502115798159042528549622910118880722062890625 = (135615258479692741539234373945360620406506174355382451480880341378682098601682356383995521 : Int) * 324916981673899485357133871651986318822602517848209543502115798159042528549622910118880722062890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P00LogP3 * (q11EdgeS005G034082P00LogY ^ 2)) = q11EdgeS005G034082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P00LogY ^ 2) 3 q11EdgeS005G034082P00LogP3 q11EdgeS005G034082P00LogP4 q11EdgeS005G034082P00LogP3_exact hBridge19
theorem q11EdgeS005G034082P00LogP5_exact : (q11EdgeS005G034082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G034082P00LogP5 := by
  have hBridge1 : q11EdgeS005G034082P00LogP5 = N3.frac (2602469779432566465736816783063030303048613550840672373103367143076810924953478198384288977842160483481967330849) (1379480331522132069399033027840173291613568992959327051571261645149246509921398037567635793842434652317984522025436025390625) := by simp only [q11EdgeS005G034082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P00LogP4 = N3.frac (135615258479692741539234373945360620406506174355382451480880341378682098601682356383995521) (324916981673899485357133871651986318822602517848209543502115798159042528549622910118880722062890625) := by simp only [q11EdgeS005G034082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P00LogY = N3.frac (-138528320687) (2060494934865) := by simp only [q11EdgeS005G034082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138528320687 : Int) * (-138528320687 : Int) * (4245639376604320592568225 : Int) = (19190095632360312151969 : Int) * 2060494934865 * 2060494934865 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) = N3.frac (19190095632360312151969) (4245639376604320592568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P00LogY ^ 2) = (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) := pow_two q11EdgeS005G034082P00LogY
  have hBridge10 : (q11EdgeS005G034082P00LogY ^ 2) = N3.frac (19190095632360312151969) (4245639376604320592568225) := hBridge9.trans hBridge8
  have hInt11 : (324916981673899485357133871651986318822602517848209543502115798159042528549622910118880722062890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1379480331522132069399033027840173291613568992959327051571261645149246509921398037567635793842434652317984522025436025390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (135615258479692741539234373945360620406506174355382451480880341378682098601682356383995521 : Int) * (19190095632360312151969 : Int) * (1379480331522132069399033027840173291613568992959327051571261645149246509921398037567635793842434652317984522025436025390625 : Int) = (2602469779432566465736816783063030303048613550840672373103367143076810924953478198384288977842160483481967330849 : Int) * 324916981673899485357133871651986318822602517848209543502115798159042528549622910118880722062890625 * 4245639376604320592568225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P00LogP4 * (q11EdgeS005G034082P00LogY ^ 2)) = N3.frac (2602469779432566465736816783063030303048613550840672373103367143076810924953478198384288977842160483481967330849) (1379480331522132069399033027840173291613568992959327051571261645149246509921398037567635793842434652317984522025436025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1379480331522132069399033027840173291613568992959327051571261645149246509921398037567635793842434652317984522025436025390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1379480331522132069399033027840173291613568992959327051571261645149246509921398037567635793842434652317984522025436025390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2602469779432566465736816783063030303048613550840672373103367143076810924953478198384288977842160483481967330849 : Int) * 1379480331522132069399033027840173291613568992959327051571261645149246509921398037567635793842434652317984522025436025390625 = (2602469779432566465736816783063030303048613550840672373103367143076810924953478198384288977842160483481967330849 : Int) * 1379480331522132069399033027840173291613568992959327051571261645149246509921398037567635793842434652317984522025436025390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P00LogP4 * (q11EdgeS005G034082P00LogY ^ 2)) = q11EdgeS005G034082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P00LogY ^ 2) 4 q11EdgeS005G034082P00LogP4 q11EdgeS005G034082P00LogP5 q11EdgeS005G034082P00LogP4_exact hBridge19
theorem q11EdgeS005G034082P00LogP6_exact : (q11EdgeS005G034082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G034082P00LogP6 := by
  have hBridge1 : q11EdgeS005G034082P00LogP6 = N3.frac (49941643947638598659347402209232406559514151465501301004759257148654388661641515042253290461985956939956585628311734878751958189791681) (5856776014761546300694565603983316180284290639615768814298075707395653360715428900810845523195057202460224672435966471878008574200092916777587890625) := by simp only [q11EdgeS005G034082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P00LogP5 = N3.frac (2602469779432566465736816783063030303048613550840672373103367143076810924953478198384288977842160483481967330849) (1379480331522132069399033027840173291613568992959327051571261645149246509921398037567635793842434652317984522025436025390625) := by simp only [q11EdgeS005G034082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P00LogY = N3.frac (-138528320687) (2060494934865) := by simp only [q11EdgeS005G034082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138528320687 : Int) * (-138528320687 : Int) * (4245639376604320592568225 : Int) = (19190095632360312151969 : Int) * 2060494934865 * 2060494934865 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) = N3.frac (19190095632360312151969) (4245639376604320592568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P00LogY ^ 2) = (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) := pow_two q11EdgeS005G034082P00LogY
  have hBridge10 : (q11EdgeS005G034082P00LogY ^ 2) = N3.frac (19190095632360312151969) (4245639376604320592568225) := hBridge9.trans hBridge8
  have hInt11 : (1379480331522132069399033027840173291613568992959327051571261645149246509921398037567635793842434652317984522025436025390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5856776014761546300694565603983316180284290639615768814298075707395653360715428900810845523195057202460224672435966471878008574200092916777587890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2602469779432566465736816783063030303048613550840672373103367143076810924953478198384288977842160483481967330849 : Int) * (19190095632360312151969 : Int) * (5856776014761546300694565603983316180284290639615768814298075707395653360715428900810845523195057202460224672435966471878008574200092916777587890625 : Int) = (49941643947638598659347402209232406559514151465501301004759257148654388661641515042253290461985956939956585628311734878751958189791681 : Int) * 1379480331522132069399033027840173291613568992959327051571261645149246509921398037567635793842434652317984522025436025390625 * 4245639376604320592568225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P00LogP5 * (q11EdgeS005G034082P00LogY ^ 2)) = N3.frac (49941643947638598659347402209232406559514151465501301004759257148654388661641515042253290461985956939956585628311734878751958189791681) (5856776014761546300694565603983316180284290639615768814298075707395653360715428900810845523195057202460224672435966471878008574200092916777587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5856776014761546300694565603983316180284290639615768814298075707395653360715428900810845523195057202460224672435966471878008574200092916777587890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5856776014761546300694565603983316180284290639615768814298075707395653360715428900810845523195057202460224672435966471878008574200092916777587890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (49941643947638598659347402209232406559514151465501301004759257148654388661641515042253290461985956939956585628311734878751958189791681 : Int) * 5856776014761546300694565603983316180284290639615768814298075707395653360715428900810845523195057202460224672435966471878008574200092916777587890625 = (49941643947638598659347402209232406559514151465501301004759257148654388661641515042253290461985956939956585628311734878751958189791681 : Int) * 5856776014761546300694565603983316180284290639615768814298075707395653360715428900810845523195057202460224672435966471878008574200092916777587890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P00LogP5 * (q11EdgeS005G034082P00LogY ^ 2)) = q11EdgeS005G034082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P00LogY ^ 2) 5 q11EdgeS005G034082P00LogP5 q11EdgeS005G034082P00LogP6 q11EdgeS005G034082P00LogP5_exact hBridge19
def q11EdgeS005G034082P00LogPositive : QI := ⟨((-1672311784931 : Rat) / 1099511627776), ((-1672311784929 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082P00LogPositive_exact : logPos q11EdgeS005G034082P00LogArgument q11EdgeS005G034082P00LogK = q11EdgeS005G034082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G034082P00LogArgument q11EdgeS005G034082P00LogK q11EdgeS005G034082P00LogDown q11EdgeS005G034082P00LogUp q11EdgeS005G034082P00LogY q11EdgeS005G034082P00LogH0 q11EdgeS005G034082P00LogP6 q11EdgeS005G034082P00LogPositive
    q11EdgeS005G034082P00LogDown_exact q11EdgeS005G034082P00LogUp_exact q11EdgeS005G034082P00LogY_exact q11EdgeS005G034082P00LogH0_exact q11EdgeS005G034082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P00LogDown = N3.frac (960983307089) (1099511627776) := by simp only [q11EdgeS005G034082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082P00LogUp = N3.frac (480491653545) (549755813888) := by simp only [q11EdgeS005G034082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082P00LogY = N3.frac (-138528320687) (2060494934865) := by simp only [q11EdgeS005G034082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G034082P00LogH0 = N3.frac (11820050826520934418203662606574569306825143973254655962582871359910918242550512068784772037998564720856514540922286276718652) (11802220614133796593747282571521482606027201384207575885665238519610220140438627654745328458429718692053867577328730439453125) := by simp only [q11EdgeS005G034082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082P00LogP6 = N3.frac (49941643947638598659347402209232406559514151465501301004759257148654388661641515042253290461985956939956585628311734878751958189791681) (5856776014761546300694565603983316180284290639615768814298075707395653360715428900810845523195057202460224672435966471878008574200092916777587890625) := by simp only [q11EdgeS005G034082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (960983307089 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G034082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2060494934865 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-138528320687 : Int) * 1 < (0 : Int) * 2060494934865 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G034082P00LogY) = N3.frac (138528320687) (2060494934865) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-138528320687) (2060494934865))
  have hInt18 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11802220614133796593747282571521482606027201384207575885665238519610220140438627654745328458429718692053867577328730439453125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (24318415795581977510828465868477907006254248772571026914173340330658949573461401241994463270115174076563806866819297777534109623095703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-138528320687 : Int) * (11820050826520934418203662606574569306825143973254655962582871359910918242550512068784772037998564720856514540922286276718652 : Int) * (24318415795581977510828465868477907006254248772571026914173340330658949573461401241994463270115174076563806866819297777534109623095703125 : Int) = (-1637411791432931407603812744041512251514780842161966332300536676559007478056675784660680703262055723296535883637961058086500646330353924 : Int) * 2060494934865 * 11802220614133796593747282571521482606027201384207575885665238519610220140438627654745328458429718692053867577328730439453125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogH0) = N3.frac (-1637411791432931407603812744041512251514780842161966332300536676559007478056675784660680703262055723296535883637961058086500646330353924) (24318415795581977510828465868477907006254248772571026914173340330658949573461401241994463270115174076563806866819297777534109623095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (24318415795581977510828465868477907006254248772571026914173340330658949573461401241994463270115174076563806866819297777534109623095703125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24318415795581977510828465868477907006254248772571026914173340330658949573461401241994463270115174076563806866819297777534109623095703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1637411791432931407603812744041512251514780842161966332300536676559007478056675784660680703262055723296535883637961058086500646330353924 : Int) * (24318415795581977510828465868477907006254248772571026914173340330658949573461401241994463270115174076563806866819297777534109623095703125 : Int) = (-3274823582865862815207625488083024503029561684323932664601073353118014956113351569321361406524111446593071767275922116173001292660707848 : Int) * 1 * 24318415795581977510828465868477907006254248772571026914173340330658949573461401241994463270115174076563806866819297777534109623095703125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogH0)) = N3.frac (-3274823582865862815207625488083024503029561684323932664601073353118014956113351569321361406524111446593071767275922116173001292660707848) (24318415795581977510828465868477907006254248772571026914173340330658949573461401241994463270115174076563806866819297777534109623095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5856776014761546300694565603983316180284290639615768814298075707395653360715428900810845523195057202460224672435966471878008574200092916777587890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12067857313054986623356330658439072457441580038657822751644011785405045570271456022776781692001376237073229754184212696355601131322331974032583826385172119140625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (138528320687 : Int) * (49941643947638598659347402209232406559514151465501301004759257148654388661641515042253290461985956939956585628311734878751958189791681 : Int) * (12067857313054986623356330658439072457441580038657822751644011785405045570271456022776781692001376237073229754184212696355601131322331974032583826385172119140625 : Int) = (6918332068414452431461365203380919087989138725127655242803005687520692383049812531605798176198949025868879097776343395689074326444677995292804847 : Int) * 2060494934865 * 5856776014761546300694565603983316180284290639615768814298075707395653360715428900810845523195057202460224672435966471878008574200092916777587890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G034082P00LogY) * q11EdgeS005G034082P00LogP6) = N3.frac (6918332068414452431461365203380919087989138725127655242803005687520692383049812531605798176198949025868879097776343395689074326444677995292804847) (12067857313054986623356330658439072457441580038657822751644011785405045570271456022776781692001376237073229754184212696355601131322331974032583826385172119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2060494934865 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-138528320687 : Int) * (-138528320687 : Int) * (4245639376604320592568225 : Int) = (19190095632360312151969 : Int) * 2060494934865 * 2060494934865 := by decide +kernel
  have hBridge37 : (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) = N3.frac (19190095632360312151969) (4245639376604320592568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G034082P00LogY ^ 2) = (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogY) := pow_two q11EdgeS005G034082P00LogY
  have hBridge39 : (q11EdgeS005G034082P00LogY ^ 2) = N3.frac (19190095632360312151969) (4245639376604320592568225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4245639376604320592568225 - (19190095632360312151969 : Int) * 1) * (4245639376604320592568225 : Int) = (4226449280971960280416256 : Int) * 1 * 4245639376604320592568225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G034082P00LogY ^ 2)) = N3.frac (4226449280971960280416256) (4245639376604320592568225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (12067857313054986623356330658439072457441580038657822751644011785405045570271456022776781692001376237073229754184212696355601131322331974032583826385172119140625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4245639376604320592568225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (12013311150422486914391313882442285922033828818200274460716561899604433053147903194345755947711569152745928122506287563411240291473462769146107684454400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4226449280971960280416256 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (6918332068414452431461365203380919087989138725127655242803005687520692383049812531605798176198949025868879097776343395689074326444677995292804847 : Int) * 4245639376604320592568225 * (12013311150422486914391313882442285922033828818200274460716561899604433053147903194345755947711569152745928122506287563411240291473462769146107684454400000000000 : Int) = (6918332068414452431461365203380919087989138725127655242803005687520692383049812531605798176198949025868879097776343395689074326444677995292804847 : Int) * 12067857313054986623356330658439072457441580038657822751644011785405045570271456022776781692001376237073229754184212696355601131322331974032583826385172119140625 * (4226449280971960280416256 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G034082P00LogY) * q11EdgeS005G034082P00LogP6) / ((1 : Rat) - (q11EdgeS005G034082P00LogY ^ 2))) = N3.frac (6918332068414452431461365203380919087989138725127655242803005687520692383049812531605798176198949025868879097776343395689074326444677995292804847) (12013311150422486914391313882442285922033828818200274460716561899604433053147903194345755947711569152745928122506287563411240291473462769146107684454400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (12013311150422486914391313882442285922033828818200274460716561899604433053147903194345755947711569152745928122506287563411240291473462769146107684454400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (6006655575211243457195656941221142961016914409100137230358280949802216526573951597172877973855784576372964061253143781705620145736731384573053842227200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (6918332068414452431461365203380919087989138725127655242803005687520692383049812531605798176198949025868879097776343395689074326444677995292804847 : Int) * (6006655575211243457195656941221142961016914409100137230358280949802216526573951597172877973855784576372964061253143781705620145736731384573053842227200000000000 : Int) = (6918332068414452431461365203380919087989138725127655242803005687520692383049812531605798176198949025868879097776343395689074326444677995292804847 : Int) * 1 * 12013311150422486914391313882442285922033828818200274460716561899604433053147903194345755947711569152745928122506287563411240291473462769146107684454400000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G034082P00LogY) * q11EdgeS005G034082P00LogP6) / ((1 : Rat) - (q11EdgeS005G034082P00LogY ^ 2)))) = N3.frac (6918332068414452431461365203380919087989138725127655242803005687520692383049812531605798176198949025868879097776343395689074326444677995292804847) (6006655575211243457195656941221142961016914409100137230358280949802216526573951597172877973855784576372964061253143781705620145736731384573053842227200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS005G034082P00LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G034082P00LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS005G034082P00LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G034082P00LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((480491653545 : Int) * 1099511627776 - (960983307089 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G034082P00LogUp - q11EdgeS005G034082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (960983307089 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (960983307089 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (960983307089 : Int) = (1 : Int) * 1099511627776 * (960983307089 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082P00LogUp - q11EdgeS005G034082P00LogDown) / q11EdgeS005G034082P00LogDown) = N3.frac (1) (960983307089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (24318415795581977510828465868477907006254248772571026914173340330658949573461401241994463270115174076563806866819297777534109623095703125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6006655575211243457195656941221142961016914409100137230358280949802216526573951597172877973855784576372964061253143781705620145736731384573053842227200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (92502495858253149240813116894805601599660481900142113347517526626954134509238854596462320797379082476143646543298414238266550244345663322425029170298880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-3274823582865862815207625488083024503029561684323932664601073353118014956113351569321361406524111446593071767275922116173001292660707848 : Int) * 6006655575211243457195656941221142961016914409100137230358280949802216526573951597172877973855784576372964061253143781705620145736731384573053842227200000000000 - (6918332068414452431461365203380919087989138725127655242803005687520692383049812531605798176198949025868879097776343395689074326444677995292804847 : Int) * 24318415795581977510828465868477907006254248772571026914173340330658949573461401241994463270115174076563806866819297777534109623095703125) * (92502495858253149240813116894805601599660481900142113347517526626954134509238854596462320797379082476143646543298414238266550244345663322425029170298880000000000 : Int) = (-12456788199402206754160056168381961314556056648578845243556137119023350659802621694870575174779397244930877047041798964815198858580337974487696877957375250574023 : Int) * 24318415795581977510828465868477907006254248772571026914173340330658949573461401241994463270115174076563806866819297777534109623095703125 * 6006655575211243457195656941221142961016914409100137230358280949802216526573951597172877973855784576372964061253143781705620145736731384573053842227200000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P00LogY) * q11EdgeS005G034082P00LogP6) / ((1 : Rat) - (q11EdgeS005G034082P00LogY ^ 2))))) = N3.frac (-12456788199402206754160056168381961314556056648578845243556137119023350659802621694870575174779397244930877047041798964815198858580337974487696877957375250574023) (92502495858253149240813116894805601599660481900142113347517526626954134509238854596462320797379082476143646543298414238266550244345663322425029170298880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G034082P00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (92502495858253149240813116894805601599660481900142113347517526626954134509238854596462320797379082476143646543298414238266550244345663322425029170298880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (4516723430578767052774077973379179765608421967780376628296754229831744849083928447092886757684525511530451491371992882727858898649690591915284627456000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-12456788199402206754160056168381961314556056648578845243556137119023350659802621694870575174779397244930877047041798964815198858580337974487696877957375250574023 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 92502495858253149240813116894805601599660481900142113347517526626954134509238854596462320797379082476143646543298414238266550244345663322425029170298880000000000) * (4516723430578767052774077973379179765608421967780376628296754229831744849083928447092886757684525511530451491371992882727858898649690591915284627456000000000000000000000 : Int) = (-6869749833848368375464414461665612557408311157763231873942604138487106920276249371491535668069567068247913205124037009495699561957185226263844152715901651495712273158091 : Int) * 92502495858253149240813116894805601599660481900142113347517526626954134509238854596462320797379082476143646543298414238266550244345663322425029170298880000000000 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P00LogY) * q11EdgeS005G034082P00LogP6) / ((1 : Rat) - (q11EdgeS005G034082P00LogY ^ 2))))) + ((q11EdgeS005G034082P00LogK : Rat) * L2.hi)) = N3.frac (-6869749833848368375464414461665612557408311157763231873942604138487106920276249371491535668069567068247913205124037009495699561957185226263844152715901651495712273158091) (4516723430578767052774077973379179765608421967780376628296754229831744849083928447092886757684525511530451491371992882727858898649690591915284627456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (24318415795581977510828465868477907006254248772571026914173340330658949573461401241994463270115174076563806866819297777534109623095703125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6006655575211243457195656941221142961016914409100137230358280949802216526573951597172877973855784576372964061253143781705620145736731384573053842227200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (462512479291265746204065584474028007998302409500710566737587633134770672546194272982311603986895412380718232716492071191332751221728316612125145851494400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-3274823582865862815207625488083024503029561684323932664601073353118014956113351569321361406524111446593071767275922116173001292660707848 : Int) * 6006655575211243457195656941221142961016914409100137230358280949802216526573951597172877973855784576372964061253143781705620145736731384573053842227200000000000 + (6918332068414452431461365203380919087989138725127655242803005687520692383049812531605798176198949025868879097776343395689074326444677995292804847 : Int) * 24318415795581977510828465868477907006254248772571026914173340330658949573461401241994463270115174076563806866819297777534109623095703125) * (462512479291265746204065584474028007998302409500710566737587633134770672546194272982311603986895412380718232716492071191332751221728316612125145851494400000000000 : Int) = (-62283940997009968347661745016235361522538962581354675890417015936209361636137230287725886202767118931735250597059011016694936736018753754992211909375601160923677 : Int) * 24318415795581977510828465868477907006254248772571026914173340330658949573461401241994463270115174076563806866819297777534109623095703125 * 6006655575211243457195656941221142961016914409100137230358280949802216526573951597172877973855784576372964061253143781705620145736731384573053842227200000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P00LogY) * q11EdgeS005G034082P00LogP6) / ((1 : Rat) - (q11EdgeS005G034082P00LogY ^ 2))))) = N3.frac (-62283940997009968347661745016235361522538962581354675890417015936209361636137230287725886202767118931735250597059011016694936736018753754992211909375601160923677) (462512479291265746204065584474028007998302409500710566737587633134770672546194272982311603986895412380718232716492071191332751221728316612125145851494400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (462512479291265746204065584474028007998302409500710566737587633134770672546194272982311603986895412380718232716492071191332751221728316612125145851494400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (960983307089 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (462512479291265746204065584474028007998302409500710566737587633134770672546194272982311603986895412380718232716492071191332751221728316612125145851494400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-62283940997009968347661745016235361522538962581354675890417015936209361636137230287725886202767118931735250597059011016694936736018753754992211909375601160923677 : Int) * 960983307089 + (1 : Int) * 462512479291265746204065584474028007998302409500710566737587633134770672546194272982311603986895412380718232716492071191332751221728316612125145851494400000000000) * (462512479291265746204065584474028007998302409500710566737587633134770672546194272982311603986895412380718232716492071191332751221728316612125145851494400000000000 : Int) = (-62283940996528677490807734273316120961418356562275752936968994779395746194034281356689946971701877324554982574628446175759388830244289571081261826406001160923677 : Int) * 462512479291265746204065584474028007998302409500710566737587633134770672546194272982311603986895412380718232716492071191332751221728316612125145851494400000000000 * 960983307089 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P00LogY) * q11EdgeS005G034082P00LogP6) / ((1 : Rat) - (q11EdgeS005G034082P00LogY ^ 2))))) + ((q11EdgeS005G034082P00LogUp - q11EdgeS005G034082P00LogDown) / q11EdgeS005G034082P00LogDown)) = N3.frac (-62283940996528677490807734273316120961418356562275752936968994779395746194034281356689946971701877324554982574628446175759388830244289571081261826406001160923677) (462512479291265746204065584474028007998302409500710566737587633134770672546194272982311603986895412380718232716492071191332751221728316612125145851494400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G034082P00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (462512479291265746204065584474028007998302409500710566737587633134770672546194272982311603986895412380718232716492071191332751221728316612125145851494400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (4516723430578767052774077973379179765608421967780376628296754229831744849083928447092886757684525511530451491371992882727858898649690591915284627456000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-62283940996528677490807734273316120961418356562275752936968994779395746194034281356689946971701877324554982574628446175759388830244289571081261826406001160923677 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 462512479291265746204065584474028007998302409500710566737587633134770672546194272982311603986895412380718232716492071191332751221728316612125145851494400000000000) * (4516723430578767052774077973379179765608421967780376628296754229831744849083928447092886757684525511530451491371992882727858898649690591915284627456000000000000000000000 : Int) = (-6869749833843657864908578802220532312254306686576058736278460626429270707010097004460945138310900101001194202501436038078921808753177565680446808323085911992092270309429 : Int) * 462512479291265746204065584474028007998302409500710566737587633134770672546194272982311603986895412380718232716492071191332751221728316612125145851494400000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P00LogY) * q11EdgeS005G034082P00LogP6) / ((1 : Rat) - (q11EdgeS005G034082P00LogY ^ 2))))) + ((q11EdgeS005G034082P00LogUp - q11EdgeS005G034082P00LogDown) / q11EdgeS005G034082P00LogDown)) + ((q11EdgeS005G034082P00LogK : Rat) * L2.lo)) = N3.frac (-6869749833843657864908578802220532312254306686576058736278460626429270707010097004460945138310900101001194202501436038078921808753177565680446808323085911992092270309429) (4516723430578767052774077973379179765608421967780376628296754229831744849083928447092886757684525511530451491371992882727858898649690591915284627456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4516723430578767052774077973379179765608421967780376628296754229831744849083928447092886757684525511530451491371992882727858898649690591915284627456000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-1672311784931 : Int) * 4516723430578767052774077973379179765608421967780376628296754229831744849083928447092886757684525511530451491371992882727858898649690591915284627456000000000000000000000 ≤ (-6869749833848368375464414461665612557408311157763231873942604138487106920276249371491535668069567068247913205124037009495699561957185226263844152715901651495712273158091 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-6869749833848368375464414461665612557408311157763231873942604138487106920276249371491535668069567068247913205124037009495699561957185226263844152715901651495712273158091 : Int) * 1099511627776 < ((-1672311784931 : Int)+1) * 4516723430578767052774077973379179765608421967780376628296754229831744849083928447092886757684525511530451491371992882727858898649690591915284627456000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P00LogY) * q11EdgeS005G034082P00LogP6) / ((1 : Rat) - (q11EdgeS005G034082P00LogY ^ 2))))) + ((q11EdgeS005G034082P00LogK : Rat) * L2.hi))) = N3.frac (-1672311784931) 1099511627776 := root129_rdn_cert (-1672311784931 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4516723430578767052774077973379179765608421967780376628296754229831744849083928447092886757684525511530451491371992882727858898649690591915284627456000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-1672311784929 : Int)-1) * 4516723430578767052774077973379179765608421967780376628296754229831744849083928447092886757684525511530451491371992882727858898649690591915284627456000000000000000000000 < (-6869749833843657864908578802220532312254306686576058736278460626429270707010097004460945138310900101001194202501436038078921808753177565680446808323085911992092270309429 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-6869749833843657864908578802220532312254306686576058736278460626429270707010097004460945138310900101001194202501436038078921808753177565680446808323085911992092270309429 : Int) * 1099511627776 ≤ (-1672311784929 : Int) * 4516723430578767052774077973379179765608421967780376628296754229831744849083928447092886757684525511530451491371992882727858898649690591915284627456000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P00LogY) * q11EdgeS005G034082P00LogP6) / ((1 : Rat) - (q11EdgeS005G034082P00LogY ^ 2))))) + ((q11EdgeS005G034082P00LogUp - q11EdgeS005G034082P00LogDown) / q11EdgeS005G034082P00LogDown)) + ((q11EdgeS005G034082P00LogK : Rat) * L2.lo))) = N3.frac (-1672311784929) 1099511627776 := root129_rup_cert (-1672311784929 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G034082P00LogPositive.lo = N3.frac (-1672311784931) (1099511627776) := by simp only [q11EdgeS005G034082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G034082P00LogPositive.hi = N3.frac (-1672311784929) (1099511627776) := by simp only [q11EdgeS005G034082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-1672311784931 : Int) * 1099511627776 = (-1672311784931 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082P00LogY) * q11EdgeS005G034082P00LogP6) / ((1 : Rat) - (q11EdgeS005G034082P00LogY ^ 2))))) + ((q11EdgeS005G034082P00LogK : Rat) * L2.hi))) = q11EdgeS005G034082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-1672311784929 : Int) * 1099511627776 = (-1672311784929 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G034082P00LogY * q11EdgeS005G034082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082P00LogY) * q11EdgeS005G034082P00LogP6) / ((1 : Rat) - (q11EdgeS005G034082P00LogY ^ 2))))) + ((q11EdgeS005G034082P00LogUp - q11EdgeS005G034082P00LogDown) / q11EdgeS005G034082P00LogDown)) + ((q11EdgeS005G034082P00LogK : Rat) * L2.lo))) = q11EdgeS005G034082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G034082P00LogValue : QI := ⟨((-1672311784931 : Rat) / 1099511627776), ((-1672311784929 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082P00LogValue_exact : logI q11EdgeS005G034082P00LogArgument = q11EdgeS005G034082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G034082P00LogArgument q11EdgeS005G034082P00LogK q11EdgeS005G034082P00LogPositive q11EdgeS005G034082P00LogValue q11EdgeS005G034082P00LogK_exact q11EdgeS005G034082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P00LogArgument = N3.frac (16651938302771085137362552293892689185135948161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (76209439451589562229298702971681882604025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 76209439451589562229298702971681882604025000000 < (16651938302771085137362552293892689185135948161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G034082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082P00LogPositive.lo = N3.frac (-1672311784931) (1099511627776) := by simp only [q11EdgeS005G034082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G034082P00LogPositive.hi = N3.frac (-1672311784929) (1099511627776) := by simp only [q11EdgeS005G034082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G034082P00LogValue.lo = N3.frac (-1672311784931) (1099511627776) := by simp only [q11EdgeS005G034082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G034082P00LogValue.hi = N3.frac (-1672311784929) (1099511627776) := by simp only [q11EdgeS005G034082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1672311784931 : Int) * 1099511627776 = (-1672311784931 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082P00LogPositive.lo = q11EdgeS005G034082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1672311784929 : Int) * 1099511627776 = (-1672311784929 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G034082P00LogPositive.hi = q11EdgeS005G034082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G034082P00AtanMagnitude : Rat := ((97696440942395080306881 : Rat) / 84305063489450000000000)
def q11EdgeS005G034082P00AtanReduced : Rat := ((84305063489450000000000 : Rat) / 97696440942395080306881)
def q11EdgeS005G034082P00AtanRatio : Rat := ((44130931130614759079357 : Rat) / 643700954237930321227524)
def q11EdgeS005G034082P00AtanDown : Rat := ((75380456721 : Rat) / 1099511627776)
def q11EdgeS005G034082P00AtanUp : Rat := ((37690228361 : Rat) / 549755813888)
def q11EdgeS005G034082P00AtanIndex : Nat := 3
theorem q11EdgeS005G034082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G034082P00AtanArgument = q11EdgeS005G034082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G034082P00AtanArgument = N3.frac (-97696440942395080306881) (84305063489450000000000) := by simp only [q11EdgeS005G034082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-97696440942395080306881 : Int) * 1 < (0 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G034082P00AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G034082P00AtanArgument) = N3.frac (97696440942395080306881) (84305063489450000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-97696440942395080306881) (84305063489450000000000))
  have hBridge8 : q11EdgeS005G034082P00AtanMagnitude = N3.frac (97696440942395080306881) (84305063489450000000000) := by simp only [q11EdgeS005G034082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (97696440942395080306881 : Int) * 84305063489450000000000 = (97696440942395080306881 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G034082P00AtanArgument) = q11EdgeS005G034082P00AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G034082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G034082P00AtanMagnitude = q11EdgeS005G034082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G034082P00AtanMagnitude = N3.frac (97696440942395080306881) (84305063489450000000000) := by simp only [q11EdgeS005G034082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 84305063489450000000000 < (97696440942395080306881 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G034082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (97696440942395080306881 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (97696440942395080306881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 84305063489450000000000 * (97696440942395080306881 : Int) = (84305063489450000000000 : Int) * 1 * (97696440942395080306881 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G034082P00AtanMagnitude) = N3.frac (84305063489450000000000) (97696440942395080306881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G034082P00AtanReduced = N3.frac (84305063489450000000000) (97696440942395080306881) := by simp only [q11EdgeS005G034082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (97696440942395080306881 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (97696440942395080306881 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (84305063489450000000000 : Int) * 97696440942395080306881 = (84305063489450000000000 : Int) * 97696440942395080306881 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G034082P00AtanMagnitude) = q11EdgeS005G034082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G034082P00AtanIndex_exact : atIdx q11EdgeS005G034082P00AtanReduced = q11EdgeS005G034082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G034082P00AtanReduced = N3.frac (84305063489450000000000) (97696440942395080306881) := by simp only [q11EdgeS005G034082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (97696440942395080306881 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 97696440942395080306881 ≤ (84305063489450000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (97696440942395080306881 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 97696440942395080306881 ≤ (84305063489450000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (97696440942395080306881 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 97696440942395080306881 ≤ (84305063489450000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G034082P00AtanIndex]
theorem q11EdgeS005G034082P00AtanRatio_exact : (q11EdgeS005G034082P00AtanReduced - (q11EdgeS005G034082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G034082P00AtanReduced * ((q11EdgeS005G034082P00AtanIndex : Rat) / 4)) = q11EdgeS005G034082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G034082P00AtanReduced = N3.frac (84305063489450000000000) (97696440942395080306881) := by simp only [q11EdgeS005G034082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G034082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G034082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G034082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G034082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (97696440942395080306881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (390785763769580321227524 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((84305063489450000000000 : Int) * 4 - (3 : Int) * 97696440942395080306881) * (390785763769580321227524 : Int) = (44130931130614759079357 : Int) * 97696440942395080306881 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082P00AtanReduced - ((q11EdgeS005G034082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (44130931130614759079357) (390785763769580321227524) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (97696440942395080306881 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32565480314131693435627 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84305063489450000000000 : Int) * (3 : Int) * (32565480314131693435627 : Int) = (21076265872362500000000 : Int) * 97696440942395080306881 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P00AtanReduced * ((q11EdgeS005G034082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (21076265872362500000000) (32565480314131693435627) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (32565480314131693435627 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32565480314131693435627 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 32565480314131693435627 + (21076265872362500000000 : Int) * 1) * (32565480314131693435627 : Int) = (53641746186494193435627 : Int) * 1 * 32565480314131693435627 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G034082P00AtanReduced * ((q11EdgeS005G034082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (53641746186494193435627) (32565480314131693435627) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (390785763769580321227524 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (32565480314131693435627 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (643700954237930321227524 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (53641746186494193435627 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (44130931130614759079357 : Int) * 32565480314131693435627 * (643700954237930321227524 : Int) = (44130931130614759079357 : Int) * 390785763769580321227524 * (53641746186494193435627 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G034082P00AtanReduced - ((q11EdgeS005G034082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082P00AtanReduced * ((q11EdgeS005G034082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (44130931130614759079357) (643700954237930321227524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G034082P00AtanRatio = N3.frac (44130931130614759079357) (643700954237930321227524) := by simp only [q11EdgeS005G034082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (643700954237930321227524 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (643700954237930321227524 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (44130931130614759079357 : Int) * 643700954237930321227524 = (44130931130614759079357 : Int) * 643700954237930321227524 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G034082P00AtanReduced - ((q11EdgeS005G034082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082P00AtanReduced * ((q11EdgeS005G034082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G034082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G034082P00AtanDown_exact : rdn q11EdgeS005G034082P00AtanRatio = q11EdgeS005G034082P00AtanDown := by
  have hBridge1 : q11EdgeS005G034082P00AtanRatio = N3.frac (44130931130614759079357) (643700954237930321227524) := by simp only [q11EdgeS005G034082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (643700954237930321227524 : Nat) := by decide +kernel
  have hInt3 : (75380456721 : Int) * 643700954237930321227524 ≤ (44130931130614759079357 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (44130931130614759079357 : Int) * 1099511627776 < ((75380456721 : Int)+1) * 643700954237930321227524 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G034082P00AtanRatio) = N3.frac (75380456721) 1099511627776 := root129_rdn_cert (75380456721 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082P00AtanDown = N3.frac (75380456721) (1099511627776) := by simp only [q11EdgeS005G034082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (75380456721 : Int) * 1099511627776 = (75380456721 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G034082P00AtanRatio) = q11EdgeS005G034082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G034082P00AtanUp_exact : rup q11EdgeS005G034082P00AtanRatio = q11EdgeS005G034082P00AtanUp := by
  have hBridge1 : q11EdgeS005G034082P00AtanRatio = N3.frac (44130931130614759079357) (643700954237930321227524) := by simp only [q11EdgeS005G034082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (643700954237930321227524 : Nat) := by decide +kernel
  have hInt3 : ((75380456722 : Int)-1) * 643700954237930321227524 < (44130931130614759079357 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (44130931130614759079357 : Int) * 1099511627776 ≤ (75380456722 : Int) * 643700954237930321227524 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G034082P00AtanRatio) = N3.frac (75380456722) 1099511627776 := root129_rup_cert (75380456722 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082P00AtanUp = N3.frac (37690228361) (549755813888) := by simp only [q11EdgeS005G034082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (75380456722 : Int) * 549755813888 = (37690228361 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G034082P00AtanRatio) = q11EdgeS005G034082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G034082P00AtanH0 : Rat := ((992612982157041844882862869094203204717803306285003701132971093307649190146043983663060300364068796157263638083663017934077 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G034082P00AtanH1 : Rat := ((820043618526825550247166535553303482318008289741280118089881534018881422359042439613914313795885289 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G034082P00AtanH2 : Rat := ((135592136303646954260053387484113613907337456205334915221112666061114604477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G034082P00AtanH3 : Rat := ((16017972709870526177862696865295200621370524096455 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G034082P00AtanH4 : Rat := ((13247044096461721935121367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G034082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082P00AtanP1 : Rat := ((5682213255466554071841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G034082P00AtanP2 : Rat := ((32287547480599814487595977606861416989129281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G034082P00AtanP3 : Rat := ((183464730280770007978792361444608248903486840203296935483710676321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G034082P00AtanP4 : Rat := ((1042485722311987427895253773496639574807581934622259350226027727058923127820526531576961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G034082P00AtanP5 : Rat := ((5923626189955800166760531502401104126392083665366005773579269350774823282686161879423058207985859017414455201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G034082P00AtanP6 : Rat := ((33659307256995687490685770017406050988434881528994156179583507159433668589551607367177852123002696040114252359648770656919230095041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G034082P00AtanH6_exact : hsum (-q11EdgeS005G034082P00AtanDown ^ 2) 6 0 = q11EdgeS005G034082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G034082P00AtanDown = N3.frac (75380456721) (1099511627776) := by simp only [q11EdgeS005G034082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75380456721 : Int) * (75380456721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5682213255466554071841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P00AtanDown ^ 2) = (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) := pow_two q11EdgeS005G034082P00AtanDown
  have hBridge8 : (q11EdgeS005G034082P00AtanDown ^ 2) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P00AtanDown ^ 2)) = N3.frac (-5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G034082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G034082P00AtanH5_exact : hsum (-q11EdgeS005G034082P00AtanDown ^ 2) 5 1 = q11EdgeS005G034082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G034082P00AtanDown = N3.frac (75380456721) (1099511627776) := by simp only [q11EdgeS005G034082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75380456721 : Int) * (75380456721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5682213255466554071841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P00AtanDown ^ 2) = (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) := pow_two q11EdgeS005G034082P00AtanDown
  have hBridge8 : (q11EdgeS005G034082P00AtanDown ^ 2) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P00AtanDown ^ 2)) = N3.frac (-5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5682213255466554071841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P00AtanDown ^ 2)) * q11EdgeS005G034082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082P00AtanDown ^ 2)) * q11EdgeS005G034082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082P00AtanDown ^ 2)) * q11EdgeS005G034082P00AtanH6)) = q11EdgeS005G034082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P00AtanDown ^ 2) 5 0 q11EdgeS005G034082P00AtanH6 q11EdgeS005G034082P00AtanH5 q11EdgeS005G034082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9e90221f9879b020 : q11EdgeS005G034082P00AtanH4 = N3.frac (13247044096461721935121367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G034082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P00AtanH4_exact : hsum (-q11EdgeS005G034082P00AtanDown ^ 2) 4 2 = q11EdgeS005G034082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G034082P00AtanDown = N3.frac (75380456721) (1099511627776) := by simp only [q11EdgeS005G034082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75380456721 : Int) * (75380456721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5682213255466554071841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P00AtanDown ^ 2) = (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) := pow_two q11EdgeS005G034082P00AtanDown
  have hBridge8 : (q11EdgeS005G034082P00AtanDown ^ 2) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P00AtanDown ^ 2)) = N3.frac (-5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P00AtanH4 = N3.frac (13247044096461721935121367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e90221f9879b020
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5682213255466554071841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5682213255466554071841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P00AtanDown ^ 2)) * q11EdgeS005G034082P00AtanH5) = N3.frac (-5682213255466554071841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5682213255466554071841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13247044096461721935121367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082P00AtanDown ^ 2)) * q11EdgeS005G034082P00AtanH5)) = N3.frac (13247044096461721935121367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13247044096461721935121367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13247044096461721935121367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082P00AtanDown ^ 2)) * q11EdgeS005G034082P00AtanH5)) = q11EdgeS005G034082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P00AtanDown ^ 2) 4 1 q11EdgeS005G034082P00AtanH5 q11EdgeS005G034082P00AtanH4 q11EdgeS005G034082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2078f546c03c6a4b : q11EdgeS005G034082P00AtanH3 = N3.frac (16017972709870526177862696865295200621370524096455) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G034082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P00AtanH3_exact : hsum (-q11EdgeS005G034082P00AtanDown ^ 2) 3 3 = q11EdgeS005G034082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G034082P00AtanDown = N3.frac (75380456721) (1099511627776) := by simp only [q11EdgeS005G034082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75380456721 : Int) * (75380456721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5682213255466554071841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P00AtanDown ^ 2) = (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) := pow_two q11EdgeS005G034082P00AtanDown
  have hBridge8 : (q11EdgeS005G034082P00AtanDown ^ 2) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P00AtanDown ^ 2)) = N3.frac (-5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P00AtanH3 = N3.frac (16017972709870526177862696865295200621370524096455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2078f546c03c6a4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P00AtanH4 = N3.frac (13247044096461721935121367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e90221f9879b020
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5682213255466554071841 : Int) * (13247044096461721935121367 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8363614395629417482548042083416084977819125183 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P00AtanDown ^ 2)) * q11EdgeS005G034082P00AtanH4) = N3.frac (-8363614395629417482548042083416084977819125183) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8363614395629417482548042083416084977819125183 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16017972709870526177862696865295200621370524096455 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082P00AtanDown ^ 2)) * q11EdgeS005G034082P00AtanH4)) = N3.frac (16017972709870526177862696865295200621370524096455) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16017972709870526177862696865295200621370524096455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16017972709870526177862696865295200621370524096455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082P00AtanDown ^ 2)) * q11EdgeS005G034082P00AtanH4)) = q11EdgeS005G034082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P00AtanDown ^ 2) 3 2 q11EdgeS005G034082P00AtanH4 q11EdgeS005G034082P00AtanH3 q11EdgeS005G034082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c22110d1eb98eeae : q11EdgeS005G034082P00AtanH2 = N3.frac (135592136303646954260053387484113613907337456205334915221112666061114604477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G034082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P00AtanH2_exact : hsum (-q11EdgeS005G034082P00AtanDown ^ 2) 2 4 = q11EdgeS005G034082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G034082P00AtanDown = N3.frac (75380456721) (1099511627776) := by simp only [q11EdgeS005G034082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75380456721 : Int) * (75380456721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5682213255466554071841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P00AtanDown ^ 2) = (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) := pow_two q11EdgeS005G034082P00AtanDown
  have hBridge8 : (q11EdgeS005G034082P00AtanDown ^ 2) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P00AtanDown ^ 2)) = N3.frac (-5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P00AtanH2 = N3.frac (135592136303646954260053387484113613907337456205334915221112666061114604477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c22110d1eb98eeae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P00AtanH3 = N3.frac (16017972709870526177862696865295200621370524096455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2078f546c03c6a4b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5682213255466554071841 : Int) * (16017972709870526177862696865295200621370524096455 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-91017536857727823572104014618222362275760770817548910850202287683423655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P00AtanDown ^ 2)) * q11EdgeS005G034082P00AtanH3) = N3.frac (-91017536857727823572104014618222362275760770817548910850202287683423655) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-91017536857727823572104014618222362275760770817548910850202287683423655 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135592136303646954260053387484113613907337456205334915221112666061114604477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082P00AtanDown ^ 2)) * q11EdgeS005G034082P00AtanH3)) = N3.frac (135592136303646954260053387484113613907337456205334915221112666061114604477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135592136303646954260053387484113613907337456205334915221112666061114604477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135592136303646954260053387484113613907337456205334915221112666061114604477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082P00AtanDown ^ 2)) * q11EdgeS005G034082P00AtanH3)) = q11EdgeS005G034082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P00AtanDown ^ 2) 2 3 q11EdgeS005G034082P00AtanH3 q11EdgeS005G034082P00AtanH2 q11EdgeS005G034082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cfc4b59b82c08452 : q11EdgeS005G034082P00AtanH1 = N3.frac (820043618526825550247166535553303482318008289741280118089881534018881422359042439613914313795885289) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G034082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P00AtanH1_exact : hsum (-q11EdgeS005G034082P00AtanDown ^ 2) 1 5 = q11EdgeS005G034082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G034082P00AtanDown = N3.frac (75380456721) (1099511627776) := by simp only [q11EdgeS005G034082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75380456721 : Int) * (75380456721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5682213255466554071841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P00AtanDown ^ 2) = (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) := pow_two q11EdgeS005G034082P00AtanDown
  have hBridge8 : (q11EdgeS005G034082P00AtanDown ^ 2) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P00AtanDown ^ 2)) = N3.frac (-5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P00AtanH1 = N3.frac (820043618526825550247166535553303482318008289741280118089881534018881422359042439613914313795885289) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cfc4b59b82c08452
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P00AtanH2 = N3.frac (135592136303646954260053387484113613907337456205334915221112666061114604477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c22110d1eb98eeae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5682213255466554071841 : Int) * (135592136303646954260053387484113613907337456205334915221112666061114604477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-770463434241610491638940440658027268010983788677066113243161664224390688834724048308696558232157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P00AtanDown ^ 2)) * q11EdgeS005G034082P00AtanH2) = N3.frac (-770463434241610491638940440658027268010983788677066113243161664224390688834724048308696558232157) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-770463434241610491638940440658027268010983788677066113243161664224390688834724048308696558232157 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820043618526825550247166535553303482318008289741280118089881534018881422359042439613914313795885289 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082P00AtanDown ^ 2)) * q11EdgeS005G034082P00AtanH2)) = N3.frac (820043618526825550247166535553303482318008289741280118089881534018881422359042439613914313795885289) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820043618526825550247166535553303482318008289741280118089881534018881422359042439613914313795885289 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820043618526825550247166535553303482318008289741280118089881534018881422359042439613914313795885289 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082P00AtanDown ^ 2)) * q11EdgeS005G034082P00AtanH2)) = q11EdgeS005G034082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P00AtanDown ^ 2) 1 4 q11EdgeS005G034082P00AtanH2 q11EdgeS005G034082P00AtanH1 q11EdgeS005G034082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8668881cdc5269f0 : q11EdgeS005G034082P00AtanH0 = N3.frac (992612982157041844882862869094203204717803306285003701132971093307649190146043983663060300364068796157263638083663017934077) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G034082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P00AtanH0_exact : hsum (-q11EdgeS005G034082P00AtanDown ^ 2) 0 6 = q11EdgeS005G034082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G034082P00AtanDown = N3.frac (75380456721) (1099511627776) := by simp only [q11EdgeS005G034082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75380456721 : Int) * (75380456721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5682213255466554071841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P00AtanDown ^ 2) = (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) := pow_two q11EdgeS005G034082P00AtanDown
  have hBridge8 : (q11EdgeS005G034082P00AtanDown ^ 2) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P00AtanDown ^ 2)) = N3.frac (-5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P00AtanH0 = N3.frac (992612982157041844882862869094203204717803306285003701132971093307649190146043983663060300364068796157263638083663017934077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8668881cdc5269f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P00AtanH1 = N3.frac (820043618526825550247166535553303482318008289741280118089881534018881422359042439613914313795885289) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cfc4b59b82c08452
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5682213255466554071841 : Int) * (820043618526825550247166535553303482318008289741280118089881534018881422359042439613914313795885289 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1553220906417962134666012126956366899133423954247351306832758960500144330439876269353160648784268945559083125844767015683 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P00AtanDown ^ 2)) * q11EdgeS005G034082P00AtanH1) = N3.frac (-1553220906417962134666012126956366899133423954247351306832758960500144330439876269353160648784268945559083125844767015683) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1553220906417962134666012126956366899133423954247351306832758960500144330439876269353160648784268945559083125844767015683 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992612982157041844882862869094203204717803306285003701132971093307649190146043983663060300364068796157263638083663017934077 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082P00AtanDown ^ 2)) * q11EdgeS005G034082P00AtanH1)) = N3.frac (992612982157041844882862869094203204717803306285003701132971093307649190146043983663060300364068796157263638083663017934077) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992612982157041844882862869094203204717803306285003701132971093307649190146043983663060300364068796157263638083663017934077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992612982157041844882862869094203204717803306285003701132971093307649190146043983663060300364068796157263638083663017934077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082P00AtanDown ^ 2)) * q11EdgeS005G034082P00AtanH1)) = q11EdgeS005G034082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P00AtanDown ^ 2) 0 5 q11EdgeS005G034082P00AtanH1 q11EdgeS005G034082P00AtanH0 q11EdgeS005G034082P00AtanH1_exact hBridge33
theorem q11EdgeS005G034082P00AtanP0_exact : (q11EdgeS005G034082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G034082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G034082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cbfa0498b70489b3 : q11EdgeS005G034082P00AtanP1 = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G034082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P00AtanP1_exact : (q11EdgeS005G034082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G034082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G034082P00AtanP1 = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cbfa0498b70489b3
  have hBridge2 : q11EdgeS005G034082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P00AtanDown = N3.frac (75380456721) (1099511627776) := by simp only [q11EdgeS005G034082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75380456721 : Int) * (75380456721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5682213255466554071841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P00AtanDown ^ 2) = (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) := pow_two q11EdgeS005G034082P00AtanDown
  have hBridge10 : (q11EdgeS005G034082P00AtanDown ^ 2) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5682213255466554071841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5682213255466554071841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P00AtanP0 * (q11EdgeS005G034082P00AtanDown ^ 2)) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5682213255466554071841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5682213255466554071841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P00AtanP0 * (q11EdgeS005G034082P00AtanDown ^ 2)) = q11EdgeS005G034082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P00AtanDown ^ 2) 0 q11EdgeS005G034082P00AtanP0 q11EdgeS005G034082P00AtanP1 q11EdgeS005G034082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0299dfc7dba34f72 : q11EdgeS005G034082P00AtanP2 = N3.frac (32287547480599814487595977606861416989129281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G034082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P00AtanP2_exact : (q11EdgeS005G034082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G034082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G034082P00AtanP2 = N3.frac (32287547480599814487595977606861416989129281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0299dfc7dba34f72
  have hBridge2 : q11EdgeS005G034082P00AtanP1 = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cbfa0498b70489b3
  have hBridge3 : q11EdgeS005G034082P00AtanDown = N3.frac (75380456721) (1099511627776) := by simp only [q11EdgeS005G034082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75380456721 : Int) * (75380456721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5682213255466554071841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P00AtanDown ^ 2) = (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) := pow_two q11EdgeS005G034082P00AtanDown
  have hBridge10 : (q11EdgeS005G034082P00AtanDown ^ 2) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5682213255466554071841 : Int) * (5682213255466554071841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (32287547480599814487595977606861416989129281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P00AtanP1 * (q11EdgeS005G034082P00AtanDown ^ 2)) = N3.frac (32287547480599814487595977606861416989129281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32287547480599814487595977606861416989129281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (32287547480599814487595977606861416989129281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P00AtanP1 * (q11EdgeS005G034082P00AtanDown ^ 2)) = q11EdgeS005G034082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P00AtanDown ^ 2) 1 q11EdgeS005G034082P00AtanP1 q11EdgeS005G034082P00AtanP2 q11EdgeS005G034082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7bd98719dc84c4fb : q11EdgeS005G034082P00AtanP3 = N3.frac (183464730280770007978792361444608248903486840203296935483710676321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G034082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P00AtanP3_exact : (q11EdgeS005G034082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G034082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G034082P00AtanP3 = N3.frac (183464730280770007978792361444608248903486840203296935483710676321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7bd98719dc84c4fb
  have hBridge2 : q11EdgeS005G034082P00AtanP2 = N3.frac (32287547480599814487595977606861416989129281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0299dfc7dba34f72
  have hBridge3 : q11EdgeS005G034082P00AtanDown = N3.frac (75380456721) (1099511627776) := by simp only [q11EdgeS005G034082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75380456721 : Int) * (75380456721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5682213255466554071841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P00AtanDown ^ 2) = (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) := pow_two q11EdgeS005G034082P00AtanDown
  have hBridge10 : (q11EdgeS005G034082P00AtanDown ^ 2) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32287547480599814487595977606861416989129281 : Int) * (5682213255466554071841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (183464730280770007978792361444608248903486840203296935483710676321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P00AtanP2 * (q11EdgeS005G034082P00AtanDown ^ 2)) = N3.frac (183464730280770007978792361444608248903486840203296935483710676321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (183464730280770007978792361444608248903486840203296935483710676321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (183464730280770007978792361444608248903486840203296935483710676321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P00AtanP2 * (q11EdgeS005G034082P00AtanDown ^ 2)) = q11EdgeS005G034082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P00AtanDown ^ 2) 2 q11EdgeS005G034082P00AtanP2 q11EdgeS005G034082P00AtanP3 q11EdgeS005G034082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_69c237485f9b7576 : q11EdgeS005G034082P00AtanP4 = N3.frac (1042485722311987427895253773496639574807581934622259350226027727058923127820526531576961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G034082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P00AtanP4_exact : (q11EdgeS005G034082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G034082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G034082P00AtanP4 = N3.frac (1042485722311987427895253773496639574807581934622259350226027727058923127820526531576961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_69c237485f9b7576
  have hBridge2 : q11EdgeS005G034082P00AtanP3 = N3.frac (183464730280770007978792361444608248903486840203296935483710676321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7bd98719dc84c4fb
  have hBridge3 : q11EdgeS005G034082P00AtanDown = N3.frac (75380456721) (1099511627776) := by simp only [q11EdgeS005G034082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75380456721 : Int) * (75380456721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5682213255466554071841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P00AtanDown ^ 2) = (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) := pow_two q11EdgeS005G034082P00AtanDown
  have hBridge10 : (q11EdgeS005G034082P00AtanDown ^ 2) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (183464730280770007978792361444608248903486840203296935483710676321 : Int) * (5682213255466554071841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1042485722311987427895253773496639574807581934622259350226027727058923127820526531576961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P00AtanP3 * (q11EdgeS005G034082P00AtanDown ^ 2)) = N3.frac (1042485722311987427895253773496639574807581934622259350226027727058923127820526531576961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1042485722311987427895253773496639574807581934622259350226027727058923127820526531576961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1042485722311987427895253773496639574807581934622259350226027727058923127820526531576961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P00AtanP3 * (q11EdgeS005G034082P00AtanDown ^ 2)) = q11EdgeS005G034082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P00AtanDown ^ 2) 3 q11EdgeS005G034082P00AtanP3 q11EdgeS005G034082P00AtanP4 q11EdgeS005G034082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_89b79ea4932f0c77 : q11EdgeS005G034082P00AtanP5 = N3.frac (5923626189955800166760531502401104126392083665366005773579269350774823282686161879423058207985859017414455201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G034082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P00AtanP5_exact : (q11EdgeS005G034082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G034082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G034082P00AtanP5 = N3.frac (5923626189955800166760531502401104126392083665366005773579269350774823282686161879423058207985859017414455201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_89b79ea4932f0c77
  have hBridge2 : q11EdgeS005G034082P00AtanP4 = N3.frac (1042485722311987427895253773496639574807581934622259350226027727058923127820526531576961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_69c237485f9b7576
  have hBridge3 : q11EdgeS005G034082P00AtanDown = N3.frac (75380456721) (1099511627776) := by simp only [q11EdgeS005G034082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75380456721 : Int) * (75380456721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5682213255466554071841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P00AtanDown ^ 2) = (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) := pow_two q11EdgeS005G034082P00AtanDown
  have hBridge10 : (q11EdgeS005G034082P00AtanDown ^ 2) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1042485722311987427895253773496639574807581934622259350226027727058923127820526531576961 : Int) * (5682213255466554071841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5923626189955800166760531502401104126392083665366005773579269350774823282686161879423058207985859017414455201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P00AtanP4 * (q11EdgeS005G034082P00AtanDown ^ 2)) = N3.frac (5923626189955800166760531502401104126392083665366005773579269350774823282686161879423058207985859017414455201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5923626189955800166760531502401104126392083665366005773579269350774823282686161879423058207985859017414455201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5923626189955800166760531502401104126392083665366005773579269350774823282686161879423058207985859017414455201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P00AtanP4 * (q11EdgeS005G034082P00AtanDown ^ 2)) = q11EdgeS005G034082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P00AtanDown ^ 2) 4 q11EdgeS005G034082P00AtanP4 q11EdgeS005G034082P00AtanP5 q11EdgeS005G034082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_41e466d98d9a4fd1 : q11EdgeS005G034082P00AtanP6 = N3.frac (33659307256995687490685770017406050988434881528994156179583507159433668589551607367177852123002696040114252359648770656919230095041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G034082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P00AtanP6_exact : (q11EdgeS005G034082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G034082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G034082P00AtanP6 = N3.frac (33659307256995687490685770017406050988434881528994156179583507159433668589551607367177852123002696040114252359648770656919230095041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_41e466d98d9a4fd1
  have hBridge2 : q11EdgeS005G034082P00AtanP5 = N3.frac (5923626189955800166760531502401104126392083665366005773579269350774823282686161879423058207985859017414455201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_89b79ea4932f0c77
  have hBridge3 : q11EdgeS005G034082P00AtanDown = N3.frac (75380456721) (1099511627776) := by simp only [q11EdgeS005G034082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75380456721 : Int) * (75380456721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5682213255466554071841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P00AtanDown ^ 2) = (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanDown) := pow_two q11EdgeS005G034082P00AtanDown
  have hBridge10 : (q11EdgeS005G034082P00AtanDown ^ 2) = N3.frac (5682213255466554071841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5923626189955800166760531502401104126392083665366005773579269350774823282686161879423058207985859017414455201 : Int) * (5682213255466554071841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (33659307256995687490685770017406050988434881528994156179583507159433668589551607367177852123002696040114252359648770656919230095041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P00AtanP5 * (q11EdgeS005G034082P00AtanDown ^ 2)) = N3.frac (33659307256995687490685770017406050988434881528994156179583507159433668589551607367177852123002696040114252359648770656919230095041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33659307256995687490685770017406050988434881528994156179583507159433668589551607367177852123002696040114252359648770656919230095041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (33659307256995687490685770017406050988434881528994156179583507159433668589551607367177852123002696040114252359648770656919230095041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P00AtanP5 * (q11EdgeS005G034082P00AtanDown ^ 2)) = q11EdgeS005G034082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P00AtanDown ^ 2) 5 q11EdgeS005G034082P00AtanP5 q11EdgeS005G034082P00AtanP6 q11EdgeS005G034082P00AtanP5_exact hBridge19
def q11EdgeS005G034082P00AtanSeries : QI := ⟨((1175930678846917022540721549830683509039736691882122921460347429406020037734753392515082673238960650660332433054945311991993565809495385922640530774295469620911 : Rat) / (5005 * 2 ^ 520)), ((1175930678862543327720597628448325342140280093122301932435226749807918467214812610622018128580742774607990368532477257758125722624825216902083164988942711783761 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G034082P00AtanShifted : QI := ⟨((1166413946719239706811395656481306851416960261667306578810568665726228392810199653622492607016147344377178630662634531348668383744173366414379602273835963309428900720149793151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1166413946720729947404071364752535516188258251320882494862537820297809952112250135696614776239764398192838596271067991182763655887974770587914046318866226548716369297134057089 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G034082P00AtanPositive : QI := ⟨((1407071939774880822592925149454730979026123172449331567124993549332480842797161159037674773504667529750125495506471241529484034718662128901764150567646545022781955117548833151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1407071939776371063193792517722219738827129169319218550055384850624285171734893577760457517553787281639380844520950276516849400789492752152999160797182886458185378334825510529 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G034082P00AtanValue : QI := ⟨((-472154593699 : Rat) / 549755813888), ((-236077296849 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_b5dead46878d0acb : q11EdgeS005G034082P00AtanSeries.lo = N3.frac (1175930678846917022540721549830683509039736691882122921460347429406020037734753392515082673238960650660332433054945311991993565809495385922640530774295469620911) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df646ffcda83d1c2 : q11EdgeS005G034082P00AtanSeries.hi = N3.frac (1175930678862543327720597628448325342140280093122301932435226749807918467214812610622018128580742774607990368532477257758125722624825216902083164988942711783761) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P00AtanSeries_exact : atser q11EdgeS005G034082P00AtanRatio = q11EdgeS005G034082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G034082P00AtanRatio q11EdgeS005G034082P00AtanDown q11EdgeS005G034082P00AtanUp q11EdgeS005G034082P00AtanH0 q11EdgeS005G034082P00AtanP6 q11EdgeS005G034082P00AtanSeries
    q11EdgeS005G034082P00AtanDown_exact q11EdgeS005G034082P00AtanUp_exact q11EdgeS005G034082P00AtanH0_exact q11EdgeS005G034082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P00AtanDown = N3.frac (75380456721) (1099511627776) := by simp only [q11EdgeS005G034082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082P00AtanUp = N3.frac (37690228361) (549755813888) := by simp only [q11EdgeS005G034082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082P00AtanH0 = N3.frac (992612982157041844882862869094203204717803306285003701132971093307649190146043983663060300364068796157263638083663017934077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8668881cdc5269f0
  have hBridge7 : q11EdgeS005G034082P00AtanP6 = N3.frac (33659307256995687490685770017406050988434881528994156179583507159433668589551607367177852123002696040114252359648770656919230095041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_41e466d98d9a4fd1
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (75380456721 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G034082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (75380456721 : Int) * (992612982157041844882862869094203204717803306285003701132971093307649190146043983663060300364068796157263638083663017934077 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (74823619942191638013578639818333473145209875147607428784578746165221302516054568179875748018006948432199182780352567500527938129581517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanH0) = N3.frac (74823619942191638013578639818333473145209875147607428784578746165221302516054568179875748018006948432199182780352567500527938129581517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (75380456721 : Int) * (33659307256995687490685770017406050988434881528994156179583507159433668589551607367177852123002696040114252359648770656919230095041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2537253953944804645375279777407636243217234858623106296557009265237083301984952051937534837867742697418150479891776283264754763371878817220561 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanP6) = N3.frac (2537253953944804645375279777407636243217234858623106296557009265237083301984952051937534837867742697418150479891776283264754763371878817220561) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2537253953944804645375279777407636243217234858623106296557009265237083301984952051937534837867742697418150479891776283264754763371878817220561 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2537253953944804645375279777407636243217234858623106296557009265237083301984952051937534837867742697418150479891776283264754763371878817220561 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanP6) / (13 : Rat)) = N3.frac (2537253953944804645375279777407636243217234858623106296557009265237083301984952051937534837867742697418150479891776283264754763371878817220561) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((74823619942191638013578639818333473145209875147607428784578746165221302516054568179875748018006948432199182780352567500527938129581517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2537253953944804645375279777407636243217234858623106296557009265237083301984952051937534837867742697418150479891776283264754763371878817220561 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1175930678846917022540721549830683509039736691882122921460347429406020037734753392515082673238960650660332433054945311991993565809495385922640530774295469620911 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanH0) - ((q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanP6) / (13 : Rat))) = N3.frac (1175930678846917022540721549830683509039736691882122921460347429406020037734753392515082673238960650660332433054945311991993565809495385922640530774295469620911) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((74823619942191638013578639818333473145209875147607428784578746165221302516054568179875748018006948432199182780352567500527938129581517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2537253953944804645375279777407636243217234858623106296557009265237083301984952051937534837867742697418150479891776283264754763371878817220561 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1175930678846918976226266087330260448005165295762030198731188569197868386631887625069225201652040642562157591216822323967863082477233499783808327120984729452881 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanH0) + ((q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanP6) / (13 : Rat))) = N3.frac (1175930678846918976226266087330260448005165295762030198731188569197868386631887625069225201652040642562157591216822323967863082477233499783808327120984729452881) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((37690228361 : Int) * 1099511627776 - (75380456721 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G034082P00AtanUp - q11EdgeS005G034082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1175930678846918976226266087330260448005165295762030198731188569197868386631887625069225201652040642562157591216822323967863082477233499783808327120984729452881 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1175930678862543327720597628448325342140280093122301932435226749807918467214812610622018128580742774607990368532477257758125722624825216902083164988942711783761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanH0) + ((q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G034082P00AtanUp - q11EdgeS005G034082P00AtanDown)) = N3.frac (1175930678862543327720597628448325342140280093122301932435226749807918467214812610622018128580742774607990368532477257758125722624825216902083164988942711783761) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G034082P00AtanSeries.lo = N3.frac (1175930678846917022540721549830683509039736691882122921460347429406020037734753392515082673238960650660332433054945311991993565809495385922640530774295469620911) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5dead46878d0acb
  have hBridge52 : q11EdgeS005G034082P00AtanSeries.hi = N3.frac (1175930678862543327720597628448325342140280093122301932435226749807918467214812610622018128580742774607990368532477257758125722624825216902083164988942711783761) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df646ffcda83d1c2
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1175930678846917022540721549830683509039736691882122921460347429406020037734753392515082673238960650660332433054945311991993565809495385922640530774295469620911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1175930678846917022540721549830683509039736691882122921460347429406020037734753392515082673238960650660332433054945311991993565809495385922640530774295469620911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanH0) - ((q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanP6) / (13 : Rat))) = q11EdgeS005G034082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1175930678862543327720597628448325342140280093122301932435226749807918467214812610622018128580742774607990368532477257758125722624825216902083164988942711783761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1175930678862543327720597628448325342140280093122301932435226749807918467214812610622018128580742774607990368532477257758125722624825216902083164988942711783761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanH0) + ((q11EdgeS005G034082P00AtanDown * q11EdgeS005G034082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G034082P00AtanUp - q11EdgeS005G034082P00AtanDown)) = q11EdgeS005G034082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_99427f8233c24f22 : q11EdgeS005G034082P00AtanShifted.lo = N3.frac (1166413946719239706811395656481306851416960261667306578810568665726228392810199653622492607016147344377178630662634531348668383744173366414379602273835963309428900720149793151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b50120c1ccfd1d1 : q11EdgeS005G034082P00AtanShifted.hi = N3.frac (1166413946720729947404071364752535516188258251320882494862537820297809952112250135696614776239764398192838596271067991182763655887974770587914046318866226548716369297134057089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P00AtanShifted_exact : atanS q11EdgeS005G034082P00AtanReduced = q11EdgeS005G034082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G034082P00AtanReduced q11EdgeS005G034082P00AtanRatio q11EdgeS005G034082P00AtanIndex q11EdgeS005G034082P00AtanSeries q11EdgeS005G034082P00AtanShifted
    q11EdgeS005G034082P00AtanIndex_exact q11EdgeS005G034082P00AtanRatio_exact q11EdgeS005G034082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082P00AtanSeries.lo = N3.frac (1175930678846917022540721549830683509039736691882122921460347429406020037734753392515082673238960650660332433054945311991993565809495385922640530774295469620911) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5dead46878d0acb
  have hBridge9 : q11EdgeS005G034082P00AtanSeries.hi = N3.frac (1175930678862543327720597628448325342140280093122301932435226749807918467214812610622018128580742774607990368532477257758125722624825216902083164988942711783761) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df646ffcda83d1c2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1175930678846917022540721549830683509039736691882122921460347429406020037734753392515082673238960650660332433054945311991993565809495385922640530774295469620911 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1166413946719239706811395656481306851416960261667306578810568665726228392810199653622492607016147344377178630662634531348668383744173366414379602273835963309428900720149793151 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G034082P00AtanSeries.lo) = N3.frac (1166413946719239706811395656481306851416960261667306578810568665726228392810199653622492607016147344377178630662634531348668383744173366414379602273835963309428900720149793151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1175930678862543327720597628448325342140280093122301932435226749807918467214812610622018128580742774607990368532477257758125722624825216902083164988942711783761 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1166413946720729947404071364752535516188258251320882494862537820297809952112250135696614776239764398192838596271067991182763655887974770587914046318866226548716369297134057089 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G034082P00AtanSeries.hi) = N3.frac (1166413946720729947404071364752535516188258251320882494862537820297809952112250135696614776239764398192838596271067991182763655887974770587914046318866226548716369297134057089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G034082P00AtanShifted.lo = N3.frac (1166413946719239706811395656481306851416960261667306578810568665726228392810199653622492607016147344377178630662634531348668383744173366414379602273835963309428900720149793151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99427f8233c24f22
  have hBridge21 : q11EdgeS005G034082P00AtanShifted.hi = N3.frac (1166413946720729947404071364752535516188258251320882494862537820297809952112250135696614776239764398192838596271067991182763655887974770587914046318866226548716369297134057089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b50120c1ccfd1d1
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1166413946719239706811395656481306851416960261667306578810568665726228392810199653622492607016147344377178630662634531348668383744173366414379602273835963309428900720149793151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1166413946719239706811395656481306851416960261667306578810568665726228392810199653622492607016147344377178630662634531348668383744173366414379602273835963309428900720149793151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G034082P00AtanSeries.lo) = q11EdgeS005G034082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1166413946720729947404071364752535516188258251320882494862537820297809952112250135696614776239764398192838596271067991182763655887974770587914046318866226548716369297134057089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1166413946720729947404071364752535516188258251320882494862537820297809952112250135696614776239764398192838596271067991182763655887974770587914046318866226548716369297134057089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G034082P00AtanSeries.hi) = q11EdgeS005G034082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G034082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ba257cbd0c3635db : q11EdgeS005G034082P00AtanPositive.lo = N3.frac (1407071939774880822592925149454730979026123172449331567124993549332480842797161159037674773504667529750125495506471241529484034718662128901764150567646545022781955117548833151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2b976614534f342 : q11EdgeS005G034082P00AtanPositive.hi = N3.frac (1407071939776371063193792517722219738827129169319218550055384850624285171734893577760457517553787281639380844520950276516849400789492752152999160797182886458185378334825510529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P00AtanPositive_exact : atanP q11EdgeS005G034082P00AtanMagnitude = q11EdgeS005G034082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G034082P00AtanMagnitude q11EdgeS005G034082P00AtanReduced q11EdgeS005G034082P00AtanShifted q11EdgeS005G034082P00AtanPositive
    q11EdgeS005G034082P00AtanReduced_exact q11EdgeS005G034082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P00AtanMagnitude = N3.frac (97696440942395080306881) (84305063489450000000000) := by simp only [q11EdgeS005G034082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 84305063489450000000000 < (97696440942395080306881 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G034082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G034082P00AtanShifted.lo = N3.frac (1166413946719239706811395656481306851416960261667306578810568665726228392810199653622492607016147344377178630662634531348668383744173366414379602273835963309428900720149793151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99427f8233c24f22
  have hBridge24 : q11EdgeS005G034082P00AtanShifted.hi = N3.frac (1166413946720729947404071364752535516188258251320882494862537820297809952112250135696614776239764398192838596271067991182763655887974770587914046318866226548716369297134057089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b50120c1ccfd1d1
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1166413946720729947404071364752535516188258251320882494862537820297809952112250135696614776239764398192838596271067991182763655887974770587914046318866226548716369297134057089 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1407071939774880822592925149454730979026123172449331567124993549332480842797161159037674773504667529750125495506471241529484034718662128901764150567646545022781955117548833151 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082P00AtanShifted.hi) = N3.frac (1407071939774880822592925149454730979026123172449331567124993549332480842797161159037674773504667529750125495506471241529484034718662128901764150567646545022781955117548833151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1166413946719239706811395656481306851416960261667306578810568665726228392810199653622492607016147344377178630662634531348668383744173366414379602273835963309428900720149793151 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1407071939776371063193792517722219738827129169319218550055384850624285171734893577760457517553787281639380844520950276516849400789492752152999160797182886458185378334825510529 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082P00AtanShifted.lo) = N3.frac (1407071939776371063193792517722219738827129169319218550055384850624285171734893577760457517553787281639380844520950276516849400789492752152999160797182886458185378334825510529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G034082P00AtanPositive.lo = N3.frac (1407071939774880822592925149454730979026123172449331567124993549332480842797161159037674773504667529750125495506471241529484034718662128901764150567646545022781955117548833151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba257cbd0c3635db
  have hBridge46 : q11EdgeS005G034082P00AtanPositive.hi = N3.frac (1407071939776371063193792517722219738827129169319218550055384850624285171734893577760457517553787281639380844520950276516849400789492752152999160797182886458185378334825510529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2b976614534f342
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1407071939774880822592925149454730979026123172449331567124993549332480842797161159037674773504667529750125495506471241529484034718662128901764150567646545022781955117548833151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1407071939774880822592925149454730979026123172449331567124993549332480842797161159037674773504667529750125495506471241529484034718662128901764150567646545022781955117548833151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082P00AtanShifted.hi) = q11EdgeS005G034082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1407071939776371063193792517722219738827129169319218550055384850624285171734893577760457517553787281639380844520950276516849400789492752152999160797182886458185378334825510529 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1407071939776371063193792517722219738827129169319218550055384850624285171734893577760457517553787281639380844520950276516849400789492752152999160797182886458185378334825510529 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082P00AtanShifted.lo) = q11EdgeS005G034082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G034082P00AtanValue_exact : atanI q11EdgeS005G034082P00AtanArgument = q11EdgeS005G034082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G034082P00AtanArgument q11EdgeS005G034082P00AtanMagnitude q11EdgeS005G034082P00AtanPositive q11EdgeS005G034082P00AtanValue
    q11EdgeS005G034082P00AtanMagnitude_exact q11EdgeS005G034082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P00AtanArgument = N3.frac (-97696440942395080306881) (84305063489450000000000) := by simp only [q11EdgeS005G034082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-97696440942395080306881 : Int) * 1 < (0 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G034082P00AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082P00AtanPositive.lo = N3.frac (1407071939774880822592925149454730979026123172449331567124993549332480842797161159037674773504667529750125495506471241529484034718662128901764150567646545022781955117548833151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba257cbd0c3635db
  have hBridge10 : q11EdgeS005G034082P00AtanPositive.hi = N3.frac (1407071939776371063193792517722219738827129169319218550055384850624285171734893577760457517553787281639380844520950276516849400789492752152999160797182886458185378334825510529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2b976614534f342
  have hBridge11 : (-q11EdgeS005G034082P00AtanPositive.hi) = N3.frac (-1407071939776371063193792517722219738827129169319218550055384850624285171734893577760457517553787281639380844520950276516849400789492752152999160797182886458185378334825510529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1407071939776371063193792517722219738827129169319218550055384850624285171734893577760457517553787281639380844520950276516849400789492752152999160797182886458185378334825510529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-944309187398 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-1407071939776371063193792517722219738827129169319218550055384850624285171734893577760457517553787281639380844520950276516849400789492752152999160797182886458185378334825510529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 363222197174820230157562189675583928874183909860888392678168747353149325150223149369363038642549545595705625789743057985012436122325343038743641321173131913598569328983146496 rfl
  have hInt14 : (-1407071939776371063193792517722219738827129169319218550055384850624285171734893577760457517553787281639380844520950276516849400789492752152999160797182886458185378334825510529 : Int) * 1099511627776 < ((-944309187398 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1275109802077198775784039253586629446810245434183665534458218582378965639950316465349713642566565485058313159616100757555100800778890296184447286737309556086401430671016853503 rfl
  have hBridge15 : (rdn (-q11EdgeS005G034082P00AtanPositive.hi)) = N3.frac (-944309187398) 1099511627776 := root129_rdn_cert (-944309187398 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G034082P00AtanPositive.lo) = N3.frac (-1407071939774880822592925149454730979026123172449331567124993549332480842797161159037674773504667529750125495506471241529484034718662128901764150567646545022781955117548833151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1407071939774880822592925149454730979026123172449331567124993549332480842797161159037674773504667529750125495506471241529484034718662128901764150567646545022781955117548833151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-944309187396 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-1407071939774880822592925149454730979026123172449331567124993549332480842797161159037674773504667529750125495506471241529484034718662128901764150567646545022781955117548833151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 363427066760365625483776015000948013936752044764400649524410696030547016262157340501922057141834594366527991967648484629999082575109203613066878650824660784109038974558797823 rfl
  have hInt19 : (-1407071939774880822592925149454730979026123172449331567124993549332480842797161159037674773504667529750125495506471241529484034718662128901764150567646545022781955117548833151 : Int) * 1099511627776 ≤ (-944309187396 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1274904932491653380457825428261265361747677299280153277611976633701567948838382274217154624067280436287490793438195330910114154326106435610124049407658027215890961025441202176 rfl
  have hBridge20 : (rup (-q11EdgeS005G034082P00AtanPositive.lo)) = N3.frac (-944309187396) 1099511627776 := root129_rup_cert (-944309187396 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G034082P00AtanValue.lo = N3.frac (-472154593699) (549755813888) := by simp only [q11EdgeS005G034082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G034082P00AtanValue.hi = N3.frac (-236077296849) (274877906944) := by simp only [q11EdgeS005G034082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-944309187398 : Int) * 549755813888 = (-472154593699 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G034082P00AtanPositive.hi)) = q11EdgeS005G034082P00AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-944309187396 : Int) * 274877906944 = (-236077296849 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G034082P00AtanPositive.lo)) = q11EdgeS005G034082P00AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G034082P00 : EV := ⟨⟨((396644043577 : Rat) / 1099511627776), ((396644043579 : Rat) / 1099511627776)⟩, ⟨((-1672311784931 : Rat) / 2199023255552), ((-1672311784929 : Rat) / 2199023255552)⟩, ⟨((-472154593699 : Rat) / 549755813888), ((-236077296849 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G034082P00AtU_exact : edge q11EdgeS005G034082P00U q11EdgeS005G034082Y = q11EdgeS005G034082P00 := by
  refine q11Edge082_exact q11EdgeS005G034082P00U q11EdgeS005G034082Y q11EdgeS005G034082P00LogArgument q11EdgeS005G034082P00AtanArgument q11EdgeS005G034082P00LogValue q11EdgeS005G034082P00AtanValue q11EdgeS005G034082P00
    q11EdgeS005G034082P00LogArgument_exact q11EdgeS005G034082P00AtanArgument_exact q11EdgeS005G034082P00LogValue_exact q11EdgeS005G034082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P00U = N3.frac (-97696440942395080306881) (276060572069952724405000) := by simp only [q11EdgeS005G034082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-97696440942395080306881 : Int) * 1 < (0 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G034082P00U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (55212114413990544881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 55212114413990544881 ≤ (16861012697890000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G034082P00LogValue.lo = N3.frac (-1672311784931) (1099511627776) := by simp only [q11EdgeS005G034082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G034082P00LogValue.hi = N3.frac (-1672311784929) (1099511627776) := by simp only [q11EdgeS005G034082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1672311784931 : Int) * (2199023255552 : Int) = (-1672311784931 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P00LogValue.lo) = N3.frac (-1672311784931) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1672311784929 : Int) * (2199023255552 : Int) = (-1672311784929 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P00LogValue.hi) = N3.frac (-1672311784929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G034082P00AtanValue.lo = N3.frac (-472154593699) (549755813888) := by simp only [q11EdgeS005G034082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G034082P00AtanValue.hi = N3.frac (-236077296849) (274877906944) := by simp only [q11EdgeS005G034082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1672311784929 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3871335040481 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P00LogValue.hi) - (1 : Rat)) = N3.frac (-3871335040481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-97696440942395080306881 : Int) * (-3871335040481 : Int) * (607063617922814963499814942146560000 : Int) = (378215655150576684008934402037849761 : Int) * 276060572069952724405000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P00LogValue.hi) - (1 : Rat))) = N3.frac (378215655150576684008934402037849761) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (237134225751099595117115211776 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16861012697890000000 : Int) * (-472154593699 : Int) * (237134225751099595117115211776 : Int) = (-62195348435358849879649296875 : Int) * 55212114413990544881 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G034082Y * q11EdgeS005G034082P00AtanValue.lo) = N3.frac (-62195348435358849879649296875) (237134225751099595117115211776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (237134225751099595117115211776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((378215655150576684008934402037849761 : Int) * 237134225751099595117115211776 + (-62195348435358849879649296875 : Int) * 607063617922814963499814942146560000) * (607063617922814963499814942146560000 : Int) = (218995563156058028317032202037849761 : Int) * 607063617922814963499814942146560000 * 237134225751099595117115211776 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P00AtanValue.lo)) = N3.frac (218995563156058028317032202037849761) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1672311784931 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3871335040483 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P00LogValue.lo) - (1 : Rat)) = N3.frac (-3871335040483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-97696440942395080306881 : Int) * (-3871335040483 : Int) * (607063617922814963499814942146560000 : Int) = (378215655150772076890819192198463523 : Int) * 276060572069952724405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P00LogValue.lo) - (1 : Rat))) = N3.frac (378215655150772076890819192198463523) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (118567112875549797558557605888 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (16861012697890000000 : Int) * (-236077296849 : Int) * (118567112875549797558557605888 : Int) = (-31097674217613561608973515625 : Int) * 55212114413990544881 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G034082Y * q11EdgeS005G034082P00AtanValue.hi) = N3.frac (-31097674217613561608973515625) (118567112875549797558557605888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (118567112875549797558557605888 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((378215655150772076890819192198463523 : Int) * 118567112875549797558557605888 + (-31097674217613561608973515625 : Int) * 607063617922814963499814942146560000) * (607063617922814963499814942146560000 : Int) = (218995563156590641452874792198463523 : Int) * 607063617922814963499814942146560000 * 118567112875549797558557605888 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P00AtanValue.hi)) = N3.frac (218995563156590641452874792198463523) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (607063617922814963499814942146560000 : Nat) := by decide +kernel
  have hInt79 : (396644043577 : Int) * 607063617922814963499814942146560000 ≤ (218995563156058028317032202037849761 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (218995563156058028317032202037849761 : Int) * 1099511627776 < ((396644043577 : Int)+1) * 607063617922814963499814942146560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P00AtanValue.lo))) = N3.frac (396644043577) 1099511627776 := root129_rdn_cert (396644043577 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (607063617922814963499814942146560000 : Nat) := by decide +kernel
  have hInt83 : ((396644043579 : Int)-1) * 607063617922814963499814942146560000 < (218995563156590641452874792198463523 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (218995563156590641452874792198463523 : Int) * 1099511627776 ≤ (396644043579 : Int) * 607063617922814963499814942146560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P00AtanValue.hi))) = N3.frac (396644043579) 1099511627776 := root129_rup_cert (396644043579 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G034082P00.g.lo = N3.frac (396644043577) (1099511627776) := by simp only [q11EdgeS005G034082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (396644043577 : Int) * 1099511627776 = (396644043577 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P00AtanValue.lo))) = q11EdgeS005G034082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G034082P00.g.hi = N3.frac (396644043579) (1099511627776) := by simp only [q11EdgeS005G034082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (396644043579 : Int) * 1099511627776 = (396644043579 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P00AtanValue.hi))) = q11EdgeS005G034082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G034082P00.l.lo = N3.frac (-1672311784931) (2199023255552) := by simp only [q11EdgeS005G034082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1672311784931 : Int) * 2199023255552 = (-1672311784931 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P00LogValue.lo) = q11EdgeS005G034082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G034082P00.l.hi = N3.frac (-1672311784929) (2199023255552) := by simp only [q11EdgeS005G034082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1672311784929 : Int) * 2199023255552 = (-1672311784929 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P00LogValue.hi) = q11EdgeS005G034082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G034082P00.a.lo = N3.frac (-472154593699) (549755813888) := by simp only [q11EdgeS005G034082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-472154593699 : Int) * 549755813888 = (-472154593699 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G034082P00AtanValue.lo = q11EdgeS005G034082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G034082P00.a.hi = N3.frac (-236077296849) (274877906944) := by simp only [q11EdgeS005G034082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-236077296849 : Int) * 274877906944 = (-236077296849 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G034082P00AtanValue.hi = q11EdgeS005G034082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G034082P00_exact : edge (q11EdgeS005G034082X - pinnedEdge 0) q11EdgeS005G034082Y = q11EdgeS005G034082P00 := by
  rw [q11EdgeS005G034082P00U_exact]
  exact q11EdgeS005G034082P00AtU_exact

end Li2Lean.P0.Q11Data
end
