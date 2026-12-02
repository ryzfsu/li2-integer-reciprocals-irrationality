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

def q11EdgeS005G034082F00U : Rat := ((109348988110069462996869 : Rat) / 276060572069952724405000)
def q11EdgeS005G034082F00LogArgument : Rat := ((19064544930656308199198733821563114022703803161 : Rat) / 76209439451589562229298702971681882604025000000)
def q11EdgeS005G034082F00AtanArgument : Rat := ((109348988110069462996869 : Rat) / 84305063489450000000000)
theorem q11EdgeS005G034082F00U_exact : q11EdgeS005G034082X + frequencyEdge 0 = q11EdgeS005G034082F00U := by
  have hBridge1 : q11EdgeS005G034082X = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-28681297924906899205631 : Int) * 2 + (1 : Int) * 276060572069952724405000) * (276060572069952724405000 : Int) = (109348988110069462996869 : Int) * 276060572069952724405000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082X + frequencyEdge 0) = N3.frac (109348988110069462996869) (276060572069952724405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G034082F00U = N3.frac (109348988110069462996869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (109348988110069462996869 : Int) * 276060572069952724405000 = (109348988110069462996869 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G034082X + frequencyEdge 0) = q11EdgeS005G034082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G034082F00LogArgument_exact : q11EdgeS005G034082F00U ^ 2 + q11EdgeS005G034082Y ^ 2 = q11EdgeS005G034082F00LogArgument := by
  have hBridge1 : q11EdgeS005G034082F00U = N3.frac (109348988110069462996869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (109348988110069462996869 : Int) * (109348988110069462996869 : Int) * (76209439451589562229298702971681882604025000000 : Int) = (11957201200696112788937431321563114022703803161 : Int) * 276060572069952724405000 * 276060572069952724405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F00U * q11EdgeS005G034082F00U) = N3.frac (11957201200696112788937431321563114022703803161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F00U ^ 2) = (q11EdgeS005G034082F00U * q11EdgeS005G034082F00U) := pow_two q11EdgeS005G034082F00U
  have hBridge8 : (q11EdgeS005G034082F00U ^ 2) = N3.frac (11957201200696112788937431321563114022703803161) (76209439451589562229298702971681882604025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((11957201200696112788937431321563114022703803161 : Int) * 3048377578063582489171948118867275304161 + (284293749198407816410452100000000000000 : Int) * 76209439451589562229298702971681882604025000000) * (76209439451589562229298702971681882604025000000 : Int) = (19064544930656308199198733821563114022703803161 : Int) * 76209439451589562229298702971681882604025000000 * 3048377578063582489171948118867275304161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G034082F00U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = N3.frac (19064544930656308199198733821563114022703803161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082F00LogArgument = N3.frac (19064544930656308199198733821563114022703803161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19064544930656308199198733821563114022703803161 : Int) * 76209439451589562229298702971681882604025000000 = (19064544930656308199198733821563114022703803161 : Int) * 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G034082F00U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = q11EdgeS005G034082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G034082F00AtanArgument_exact : q11EdgeS005G034082F00U / q11EdgeS005G034082Y = q11EdgeS005G034082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G034082F00U = N3.frac (109348988110069462996869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16861012697890000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (109348988110069462996869 : Int) * 55212114413990544881 * (84305063489450000000000 : Int) = (109348988110069462996869 : Int) * 276060572069952724405000 * (16861012697890000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F00U / q11EdgeS005G034082Y) = N3.frac (109348988110069462996869) (84305063489450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G034082F00AtanArgument = N3.frac (109348988110069462996869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (109348988110069462996869 : Int) * 84305063489450000000000 = (109348988110069462996869 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082F00U / q11EdgeS005G034082Y) = q11EdgeS005G034082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G034082F00LogK : Int := -2
def q11EdgeS005G034082F00LogDown : Rat := ((550107413999 : Rat) / 549755813888)
def q11EdgeS005G034082F00LogUp : Rat := ((1100214827999 : Rat) / 1099511627776)
def q11EdgeS005G034082F00LogY : Rat := ((351600111 : Rat) / 1099863227887)
theorem q11EdgeS005G034082F00LogK_exact : logRed q11EdgeS005G034082F00LogArgument = q11EdgeS005G034082F00LogK := by
  have hBridge1 : q11EdgeS005G034082F00LogArgument = N3.frac (19064544930656308199198733821563114022703803161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (76209439451589562229298702971681882604025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (36653200849627748073868002039408560377158446441 : Int) * 19064544930656308199198733821563114022703803161 + (-9169160664066834593512997139177420379752053641 : Int) * 76209439451589562229298702971681882604025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G034082F00LogArgument.num = (19064544930656308199198733821563114022703803161 : Int) ∧ q11EdgeS005G034082F00LogArgument.den = (76209439451589562229298702971681882604025000000 : Nat) := N3.canonical hInt2 (36653200849627748073868002039408560377158446441) (-9169160664066834593512997139177420379752053641) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 153 ≤ 19064544930656308199198733821563114022703803161 := by decide +kernel
  have hInt6 : (19064544930656308199198733821563114022703803161 : Nat) < 2 ^ (153 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 19064544930656308199198733821563114022703803161 = 153 := N3.log2 hInt5 hInt6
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
  have hInt22 : (19064544930656308199198733821563114022703803161 : Int) * 4 * (19052359862897390557324675742920470651006250000 : Int) = (19064544930656308199198733821563114022703803161 : Int) * 76209439451589562229298702971681882604025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G034082F00LogArgument / pow2z (-2 : Int)) = N3.frac (19064544930656308199198733821563114022703803161) (19052359862897390557324675742920470651006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt42 : (19064544930656308199198733821563114022703803161 : Int) * 3 ≤ (4 : Int) * 19052359862897390557324675742920470651006250000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G034082F00LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (19052359862897390557324675742920470651006250000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 19052359862897390557324675742920470651006250000 ≤ (19064544930656308199198733821563114022703803161 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G034082F00LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (153 : Int) - 155 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G034082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G034082F00LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19064544930656308199198733821563114022703803161 : Int) - (Nat.log2 76209439451589562229298702971681882604025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G034082F00LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS005G034082F00LogDown_exact : rdn (q11EdgeS005G034082F00LogArgument / pow2z q11EdgeS005G034082F00LogK) = q11EdgeS005G034082F00LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G034082F00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G034082F00LogK]
  have hBridge9 : pow2z q11EdgeS005G034082F00LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G034082F00LogArgument = N3.frac (19064544930656308199198733821563114022703803161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (19064544930656308199198733821563114022703803161 : Int) * 4 * (19052359862897390557324675742920470651006250000 : Int) = (19064544930656308199198733821563114022703803161 : Int) * 76209439451589562229298702971681882604025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082F00LogArgument / pow2z q11EdgeS005G034082F00LogK) = N3.frac (19064544930656308199198733821563114022703803161) (19052359862897390557324675742920470651006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (19052359862897390557324675742920470651006250000 : Nat) := by decide +kernel
  have hInt18 : (1100214827998 : Int) * 19052359862897390557324675742920470651006250000 ≤ (19064544930656308199198733821563114022703803161 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (19064544930656308199198733821563114022703803161 : Int) * 1099511627776 < ((1100214827998 : Int)+1) * 19052359862897390557324675742920470651006250000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G034082F00LogArgument / pow2z q11EdgeS005G034082F00LogK)) = N3.frac (1100214827998) 1099511627776 := root129_rdn_cert (1100214827998 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G034082F00LogDown = N3.frac (550107413999) (549755813888) := by simp only [q11EdgeS005G034082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1100214827998 : Int) * 549755813888 = (550107413999 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G034082F00LogArgument / pow2z q11EdgeS005G034082F00LogK)) = q11EdgeS005G034082F00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G034082F00LogUp_exact : rup (q11EdgeS005G034082F00LogArgument / pow2z q11EdgeS005G034082F00LogK) = q11EdgeS005G034082F00LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G034082F00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G034082F00LogK]
  have hBridge16 : pow2z q11EdgeS005G034082F00LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G034082F00LogArgument = N3.frac (19064544930656308199198733821563114022703803161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19064544930656308199198733821563114022703803161 : Int) * 4 * (19052359862897390557324675742920470651006250000 : Int) = (19064544930656308199198733821563114022703803161 : Int) * 76209439451589562229298702971681882604025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G034082F00LogArgument / pow2z q11EdgeS005G034082F00LogK) = N3.frac (19064544930656308199198733821563114022703803161) (19052359862897390557324675742920470651006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (19052359862897390557324675742920470651006250000 : Nat) := by decide +kernel
  have hInt25 : ((1100214827999 : Int)-1) * 19052359862897390557324675742920470651006250000 < (19064544930656308199198733821563114022703803161 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (19064544930656308199198733821563114022703803161 : Int) * 1099511627776 ≤ (1100214827999 : Int) * 19052359862897390557324675742920470651006250000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G034082F00LogArgument / pow2z q11EdgeS005G034082F00LogK)) = N3.frac (1100214827999) 1099511627776 := root129_rup_cert (1100214827999 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G034082F00LogUp = N3.frac (1100214827999) (1099511627776) := by simp only [q11EdgeS005G034082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1100214827999 : Int) * 1099511627776 = (1100214827999 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G034082F00LogArgument / pow2z q11EdgeS005G034082F00LogK)) = q11EdgeS005G034082F00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G034082F00LogY_exact : logCoordinate q11EdgeS005G034082F00LogDown = q11EdgeS005G034082F00LogY := by
  have hBridge1 : q11EdgeS005G034082F00LogDown = N3.frac (550107413999) (549755813888) := by simp only [q11EdgeS005G034082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((550107413999 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (351600111 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082F00LogDown - (1 : Rat)) = N3.frac (351600111) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((550107413999 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1099863227887 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082F00LogDown + (1 : Rat)) = N3.frac (1099863227887) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (351600111 : Int) * 549755813888 * (1099863227887 : Int) = (351600111 : Int) * 549755813888 * (1099863227887 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G034082F00LogDown - (1 : Rat)) / (q11EdgeS005G034082F00LogDown + (1 : Rat))) = N3.frac (351600111) (1099863227887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G034082F00LogDown = ((q11EdgeS005G034082F00LogDown - (1 : Rat)) / (q11EdgeS005G034082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G034082F00LogDown = N3.frac (351600111) (1099863227887) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G034082F00LogY = N3.frac (351600111) (1099863227887) := by simp only [q11EdgeS005G034082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (351600111 : Int) * 1099863227887 = (351600111 : Int) * 1099863227887 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G034082F00LogDown = q11EdgeS005G034082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G034082F00LogH0 : Rat := ((997349944873321954864052100146079446050967069726739447866928509631311353242686912024810805103290670394444418674548059358348 : Rat) / 997349910899299664231775442864631220473078013845965802117733610830186715343347272742915366335940225534557301674828201816865)
def q11EdgeS005G034082F00LogH1 : Rat := ((824461186683109078133857659442545119496575042692579695950768818109040600926334573574820248577518369 : Rat) / 2473383408392010575961003502360284732795493070424145521850551409283880874363663282478266714199050755)
def q11EdgeS005G034082F00LogH2 : Rat := ((136308472518787740351159510449946327377322423230400596008413055418022275168 : Rat) / 681542312844811619594842208931818554945069906811396318147875277423397514465)
def q11EdgeS005G034082F00LogH3 : Rat := ((16097092851211283454935122014964562538369663620855 : Rat) / 112679641002322690913589363874982191183411919718797)
def q11EdgeS005G034082F00LogH4 : Rat := ((13306691433241862336243348 : Rat) / 119760212885743078553992131)
def q11EdgeS005G034082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082F00LogP1 : Rat := ((123622638055212321 : Rat) / 1209699120058010894484769)
def q11EdgeS005G034082F00LogP2 : Rat := ((15282556639730029547293996390207041 : Rat) / 1463371961069125856020641089285483002381972983361)
def q11EdgeS005G034082F00LogP3 : Rat := ((1889269968031627283347885340024552584663110404152161 : Rat) / 1770239773622887323622966776446281960896285472237393034150325395904928609)
def q11EdgeS005G034082F00LogP4 : Rat := ((233556537446556412130861001175923575350401794632335624713206845975681 : Rat) / 2141457496443299199966236798580333101987439887813113005931213341371325432349492019461702782856321)
def q11EdgeS005G034082F00LogP5 : Rat := ((28872875294184286200580031147866166074514914126097641392641215230574478385884857565601 : Rat) / 2590519249089090036965650500947094079150851984015495589916191196961523935956746162968611341132312274115733251103449874849)
def q11EdgeS005G034082F00LogP6 : Rat := ((3569341012106225977198172823483678587003623480957082432553838268242789086677635171562890300389240969921 : Rat) / 3133748856116411358137785105775798395087286194241068615595789339179405597224562368893596314144472680076756450552578976741792939008346897386674881)
theorem q11EdgeS005G034082F00LogH6_exact : hsum (q11EdgeS005G034082F00LogY ^ 2) 6 0 = q11EdgeS005G034082F00LogH6 := by
  have hBridge1 : q11EdgeS005G034082F00LogY = N3.frac (351600111) (1099863227887) := by simp only [q11EdgeS005G034082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (351600111 : Int) * (351600111 : Int) * (1209699120058010894484769 : Int) = (123622638055212321 : Int) * 1099863227887 * 1099863227887 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) = N3.frac (123622638055212321) (1209699120058010894484769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F00LogY ^ 2) = (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) := pow_two q11EdgeS005G034082F00LogY
  have hBridge8 : (q11EdgeS005G034082F00LogY ^ 2) = N3.frac (123622638055212321) (1209699120058010894484769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G034082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G034082F00LogH5_exact : hsum (q11EdgeS005G034082F00LogY ^ 2) 5 1 = q11EdgeS005G034082F00LogH5 := by
  have hBridge1 : q11EdgeS005G034082F00LogY = N3.frac (351600111) (1099863227887) := by simp only [q11EdgeS005G034082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (351600111 : Int) * (351600111 : Int) * (1209699120058010894484769 : Int) = (123622638055212321 : Int) * 1099863227887 * 1099863227887 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) = N3.frac (123622638055212321) (1209699120058010894484769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F00LogY ^ 2) = (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) := pow_two q11EdgeS005G034082F00LogY
  have hBridge8 : (q11EdgeS005G034082F00LogY ^ 2) = N3.frac (123622638055212321) (1209699120058010894484769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123622638055212321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1209699120058010894484769 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F00LogY ^ 2) * q11EdgeS005G034082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082F00LogY ^ 2) * q11EdgeS005G034082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082F00LogY ^ 2) * q11EdgeS005G034082F00LogH6)) = q11EdgeS005G034082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F00LogY ^ 2) 5 0 q11EdgeS005G034082F00LogH6 q11EdgeS005G034082F00LogH5 q11EdgeS005G034082F00LogH6_exact hBridge32
theorem q11EdgeS005G034082F00LogH4_exact : hsum (q11EdgeS005G034082F00LogY ^ 2) 4 2 = q11EdgeS005G034082F00LogH4 := by
  have hBridge1 : q11EdgeS005G034082F00LogY = N3.frac (351600111) (1099863227887) := by simp only [q11EdgeS005G034082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (351600111 : Int) * (351600111 : Int) * (1209699120058010894484769 : Int) = (123622638055212321 : Int) * 1099863227887 * 1099863227887 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) = N3.frac (123622638055212321) (1209699120058010894484769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F00LogY ^ 2) = (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) := pow_two q11EdgeS005G034082F00LogY
  have hBridge8 : (q11EdgeS005G034082F00LogY ^ 2) = N3.frac (123622638055212321) (1209699120058010894484769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F00LogH4 = N3.frac (13306691433241862336243348) (119760212885743078553992131) := by simp only [q11EdgeS005G034082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13306690320638119839332459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123622638055212321 : Int) * (1 : Int) * (13306690320638119839332459 : Int) = (123622638055212321 : Int) * 1209699120058010894484769 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F00LogY ^ 2) * q11EdgeS005G034082F00LogH5) = N3.frac (123622638055212321) (13306690320638119839332459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13306690320638119839332459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (119760212885743078553992131 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13306690320638119839332459 + (123622638055212321 : Int) * 9) * (119760212885743078553992131 : Int) = (13306691433241862336243348 : Int) * 9 * 13306690320638119839332459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082F00LogY ^ 2) * q11EdgeS005G034082F00LogH5)) = N3.frac (13306691433241862336243348) (119760212885743078553992131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119760212885743078553992131 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (119760212885743078553992131 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13306691433241862336243348 : Int) * 119760212885743078553992131 = (13306691433241862336243348 : Int) * 119760212885743078553992131 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082F00LogY ^ 2) * q11EdgeS005G034082F00LogH5)) = q11EdgeS005G034082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F00LogY ^ 2) 4 1 q11EdgeS005G034082F00LogH5 q11EdgeS005G034082F00LogH4 q11EdgeS005G034082F00LogH5_exact hBridge32
theorem q11EdgeS005G034082F00LogH3_exact : hsum (q11EdgeS005G034082F00LogY ^ 2) 3 3 = q11EdgeS005G034082F00LogH3 := by
  have hBridge1 : q11EdgeS005G034082F00LogY = N3.frac (351600111) (1099863227887) := by simp only [q11EdgeS005G034082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (351600111 : Int) * (351600111 : Int) * (1209699120058010894484769 : Int) = (123622638055212321 : Int) * 1099863227887 * 1099863227887 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) = N3.frac (123622638055212321) (1209699120058010894484769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F00LogY ^ 2) = (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) := pow_two q11EdgeS005G034082F00LogY
  have hBridge8 : (q11EdgeS005G034082F00LogY ^ 2) = N3.frac (123622638055212321) (1209699120058010894484769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F00LogH3 = N3.frac (16097092851211283454935122014964562538369663620855) (112679641002322690913589363874982191183411919718797) := by simp only [q11EdgeS005G034082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F00LogH4 = N3.frac (13306691433241862336243348) (119760212885743078553992131) := by simp only [q11EdgeS005G034082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (119760212885743078553992131 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16097091571760384416227051982140313026201702816971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123622638055212321 : Int) * (13306691433241862336243348 : Int) * (16097091571760384416227051982140313026201702816971 : Int) = (182778699862672581433260607073166851543412 : Int) * 1209699120058010894484769 * 119760212885743078553992131 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F00LogY ^ 2) * q11EdgeS005G034082F00LogH4) = N3.frac (182778699862672581433260607073166851543412) (16097091571760384416227051982140313026201702816971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16097091571760384416227051982140313026201702816971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (112679641002322690913589363874982191183411919718797 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16097091571760384416227051982140313026201702816971 + (182778699862672581433260607073166851543412 : Int) * 7) * (112679641002322690913589363874982191183411919718797 : Int) = (16097092851211283454935122014964562538369663620855 : Int) * 7 * 16097091571760384416227051982140313026201702816971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082F00LogY ^ 2) * q11EdgeS005G034082F00LogH4)) = N3.frac (16097092851211283454935122014964562538369663620855) (112679641002322690913589363874982191183411919718797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (112679641002322690913589363874982191183411919718797 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (112679641002322690913589363874982191183411919718797 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16097092851211283454935122014964562538369663620855 : Int) * 112679641002322690913589363874982191183411919718797 = (16097092851211283454935122014964562538369663620855 : Int) * 112679641002322690913589363874982191183411919718797 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082F00LogY ^ 2) * q11EdgeS005G034082F00LogH4)) = q11EdgeS005G034082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F00LogY ^ 2) 3 2 q11EdgeS005G034082F00LogH4 q11EdgeS005G034082F00LogH3 q11EdgeS005G034082F00LogH4_exact hBridge32
theorem q11EdgeS005G034082F00LogH2_exact : hsum (q11EdgeS005G034082F00LogY ^ 2) 2 4 = q11EdgeS005G034082F00LogH2 := by
  have hBridge1 : q11EdgeS005G034082F00LogY = N3.frac (351600111) (1099863227887) := by simp only [q11EdgeS005G034082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (351600111 : Int) * (351600111 : Int) * (1209699120058010894484769 : Int) = (123622638055212321 : Int) * 1099863227887 * 1099863227887 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) = N3.frac (123622638055212321) (1209699120058010894484769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F00LogY ^ 2) = (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) := pow_two q11EdgeS005G034082F00LogY
  have hBridge8 : (q11EdgeS005G034082F00LogY ^ 2) = N3.frac (123622638055212321) (1209699120058010894484769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F00LogH2 = N3.frac (136308472518787740351159510449946327377322423230400596008413055418022275168) (681542312844811619594842208931818554945069906811396318147875277423397514465) := by simp only [q11EdgeS005G034082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F00LogH3 = N3.frac (16097092851211283454935122014964562538369663620855) (112679641002322690913589363874982191183411919718797) := by simp only [q11EdgeS005G034082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (112679641002322690913589363874982191183411919718797 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (136308462568962323918968441786363710989013981362279263629575055484679502893 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123622638055212321 : Int) * (16097092851211283454935122014964562538369663620855 : Int) * (136308462568962323918968441786363710989013981362279263629575055484679502893 : Int) = (1989965083286438213732716523277661688373624266475767599986668554455 : Int) * 1209699120058010894484769 * 112679641002322690913589363874982191183411919718797 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F00LogY ^ 2) * q11EdgeS005G034082F00LogH3) = N3.frac (1989965083286438213732716523277661688373624266475767599986668554455) (136308462568962323918968441786363710989013981362279263629575055484679502893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (136308462568962323918968441786363710989013981362279263629575055484679502893 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (681542312844811619594842208931818554945069906811396318147875277423397514465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 136308462568962323918968441786363710989013981362279263629575055484679502893 + (1989965083286438213732716523277661688373624266475767599986668554455 : Int) * 5) * (681542312844811619594842208931818554945069906811396318147875277423397514465 : Int) = (136308472518787740351159510449946327377322423230400596008413055418022275168 : Int) * 5 * 136308462568962323918968441786363710989013981362279263629575055484679502893 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082F00LogY ^ 2) * q11EdgeS005G034082F00LogH3)) = N3.frac (136308472518787740351159510449946327377322423230400596008413055418022275168) (681542312844811619594842208931818554945069906811396318147875277423397514465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (681542312844811619594842208931818554945069906811396318147875277423397514465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (681542312844811619594842208931818554945069906811396318147875277423397514465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (136308472518787740351159510449946327377322423230400596008413055418022275168 : Int) * 681542312844811619594842208931818554945069906811396318147875277423397514465 = (136308472518787740351159510449946327377322423230400596008413055418022275168 : Int) * 681542312844811619594842208931818554945069906811396318147875277423397514465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082F00LogY ^ 2) * q11EdgeS005G034082F00LogH3)) = q11EdgeS005G034082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F00LogY ^ 2) 2 3 q11EdgeS005G034082F00LogH3 q11EdgeS005G034082F00LogH2 q11EdgeS005G034082F00LogH3_exact hBridge32
theorem q11EdgeS005G034082F00LogH1_exact : hsum (q11EdgeS005G034082F00LogY ^ 2) 1 5 = q11EdgeS005G034082F00LogH1 := by
  have hBridge1 : q11EdgeS005G034082F00LogY = N3.frac (351600111) (1099863227887) := by simp only [q11EdgeS005G034082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (351600111 : Int) * (351600111 : Int) * (1209699120058010894484769 : Int) = (123622638055212321 : Int) * 1099863227887 * 1099863227887 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) = N3.frac (123622638055212321) (1209699120058010894484769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F00LogY ^ 2) = (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) := pow_two q11EdgeS005G034082F00LogY
  have hBridge8 : (q11EdgeS005G034082F00LogY ^ 2) = N3.frac (123622638055212321) (1209699120058010894484769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F00LogH1 = N3.frac (824461186683109078133857659442545119496575042692579695950768818109040600926334573574820248577518369) (2473383408392010575961003502360284732795493070424145521850551409283880874363663282478266714199050755) := by simp only [q11EdgeS005G034082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F00LogH2 = N3.frac (136308472518787740351159510449946327377322423230400596008413055418022275168) (681542312844811619594842208931818554945069906811396318147875277423397514465) := by simp only [q11EdgeS005G034082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (681542312844811619594842208931818554945069906811396318147875277423397514465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (824461136130670191987001167453428244265164356808048507283517136427960291454554427492755571399683585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123622638055212321 : Int) * (136308472518787740351159510449946327377322423230400596008413055418022275168 : Int) * (824461136130670191987001167453428244265164356808048507283517136427960291454554427492755571399683585 : Int) = (16850812962048952163996372291743803561961510396222417227227026769823926715360688225725944928 : Int) * 1209699120058010894484769 * 681542312844811619594842208931818554945069906811396318147875277423397514465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F00LogY ^ 2) * q11EdgeS005G034082F00LogH2) = N3.frac (16850812962048952163996372291743803561961510396222417227227026769823926715360688225725944928) (824461136130670191987001167453428244265164356808048507283517136427960291454554427492755571399683585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (824461136130670191987001167453428244265164356808048507283517136427960291454554427492755571399683585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2473383408392010575961003502360284732795493070424145521850551409283880874363663282478266714199050755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 824461136130670191987001167453428244265164356808048507283517136427960291454554427492755571399683585 + (16850812962048952163996372291743803561961510396222417227227026769823926715360688225725944928 : Int) * 3) * (2473383408392010575961003502360284732795493070424145521850551409283880874363663282478266714199050755 : Int) = (824461186683109078133857659442545119496575042692579695950768818109040600926334573574820248577518369 : Int) * 3 * 824461136130670191987001167453428244265164356808048507283517136427960291454554427492755571399683585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082F00LogY ^ 2) * q11EdgeS005G034082F00LogH2)) = N3.frac (824461186683109078133857659442545119496575042692579695950768818109040600926334573574820248577518369) (2473383408392010575961003502360284732795493070424145521850551409283880874363663282478266714199050755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2473383408392010575961003502360284732795493070424145521850551409283880874363663282478266714199050755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2473383408392010575961003502360284732795493070424145521850551409283880874363663282478266714199050755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (824461186683109078133857659442545119496575042692579695950768818109040600926334573574820248577518369 : Int) * 2473383408392010575961003502360284732795493070424145521850551409283880874363663282478266714199050755 = (824461186683109078133857659442545119496575042692579695950768818109040600926334573574820248577518369 : Int) * 2473383408392010575961003502360284732795493070424145521850551409283880874363663282478266714199050755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082F00LogY ^ 2) * q11EdgeS005G034082F00LogH2)) = q11EdgeS005G034082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F00LogY ^ 2) 1 4 q11EdgeS005G034082F00LogH2 q11EdgeS005G034082F00LogH1 q11EdgeS005G034082F00LogH2_exact hBridge32
theorem q11EdgeS005G034082F00LogH0_exact : hsum (q11EdgeS005G034082F00LogY ^ 2) 0 6 = q11EdgeS005G034082F00LogH0 := by
  have hBridge1 : q11EdgeS005G034082F00LogY = N3.frac (351600111) (1099863227887) := by simp only [q11EdgeS005G034082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (351600111 : Int) * (351600111 : Int) * (1209699120058010894484769 : Int) = (123622638055212321 : Int) * 1099863227887 * 1099863227887 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) = N3.frac (123622638055212321) (1209699120058010894484769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F00LogY ^ 2) = (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) := pow_two q11EdgeS005G034082F00LogY
  have hBridge8 : (q11EdgeS005G034082F00LogY ^ 2) = N3.frac (123622638055212321) (1209699120058010894484769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F00LogH0 = N3.frac (997349944873321954864052100146079446050967069726739447866928509631311353242686912024810805103290670394444418674548059358348) (997349910899299664231775442864631220473078013845965802117733610830186715343347272742915366335940225534557301674828201816865) := by simp only [q11EdgeS005G034082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F00LogH1 = N3.frac (824461186683109078133857659442545119496575042692579695950768818109040600926334573574820248577518369) (2473383408392010575961003502360284732795493070424145521850551409283880874363663282478266714199050755) := by simp only [q11EdgeS005G034082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2473383408392010575961003502360284732795493070424145521850551409283880874363663282478266714199050755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (997349910899299664231775442864631220473078013845965802117733610830186715343347272742915366335940225534557301674828201816865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123622638055212321 : Int) * (824461186683109078133857659442545119496575042692579695950768818109040600926334573574820248577518369 : Int) * (997349910899299664231775442864631220473078013845965802117733610830186715343347272742915366335940225534557301674828201816865 : Int) = (33974022290632276657281448225577889055880773645749194898801124637899339639281895438767350444859887116999719857541483 : Int) * 1209699120058010894484769 * 2473383408392010575961003502360284732795493070424145521850551409283880874363663282478266714199050755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F00LogY ^ 2) * q11EdgeS005G034082F00LogH1) = N3.frac (33974022290632276657281448225577889055880773645749194898801124637899339639281895438767350444859887116999719857541483) (997349910899299664231775442864631220473078013845965802117733610830186715343347272742915366335940225534557301674828201816865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (997349910899299664231775442864631220473078013845965802117733610830186715343347272742915366335940225534557301674828201816865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (997349910899299664231775442864631220473078013845965802117733610830186715343347272742915366335940225534557301674828201816865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 997349910899299664231775442864631220473078013845965802117733610830186715343347272742915366335940225534557301674828201816865 + (33974022290632276657281448225577889055880773645749194898801124637899339639281895438767350444859887116999719857541483 : Int) * 1) * (997349910899299664231775442864631220473078013845965802117733610830186715343347272742915366335940225534557301674828201816865 : Int) = (997349944873321954864052100146079446050967069726739447866928509631311353242686912024810805103290670394444418674548059358348 : Int) * 1 * 997349910899299664231775442864631220473078013845965802117733610830186715343347272742915366335940225534557301674828201816865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082F00LogY ^ 2) * q11EdgeS005G034082F00LogH1)) = N3.frac (997349944873321954864052100146079446050967069726739447866928509631311353242686912024810805103290670394444418674548059358348) (997349910899299664231775442864631220473078013845965802117733610830186715343347272742915366335940225534557301674828201816865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (997349910899299664231775442864631220473078013845965802117733610830186715343347272742915366335940225534557301674828201816865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (997349910899299664231775442864631220473078013845965802117733610830186715343347272742915366335940225534557301674828201816865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (997349944873321954864052100146079446050967069726739447866928509631311353242686912024810805103290670394444418674548059358348 : Int) * 997349910899299664231775442864631220473078013845965802117733610830186715343347272742915366335940225534557301674828201816865 = (997349944873321954864052100146079446050967069726739447866928509631311353242686912024810805103290670394444418674548059358348 : Int) * 997349910899299664231775442864631220473078013845965802117733610830186715343347272742915366335940225534557301674828201816865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082F00LogY ^ 2) * q11EdgeS005G034082F00LogH1)) = q11EdgeS005G034082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F00LogY ^ 2) 0 5 q11EdgeS005G034082F00LogH1 q11EdgeS005G034082F00LogH0 q11EdgeS005G034082F00LogH1_exact hBridge32
theorem q11EdgeS005G034082F00LogP0_exact : (q11EdgeS005G034082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G034082F00LogP0 := by
  have hBridge1 : q11EdgeS005G034082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G034082F00LogP1_exact : (q11EdgeS005G034082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G034082F00LogP1 := by
  have hBridge1 : q11EdgeS005G034082F00LogP1 = N3.frac (123622638055212321) (1209699120058010894484769) := by simp only [q11EdgeS005G034082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F00LogY = N3.frac (351600111) (1099863227887) := by simp only [q11EdgeS005G034082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (351600111 : Int) * (351600111 : Int) * (1209699120058010894484769 : Int) = (123622638055212321 : Int) * 1099863227887 * 1099863227887 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) = N3.frac (123622638055212321) (1209699120058010894484769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F00LogY ^ 2) = (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) := pow_two q11EdgeS005G034082F00LogY
  have hBridge10 : (q11EdgeS005G034082F00LogY ^ 2) = N3.frac (123622638055212321) (1209699120058010894484769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (123622638055212321 : Int) * (1209699120058010894484769 : Int) = (123622638055212321 : Int) * 1 * 1209699120058010894484769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F00LogP0 * (q11EdgeS005G034082F00LogY ^ 2)) = N3.frac (123622638055212321) (1209699120058010894484769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (123622638055212321 : Int) * 1209699120058010894484769 = (123622638055212321 : Int) * 1209699120058010894484769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F00LogP0 * (q11EdgeS005G034082F00LogY ^ 2)) = q11EdgeS005G034082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F00LogY ^ 2) 0 q11EdgeS005G034082F00LogP0 q11EdgeS005G034082F00LogP1 q11EdgeS005G034082F00LogP0_exact hBridge19
theorem q11EdgeS005G034082F00LogP2_exact : (q11EdgeS005G034082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G034082F00LogP2 := by
  have hBridge1 : q11EdgeS005G034082F00LogP2 = N3.frac (15282556639730029547293996390207041) (1463371961069125856020641089285483002381972983361) := by simp only [q11EdgeS005G034082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F00LogP1 = N3.frac (123622638055212321) (1209699120058010894484769) := by simp only [q11EdgeS005G034082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F00LogY = N3.frac (351600111) (1099863227887) := by simp only [q11EdgeS005G034082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (351600111 : Int) * (351600111 : Int) * (1209699120058010894484769 : Int) = (123622638055212321 : Int) * 1099863227887 * 1099863227887 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) = N3.frac (123622638055212321) (1209699120058010894484769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F00LogY ^ 2) = (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) := pow_two q11EdgeS005G034082F00LogY
  have hBridge10 : (q11EdgeS005G034082F00LogY ^ 2) = N3.frac (123622638055212321) (1209699120058010894484769) := hBridge9.trans hBridge8
  have hInt11 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1463371961069125856020641089285483002381972983361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (123622638055212321 : Int) * (123622638055212321 : Int) * (1463371961069125856020641089285483002381972983361 : Int) = (15282556639730029547293996390207041 : Int) * 1209699120058010894484769 * 1209699120058010894484769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F00LogP1 * (q11EdgeS005G034082F00LogY ^ 2)) = N3.frac (15282556639730029547293996390207041) (1463371961069125856020641089285483002381972983361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1463371961069125856020641089285483002381972983361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1463371961069125856020641089285483002381972983361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15282556639730029547293996390207041 : Int) * 1463371961069125856020641089285483002381972983361 = (15282556639730029547293996390207041 : Int) * 1463371961069125856020641089285483002381972983361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F00LogP1 * (q11EdgeS005G034082F00LogY ^ 2)) = q11EdgeS005G034082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F00LogY ^ 2) 1 q11EdgeS005G034082F00LogP1 q11EdgeS005G034082F00LogP2 q11EdgeS005G034082F00LogP1_exact hBridge19
theorem q11EdgeS005G034082F00LogP3_exact : (q11EdgeS005G034082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G034082F00LogP3 := by
  have hBridge1 : q11EdgeS005G034082F00LogP3 = N3.frac (1889269968031627283347885340024552584663110404152161) (1770239773622887323622966776446281960896285472237393034150325395904928609) := by simp only [q11EdgeS005G034082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F00LogP2 = N3.frac (15282556639730029547293996390207041) (1463371961069125856020641089285483002381972983361) := by simp only [q11EdgeS005G034082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F00LogY = N3.frac (351600111) (1099863227887) := by simp only [q11EdgeS005G034082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (351600111 : Int) * (351600111 : Int) * (1209699120058010894484769 : Int) = (123622638055212321 : Int) * 1099863227887 * 1099863227887 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) = N3.frac (123622638055212321) (1209699120058010894484769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F00LogY ^ 2) = (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) := pow_two q11EdgeS005G034082F00LogY
  have hBridge10 : (q11EdgeS005G034082F00LogY ^ 2) = N3.frac (123622638055212321) (1209699120058010894484769) := hBridge9.trans hBridge8
  have hInt11 : (1463371961069125856020641089285483002381972983361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1770239773622887323622966776446281960896285472237393034150325395904928609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15282556639730029547293996390207041 : Int) * (123622638055212321 : Int) * (1770239773622887323622966776446281960896285472237393034150325395904928609 : Int) = (1889269968031627283347885340024552584663110404152161 : Int) * 1463371961069125856020641089285483002381972983361 * 1209699120058010894484769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F00LogP2 * (q11EdgeS005G034082F00LogY ^ 2)) = N3.frac (1889269968031627283347885340024552584663110404152161) (1770239773622887323622966776446281960896285472237393034150325395904928609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1770239773622887323622966776446281960896285472237393034150325395904928609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1770239773622887323622966776446281960896285472237393034150325395904928609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1889269968031627283347885340024552584663110404152161 : Int) * 1770239773622887323622966776446281960896285472237393034150325395904928609 = (1889269968031627283347885340024552584663110404152161 : Int) * 1770239773622887323622966776446281960896285472237393034150325395904928609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F00LogP2 * (q11EdgeS005G034082F00LogY ^ 2)) = q11EdgeS005G034082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F00LogY ^ 2) 2 q11EdgeS005G034082F00LogP2 q11EdgeS005G034082F00LogP3 q11EdgeS005G034082F00LogP2_exact hBridge19
theorem q11EdgeS005G034082F00LogP4_exact : (q11EdgeS005G034082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G034082F00LogP4 := by
  have hBridge1 : q11EdgeS005G034082F00LogP4 = N3.frac (233556537446556412130861001175923575350401794632335624713206845975681) (2141457496443299199966236798580333101987439887813113005931213341371325432349492019461702782856321) := by simp only [q11EdgeS005G034082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F00LogP3 = N3.frac (1889269968031627283347885340024552584663110404152161) (1770239773622887323622966776446281960896285472237393034150325395904928609) := by simp only [q11EdgeS005G034082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F00LogY = N3.frac (351600111) (1099863227887) := by simp only [q11EdgeS005G034082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (351600111 : Int) * (351600111 : Int) * (1209699120058010894484769 : Int) = (123622638055212321 : Int) * 1099863227887 * 1099863227887 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) = N3.frac (123622638055212321) (1209699120058010894484769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F00LogY ^ 2) = (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) := pow_two q11EdgeS005G034082F00LogY
  have hBridge10 : (q11EdgeS005G034082F00LogY ^ 2) = N3.frac (123622638055212321) (1209699120058010894484769) := hBridge9.trans hBridge8
  have hInt11 : (1770239773622887323622966776446281960896285472237393034150325395904928609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2141457496443299199966236798580333101987439887813113005931213341371325432349492019461702782856321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1889269968031627283347885340024552584663110404152161 : Int) * (123622638055212321 : Int) * (2141457496443299199966236798580333101987439887813113005931213341371325432349492019461702782856321 : Int) = (233556537446556412130861001175923575350401794632335624713206845975681 : Int) * 1770239773622887323622966776446281960896285472237393034150325395904928609 * 1209699120058010894484769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F00LogP3 * (q11EdgeS005G034082F00LogY ^ 2)) = N3.frac (233556537446556412130861001175923575350401794632335624713206845975681) (2141457496443299199966236798580333101987439887813113005931213341371325432349492019461702782856321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2141457496443299199966236798580333101987439887813113005931213341371325432349492019461702782856321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2141457496443299199966236798580333101987439887813113005931213341371325432349492019461702782856321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (233556537446556412130861001175923575350401794632335624713206845975681 : Int) * 2141457496443299199966236798580333101987439887813113005931213341371325432349492019461702782856321 = (233556537446556412130861001175923575350401794632335624713206845975681 : Int) * 2141457496443299199966236798580333101987439887813113005931213341371325432349492019461702782856321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F00LogP3 * (q11EdgeS005G034082F00LogY ^ 2)) = q11EdgeS005G034082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F00LogY ^ 2) 3 q11EdgeS005G034082F00LogP3 q11EdgeS005G034082F00LogP4 q11EdgeS005G034082F00LogP3_exact hBridge19
theorem q11EdgeS005G034082F00LogP5_exact : (q11EdgeS005G034082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G034082F00LogP5 := by
  have hBridge1 : q11EdgeS005G034082F00LogP5 = N3.frac (28872875294184286200580031147866166074514914126097641392641215230574478385884857565601) (2590519249089090036965650500947094079150851984015495589916191196961523935956746162968611341132312274115733251103449874849) := by simp only [q11EdgeS005G034082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F00LogP4 = N3.frac (233556537446556412130861001175923575350401794632335624713206845975681) (2141457496443299199966236798580333101987439887813113005931213341371325432349492019461702782856321) := by simp only [q11EdgeS005G034082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F00LogY = N3.frac (351600111) (1099863227887) := by simp only [q11EdgeS005G034082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (351600111 : Int) * (351600111 : Int) * (1209699120058010894484769 : Int) = (123622638055212321 : Int) * 1099863227887 * 1099863227887 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) = N3.frac (123622638055212321) (1209699120058010894484769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F00LogY ^ 2) = (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) := pow_two q11EdgeS005G034082F00LogY
  have hBridge10 : (q11EdgeS005G034082F00LogY ^ 2) = N3.frac (123622638055212321) (1209699120058010894484769) := hBridge9.trans hBridge8
  have hInt11 : (2141457496443299199966236798580333101987439887813113005931213341371325432349492019461702782856321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2590519249089090036965650500947094079150851984015495589916191196961523935956746162968611341132312274115733251103449874849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (233556537446556412130861001175923575350401794632335624713206845975681 : Int) * (123622638055212321 : Int) * (2590519249089090036965650500947094079150851984015495589916191196961523935956746162968611341132312274115733251103449874849 : Int) = (28872875294184286200580031147866166074514914126097641392641215230574478385884857565601 : Int) * 2141457496443299199966236798580333101987439887813113005931213341371325432349492019461702782856321 * 1209699120058010894484769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F00LogP4 * (q11EdgeS005G034082F00LogY ^ 2)) = N3.frac (28872875294184286200580031147866166074514914126097641392641215230574478385884857565601) (2590519249089090036965650500947094079150851984015495589916191196961523935956746162968611341132312274115733251103449874849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2590519249089090036965650500947094079150851984015495589916191196961523935956746162968611341132312274115733251103449874849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2590519249089090036965650500947094079150851984015495589916191196961523935956746162968611341132312274115733251103449874849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28872875294184286200580031147866166074514914126097641392641215230574478385884857565601 : Int) * 2590519249089090036965650500947094079150851984015495589916191196961523935956746162968611341132312274115733251103449874849 = (28872875294184286200580031147866166074514914126097641392641215230574478385884857565601 : Int) * 2590519249089090036965650500947094079150851984015495589916191196961523935956746162968611341132312274115733251103449874849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F00LogP4 * (q11EdgeS005G034082F00LogY ^ 2)) = q11EdgeS005G034082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F00LogY ^ 2) 4 q11EdgeS005G034082F00LogP4 q11EdgeS005G034082F00LogP5 q11EdgeS005G034082F00LogP4_exact hBridge19
theorem q11EdgeS005G034082F00LogP6_exact : (q11EdgeS005G034082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G034082F00LogP6 := by
  have hBridge1 : q11EdgeS005G034082F00LogP6 = N3.frac (3569341012106225977198172823483678587003623480957082432553838268242789086677635171562890300389240969921) (3133748856116411358137785105775798395087286194241068615595789339179405597224562368893596314144472680076756450552578976741792939008346897386674881) := by simp only [q11EdgeS005G034082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F00LogP5 = N3.frac (28872875294184286200580031147866166074514914126097641392641215230574478385884857565601) (2590519249089090036965650500947094079150851984015495589916191196961523935956746162968611341132312274115733251103449874849) := by simp only [q11EdgeS005G034082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F00LogY = N3.frac (351600111) (1099863227887) := by simp only [q11EdgeS005G034082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (351600111 : Int) * (351600111 : Int) * (1209699120058010894484769 : Int) = (123622638055212321 : Int) * 1099863227887 * 1099863227887 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) = N3.frac (123622638055212321) (1209699120058010894484769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F00LogY ^ 2) = (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) := pow_two q11EdgeS005G034082F00LogY
  have hBridge10 : (q11EdgeS005G034082F00LogY ^ 2) = N3.frac (123622638055212321) (1209699120058010894484769) := hBridge9.trans hBridge8
  have hInt11 : (2590519249089090036965650500947094079150851984015495589916191196961523935956746162968611341132312274115733251103449874849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3133748856116411358137785105775798395087286194241068615595789339179405597224562368893596314144472680076756450552578976741792939008346897386674881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28872875294184286200580031147866166074514914126097641392641215230574478385884857565601 : Int) * (123622638055212321 : Int) * (3133748856116411358137785105775798395087286194241068615595789339179405597224562368893596314144472680076756450552578976741792939008346897386674881 : Int) = (3569341012106225977198172823483678587003623480957082432553838268242789086677635171562890300389240969921 : Int) * 2590519249089090036965650500947094079150851984015495589916191196961523935956746162968611341132312274115733251103449874849 * 1209699120058010894484769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F00LogP5 * (q11EdgeS005G034082F00LogY ^ 2)) = N3.frac (3569341012106225977198172823483678587003623480957082432553838268242789086677635171562890300389240969921) (3133748856116411358137785105775798395087286194241068615595789339179405597224562368893596314144472680076756450552578976741792939008346897386674881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3133748856116411358137785105775798395087286194241068615595789339179405597224562368893596314144472680076756450552578976741792939008346897386674881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3133748856116411358137785105775798395087286194241068615595789339179405597224562368893596314144472680076756450552578976741792939008346897386674881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3569341012106225977198172823483678587003623480957082432553838268242789086677635171562890300389240969921 : Int) * 3133748856116411358137785105775798395087286194241068615595789339179405597224562368893596314144472680076756450552578976741792939008346897386674881 = (3569341012106225977198172823483678587003623480957082432553838268242789086677635171562890300389240969921 : Int) * 3133748856116411358137785105775798395087286194241068615595789339179405597224562368893596314144472680076756450552578976741792939008346897386674881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F00LogP5 * (q11EdgeS005G034082F00LogY ^ 2)) = q11EdgeS005G034082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F00LogY ^ 2) 5 q11EdgeS005G034082F00LogP5 q11EdgeS005G034082F00LogP6 q11EdgeS005G034082F00LogP5_exact hBridge19
def q11EdgeS005G034082F00LogPositive : QI := ⟨((-1523543794123 : Rat) / 1099511627776), ((-1523543794121 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082F00LogPositive_exact : logPos q11EdgeS005G034082F00LogArgument q11EdgeS005G034082F00LogK = q11EdgeS005G034082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G034082F00LogArgument q11EdgeS005G034082F00LogK q11EdgeS005G034082F00LogDown q11EdgeS005G034082F00LogUp q11EdgeS005G034082F00LogY q11EdgeS005G034082F00LogH0 q11EdgeS005G034082F00LogP6 q11EdgeS005G034082F00LogPositive
    q11EdgeS005G034082F00LogDown_exact q11EdgeS005G034082F00LogUp_exact q11EdgeS005G034082F00LogY_exact q11EdgeS005G034082F00LogH0_exact q11EdgeS005G034082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F00LogDown = N3.frac (550107413999) (549755813888) := by simp only [q11EdgeS005G034082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082F00LogUp = N3.frac (1100214827999) (1099511627776) := by simp only [q11EdgeS005G034082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082F00LogY = N3.frac (351600111) (1099863227887) := by simp only [q11EdgeS005G034082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G034082F00LogH0 = N3.frac (997349944873321954864052100146079446050967069726739447866928509631311353242686912024810805103290670394444418674548059358348) (997349910899299664231775442864631220473078013845965802117733610830186715343347272742915366335940225534557301674828201816865) := by simp only [q11EdgeS005G034082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082F00LogP6 = N3.frac (3569341012106225977198172823483678587003623480957082432553838268242789086677635171562890300389240969921) (3133748856116411358137785105775798395087286194241068615595789339179405597224562368893596314144472680076756450552578976741792939008346897386674881) := by simp only [q11EdgeS005G034082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (550107413999 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G034082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1099863227887 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1099863227887 ≤ (351600111 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G034082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (997349910899299664231775442864631220473078013845965802117733610830186715343347272742915366335940225534557301674828201816865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1096948492334515571709655816702032236135395943490994826330225589612481022556439960890221067129100312475524973885641377306477016934914255 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (351600111 : Int) * (997349944873321954864052100146079446050967069726739447866928509631311353242686912024810805103290670394444418674548059358348 : Int) * (1096948492334515571709655816702032236135395943490994826330225589612481022556439960890221067129100312475524973885641377306477016934914255 : Int) = (350668351323303880268937708321144649446338533373266329538090777215433640875688928206170713828316366175951071389301570545229745576628 : Int) * 1099863227887 * 997349910899299664231775442864631220473078013845965802117733610830186715343347272742915366335940225534557301674828201816865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogH0) = N3.frac (350668351323303880268937708321144649446338533373266329538090777215433640875688928206170713828316366175951071389301570545229745576628) (1096948492334515571709655816702032236135395943490994826330225589612481022556439960890221067129100312475524973885641377306477016934914255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1096948492334515571709655816702032236135395943490994826330225589612481022556439960890221067129100312475524973885641377306477016934914255 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1096948492334515571709655816702032236135395943490994826330225589612481022556439960890221067129100312475524973885641377306477016934914255 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (350668351323303880268937708321144649446338533373266329538090777215433640875688928206170713828316366175951071389301570545229745576628 : Int) * (1096948492334515571709655816702032236135395943490994826330225589612481022556439960890221067129100312475524973885641377306477016934914255 : Int) = (701336702646607760537875416642289298892677066746532659076181554430867281751377856412341427656632732351902142778603141090459491153256 : Int) * 1 * 1096948492334515571709655816702032236135395943490994826330225589612481022556439960890221067129100312475524973885641377306477016934914255 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogH0)) = N3.frac (701336702646607760537875416642289298892677066746532659076181554430867281751377856412341427656632732351902142778603141090459491153256) (1096948492334515571709655816702032236135395943490994826330225589612481022556439960890221067129100312475524973885641377306477016934914255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3133748856116411358137785105775798395087286194241068615595789339179405597224562368893596314144472680076756450552578976741792939008346897386674881 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3446695132275390119396133911739321350145256716712953397769435252235523715957402175452262082918865396768707224625908418171723880033504935395549799398481606447 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (351600111 : Int) * (3569341012106225977198172823483678587003623480957082432553838268242789086677635171562890300389240969921 : Int) * (3446695132275390119396133911739321350145256716712953397769435252235523715957402175452262082918865396768707224625908418171723880033504935395549799398481606447 : Int) = (1254980696053401397373961033734044797878797173306716569522079548590212417825445147539016273097680468229971261231 : Int) * 1099863227887 * 3133748856116411358137785105775798395087286194241068615595789339179405597224562368893596314144472680076756450552578976741792939008346897386674881 := by decide +kernel
  have hBridge31 : (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogP6) = N3.frac (1254980696053401397373961033734044797878797173306716569522079548590212417825445147539016273097680468229971261231) (3446695132275390119396133911739321350145256716712953397769435252235523715957402175452262082918865396768707224625908418171723880033504935395549799398481606447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099863227887 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (351600111 : Int) * (351600111 : Int) * (1209699120058010894484769 : Int) = (123622638055212321 : Int) * 1099863227887 * 1099863227887 := by decide +kernel
  have hBridge36 : (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) = N3.frac (123622638055212321) (1209699120058010894484769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G034082F00LogY ^ 2) = (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogY) := pow_two q11EdgeS005G034082F00LogY
  have hBridge38 : (q11EdgeS005G034082F00LogY ^ 2) = N3.frac (123622638055212321) (1209699120058010894484769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1209699120058010894484769 - (123622638055212321 : Int) * 1) * (1209699120058010894484769 : Int) = (1209698996435372839272448 : Int) * 1 * 1209699120058010894484769 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G034082F00LogY ^ 2)) = N3.frac (1209698996435372839272448) (1209699120058010894484769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3446695132275390119396133911739321350145256716712953397769435252235523715957402175452262082918865396768707224625908418171723880033504935395549799398481606447 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1209699120058010894484769 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3446694780047685098407391818063645356686241798878312143974656110892631550544495709314133050034812255021178616461901664345524175434356014377110981118970036224 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1209698996435372839272448 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1254980696053401397373961033734044797878797173306716569522079548590212417825445147539016273097680468229971261231 : Int) * 1209699120058010894484769 * (3446694780047685098407391818063645356686241798878312143974656110892631550544495709314133050034812255021178616461901664345524175434356014377110981118970036224 : Int) = (1254980696053401397373961033734044797878797173306716569522079548590212417825445147539016273097680468229971261231 : Int) * 3446695132275390119396133911739321350145256716712953397769435252235523715957402175452262082918865396768707224625908418171723880033504935395549799398481606447 * (1209698996435372839272448 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogP6) / ((1 : Rat) - (q11EdgeS005G034082F00LogY ^ 2))) = N3.frac (1254980696053401397373961033734044797878797173306716569522079548590212417825445147539016273097680468229971261231) (3446694780047685098407391818063645356686241798878312143974656110892631550544495709314133050034812255021178616461901664345524175434356014377110981118970036224) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3446694780047685098407391818063645356686241798878312143974656110892631550544495709314133050034812255021178616461901664345524175434356014377110981118970036224 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1723347390023842549203695909031822678343120899439156071987328055446315775272247854657066525017406127510589308230950832172762087717178007188555490559485018112 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1254980696053401397373961033734044797878797173306716569522079548590212417825445147539016273097680468229971261231 : Int) * (1723347390023842549203695909031822678343120899439156071987328055446315775272247854657066525017406127510589308230950832172762087717178007188555490559485018112 : Int) = (1254980696053401397373961033734044797878797173306716569522079548590212417825445147539016273097680468229971261231 : Int) * 1 * 3446694780047685098407391818063645356686241798878312143974656110892631550544495709314133050034812255021178616461901664345524175434356014377110981118970036224 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogP6) / ((1 : Rat) - (q11EdgeS005G034082F00LogY ^ 2)))) = N3.frac (1254980696053401397373961033734044797878797173306716569522079548590212417825445147539016273097680468229971261231) (1723347390023842549203695909031822678343120899439156071987328055446315775272247854657066525017406127510589308230950832172762087717178007188555490559485018112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS005G034082F00LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G034082F00LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G034082F00LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G034082F00LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1100214827999 : Int) * 549755813888 - (550107413999 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G034082F00LogUp - q11EdgeS005G034082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1100214827998 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (550107413999 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1100214827998 : Int) = (1 : Int) * 1099511627776 * (550107413999 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G034082F00LogUp - q11EdgeS005G034082F00LogDown) / q11EdgeS005G034082F00LogDown) = N3.frac (1) (1100214827998) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1096948492334515571709655816702032236135395943490994826330225589612481022556439960890221067129100312475524973885641377306477016934914255 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1723347390023842549203695909031822678343120899439156071987328055446315775272247854657066525017406127510589308230950832172762087717178007188555490559485018112 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (60317158650834489222129356816113793742009231480370462519556481940621052134528674912997328375609214462870625788083279126046673070101230251599442169581975633920 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((701336702646607760537875416642289298892677066746532659076181554430867281751377856412341427656632732351902142778603141090459491153256 : Int) * 1723347390023842549203695909031822678343120899439156071987328055446315775272247854657066525017406127510589308230950832172762087717178007188555490559485018112 - (1254980696053401397373961033734044797878797173306716569522079548590212417825445147539016273097680468229971261231 : Int) * 1096948492334515571709655816702032236135395943490994826330225589612481022556439960890221067129100312475524973885641377306477016934914255) * (60317158650834489222129356816113793742009231480370462519556481940621052134528674912997328375609214462870625788083279126046673070101230251599442169581975633920 : Int) = (38563922970677041011168478539669501560313582458725108582315165210359960793699262621577697252738706967526874249660554640105746344129552417214428144619779219 : Int) * 1096948492334515571709655816702032236135395943490994826330225589612481022556439960890221067129100312475524973885641377306477016934914255 * 1723347390023842549203695909031822678343120899439156071987328055446315775272247854657066525017406127510589308230950832172762087717178007188555490559485018112 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogP6) / ((1 : Rat) - (q11EdgeS005G034082F00LogY ^ 2))))) = N3.frac (38563922970677041011168478539669501560313582458725108582315165210359960793699262621577697252738706967526874249660554640105746344129552417214428144619779219) (60317158650834489222129356816113793742009231480370462519556481940621052134528674912997328375609214462870625788083279126046673070101230251599442169581975633920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G034082F00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (60317158650834489222129356816113793742009231480370462519556481940621052134528674912997328375609214462870625788083279126046673070101230251599442169581975633920 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5752292504390191004002509767161731123162196300541921855884216493665795529797427645969136083184167333876669482048347389797847086916087174568123070676992000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((38563922970677041011168478539669501560313582458725108582315165210359960793699262621577697252738706967526874249660554640105746344129552417214428144619779219 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 60317158650834489222129356816113793742009231480370462519556481940621052134528674912997328375609214462870625788083279126046673070101230251599442169581975633920) * (5752292504390191004002509767161731123162196300541921855884216493665795529797427645969136083184167333876669482048347389797847086916087174568123070676992000000000000000000000 : Int) = (-7970692920060635069753625206837545161402770063118713394684512625510798628168729048599896030085174884902587594868542763416985500552522709382163618690649020178534873895849437 : Int) * 60317158650834489222129356816113793742009231480370462519556481940621052134528674912997328375609214462870625788083279126046673070101230251599442169581975633920 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogP6) / ((1 : Rat) - (q11EdgeS005G034082F00LogY ^ 2))))) + ((q11EdgeS005G034082F00LogK : Rat) * L2.hi)) = N3.frac (-7970692920060635069753625206837545161402770063118713394684512625510798628168729048599896030085174884902587594868542763416985500552522709382163618690649020178534873895849437) (5752292504390191004002509767161731123162196300541921855884216493665795529797427645969136083184167333876669482048347389797847086916087174568123070676992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1096948492334515571709655816702032236135395943490994826330225589612481022556439960890221067129100312475524973885641377306477016934914255 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1723347390023842549203695909031822678343120899439156071987328055446315775272247854657066525017406127510589308230950832172762087717178007188555490559485018112 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (60317158650834489222129356816113793742009231480370462519556481940621052134528674912997328375609214462870625788083279126046673070101230251599442169581975633920 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((701336702646607760537875416642289298892677066746532659076181554430867281751377856412341427656632732351902142778603141090459491153256 : Int) * 1723347390023842549203695909031822678343120899439156071987328055446315775272247854657066525017406127510589308230950832172762087717178007188555490559485018112 + (1254980696053401397373961033734044797878797173306716569522079548590212417825445147539016273097680468229971261231 : Int) * 1096948492334515571709655816702032236135395943490994826330225589612481022556439960890221067129100312475524973885641377306477016934914255) * (60317158650834489222129356816113793742009231480370462519556481940621052134528674912997328375609214462870625788083279126046673070101230251599442169581975633920 : Int) = (38563922970677041011168478539669501560313670307373832320412981387632322176835114137379828722898573513095275564529802421266074075268669254847204242608065389 : Int) * 1096948492334515571709655816702032236135395943490994826330225589612481022556439960890221067129100312475524973885641377306477016934914255 * 1723347390023842549203695909031822678343120899439156071987328055446315775272247854657066525017406127510589308230950832172762087717178007188555490559485018112 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogP6) / ((1 : Rat) - (q11EdgeS005G034082F00LogY ^ 2))))) = N3.frac (38563922970677041011168478539669501560313670307373832320412981387632322176835114137379828722898573513095275564529802421266074075268669254847204242608065389) (60317158650834489222129356816113793742009231480370462519556481940621052134528674912997328375609214462870625788083279126046673070101230251599442169581975633920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (60317158650834489222129356816113793742009231480370462519556481940621052134528674912997328375609214462870625788083279126046673070101230251599442169581975633920 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1100214827998 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (60317158650834489222129356816113793742009231480370462519556481940621052134528674912997328375609214462870625788083279126046673070101230251599442169581975633920 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((38563922970677041011168478539669501560313670307373832320412981387632322176835114137379828722898573513095275564529802421266074075268669254847204242608065389 : Int) * 1100214827998 + (1 : Int) * 60317158650834489222129356816113793742009231480370462519556481940621052134528674912997328375609214462870625788083279126046673070101230251599442169581975633920) * (60317158650834489222129356816113793742009231480370462519556481940621052134528674912997328375609214462870625788083279126046673070101230251599442169581975633920 : Int) = (38563923025500114756311763746892361663893586303758123291233482910175084110658221689968023006081334583986405187636834430227048731451538860212672004518808429 : Int) * 60317158650834489222129356816113793742009231480370462519556481940621052134528674912997328375609214462870625788083279126046673070101230251599442169581975633920 * 1100214827998 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogP6) / ((1 : Rat) - (q11EdgeS005G034082F00LogY ^ 2))))) + ((q11EdgeS005G034082F00LogUp - q11EdgeS005G034082F00LogDown) / q11EdgeS005G034082F00LogDown)) = N3.frac (38563923025500114756311763746892361663893586303758123291233482910175084110658221689968023006081334583986405187636834430227048731451538860212672004518808429) (60317158650834489222129356816113793742009231480370462519556481940621052134528674912997328375609214462870625788083279126046673070101230251599442169581975633920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G034082F00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (60317158650834489222129356816113793742009231480370462519556481940621052134528674912997328375609214462870625788083279126046673070101230251599442169581975633920 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (5752292504390191004002509767161731123162196300541921855884216493665795529797427645969136083184167333876669482048347389797847086916087174568123070676992000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((38563923025500114756311763746892361663893586303758123291233482910175084110658221689968023006081334583986405187636834430227048731451538860212672004518808429 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 60317158650834489222129356816113793742009231480370462519556481940621052134528674912997328375609214462870625788083279126046673070101230251599442169581975633920) * (5752292504390191004002509767161731123162196300541921855884216493665795529797427645969136083184167333876669482048347389797847086916087174568123070676992000000000000000000000 : Int) = (-7970692920055406734004401726373669215496337079960863071751989205113940789694829977578851067200043051116342803104360223599570019560826490443804206497341001521499152656839203 : Int) * 60317158650834489222129356816113793742009231480370462519556481940621052134528674912997328375609214462870625788083279126046673070101230251599442169581975633920 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogP6) / ((1 : Rat) - (q11EdgeS005G034082F00LogY ^ 2))))) + ((q11EdgeS005G034082F00LogUp - q11EdgeS005G034082F00LogDown) / q11EdgeS005G034082F00LogDown)) + ((q11EdgeS005G034082F00LogK : Rat) * L2.lo)) = N3.frac (-7970692920055406734004401726373669215496337079960863071751989205113940789694829977578851067200043051116342803104360223599570019560826490443804206497341001521499152656839203) (5752292504390191004002509767161731123162196300541921855884216493665795529797427645969136083184167333876669482048347389797847086916087174568123070676992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5752292504390191004002509767161731123162196300541921855884216493665795529797427645969136083184167333876669482048347389797847086916087174568123070676992000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-1523543794123 : Int) * 5752292504390191004002509767161731123162196300541921855884216493665795529797427645969136083184167333876669482048347389797847086916087174568123070676992000000000000000000000 ≤ (-7970692920060635069753625206837545161402770063118713394684512625510798628168729048599896030085174884902587594868542763416985500552522709382163618690649020178534873895849437 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-7970692920060635069753625206837545161402770063118713394684512625510798628168729048599896030085174884902587594868542763416985500552522709382163618690649020178534873895849437 : Int) * 1099511627776 < ((-1523543794123 : Int)+1) * 5752292504390191004002509767161731123162196300541921855884216493665795529797427645969136083184167333876669482048347389797847086916087174568123070676992000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogP6) / ((1 : Rat) - (q11EdgeS005G034082F00LogY ^ 2))))) + ((q11EdgeS005G034082F00LogK : Rat) * L2.hi))) = N3.frac (-1523543794123) 1099511627776 := root129_rdn_cert (-1523543794123 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5752292504390191004002509767161731123162196300541921855884216493665795529797427645969136083184167333876669482048347389797847086916087174568123070676992000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-1523543794121 : Int)-1) * 5752292504390191004002509767161731123162196300541921855884216493665795529797427645969136083184167333876669482048347389797847086916087174568123070676992000000000000000000000 < (-7970692920055406734004401726373669215496337079960863071751989205113940789694829977578851067200043051116342803104360223599570019560826490443804206497341001521499152656839203 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-7970692920055406734004401726373669215496337079960863071751989205113940789694829977578851067200043051116342803104360223599570019560826490443804206497341001521499152656839203 : Int) * 1099511627776 ≤ (-1523543794121 : Int) * 5752292504390191004002509767161731123162196300541921855884216493665795529797427645969136083184167333876669482048347389797847086916087174568123070676992000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogP6) / ((1 : Rat) - (q11EdgeS005G034082F00LogY ^ 2))))) + ((q11EdgeS005G034082F00LogUp - q11EdgeS005G034082F00LogDown) / q11EdgeS005G034082F00LogDown)) + ((q11EdgeS005G034082F00LogK : Rat) * L2.lo))) = N3.frac (-1523543794121) 1099511627776 := root129_rup_cert (-1523543794121 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G034082F00LogPositive.lo = N3.frac (-1523543794123) (1099511627776) := by simp only [q11EdgeS005G034082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G034082F00LogPositive.hi = N3.frac (-1523543794121) (1099511627776) := by simp only [q11EdgeS005G034082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-1523543794123 : Int) * 1099511627776 = (-1523543794123 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogP6) / ((1 : Rat) - (q11EdgeS005G034082F00LogY ^ 2))))) + ((q11EdgeS005G034082F00LogK : Rat) * L2.hi))) = q11EdgeS005G034082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-1523543794121 : Int) * 1099511627776 = (-1523543794121 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082F00LogY * q11EdgeS005G034082F00LogP6) / ((1 : Rat) - (q11EdgeS005G034082F00LogY ^ 2))))) + ((q11EdgeS005G034082F00LogUp - q11EdgeS005G034082F00LogDown) / q11EdgeS005G034082F00LogDown)) + ((q11EdgeS005G034082F00LogK : Rat) * L2.lo))) = q11EdgeS005G034082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G034082F00LogValue : QI := ⟨((-1523543794123 : Rat) / 1099511627776), ((-1523543794121 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082F00LogValue_exact : logI q11EdgeS005G034082F00LogArgument = q11EdgeS005G034082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G034082F00LogArgument q11EdgeS005G034082F00LogK q11EdgeS005G034082F00LogPositive q11EdgeS005G034082F00LogValue q11EdgeS005G034082F00LogK_exact q11EdgeS005G034082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F00LogArgument = N3.frac (19064544930656308199198733821563114022703803161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (76209439451589562229298702971681882604025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 76209439451589562229298702971681882604025000000 < (19064544930656308199198733821563114022703803161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G034082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082F00LogPositive.lo = N3.frac (-1523543794123) (1099511627776) := by simp only [q11EdgeS005G034082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G034082F00LogPositive.hi = N3.frac (-1523543794121) (1099511627776) := by simp only [q11EdgeS005G034082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G034082F00LogValue.lo = N3.frac (-1523543794123) (1099511627776) := by simp only [q11EdgeS005G034082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G034082F00LogValue.hi = N3.frac (-1523543794121) (1099511627776) := by simp only [q11EdgeS005G034082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1523543794123 : Int) * 1099511627776 = (-1523543794123 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082F00LogPositive.lo = q11EdgeS005G034082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1523543794121 : Int) * 1099511627776 = (-1523543794121 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G034082F00LogPositive.hi = q11EdgeS005G034082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G034082F00AtanMagnitude : Rat := ((109348988110069462996869 : Rat) / 84305063489450000000000)
def q11EdgeS005G034082F00AtanReduced : Rat := ((84305063489450000000000 : Rat) / 109348988110069462996869)
def q11EdgeS005G034082F00AtanRatio : Rat := ((9173289627591611009393 : Rat) / 690311142908627851987476)
def q11EdgeS005G034082F00AtanDown : Rat := ((14611003623 : Rat) / 1099511627776)
def q11EdgeS005G034082F00AtanUp : Rat := ((1826375453 : Rat) / 137438953472)
def q11EdgeS005G034082F00AtanIndex : Nat := 3
theorem q11EdgeS005G034082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G034082F00AtanArgument = q11EdgeS005G034082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G034082F00AtanArgument = N3.frac (109348988110069462996869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 84305063489450000000000 ≤ (109348988110069462996869 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G034082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G034082F00AtanMagnitude = N3.frac (109348988110069462996869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (109348988110069462996869 : Int) * 84305063489450000000000 = (109348988110069462996869 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G034082F00AtanArgument = q11EdgeS005G034082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G034082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G034082F00AtanMagnitude = q11EdgeS005G034082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G034082F00AtanMagnitude = N3.frac (109348988110069462996869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 84305063489450000000000 < (109348988110069462996869 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G034082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (109348988110069462996869 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (109348988110069462996869 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 84305063489450000000000 * (109348988110069462996869 : Int) = (84305063489450000000000 : Int) * 1 * (109348988110069462996869 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G034082F00AtanMagnitude) = N3.frac (84305063489450000000000) (109348988110069462996869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G034082F00AtanReduced = N3.frac (84305063489450000000000) (109348988110069462996869) := by simp only [q11EdgeS005G034082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (109348988110069462996869 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (109348988110069462996869 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (84305063489450000000000 : Int) * 109348988110069462996869 = (84305063489450000000000 : Int) * 109348988110069462996869 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G034082F00AtanMagnitude) = q11EdgeS005G034082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G034082F00AtanIndex_exact : atIdx q11EdgeS005G034082F00AtanReduced = q11EdgeS005G034082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G034082F00AtanReduced = N3.frac (84305063489450000000000) (109348988110069462996869) := by simp only [q11EdgeS005G034082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (109348988110069462996869 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 109348988110069462996869 ≤ (84305063489450000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (109348988110069462996869 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 109348988110069462996869 ≤ (84305063489450000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (109348988110069462996869 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 109348988110069462996869 ≤ (84305063489450000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G034082F00AtanIndex]
theorem q11EdgeS005G034082F00AtanRatio_exact : (q11EdgeS005G034082F00AtanReduced - (q11EdgeS005G034082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G034082F00AtanReduced * ((q11EdgeS005G034082F00AtanIndex : Rat) / 4)) = q11EdgeS005G034082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G034082F00AtanReduced = N3.frac (84305063489450000000000) (109348988110069462996869) := by simp only [q11EdgeS005G034082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G034082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G034082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G034082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G034082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (109348988110069462996869 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (437395952440277851987476 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((84305063489450000000000 : Int) * 4 - (3 : Int) * 109348988110069462996869) * (437395952440277851987476 : Int) = (9173289627591611009393 : Int) * 109348988110069462996869 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082F00AtanReduced - ((q11EdgeS005G034082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (9173289627591611009393) (437395952440277851987476) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (109348988110069462996869 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (36449662703356487665623 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84305063489450000000000 : Int) * (3 : Int) * (36449662703356487665623 : Int) = (21076265872362500000000 : Int) * 109348988110069462996869 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082F00AtanReduced * ((q11EdgeS005G034082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (21076265872362500000000) (36449662703356487665623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (36449662703356487665623 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36449662703356487665623 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 36449662703356487665623 + (21076265872362500000000 : Int) * 1) * (36449662703356487665623 : Int) = (57525928575718987665623 : Int) * 1 * 36449662703356487665623 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G034082F00AtanReduced * ((q11EdgeS005G034082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (57525928575718987665623) (36449662703356487665623) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (437395952440277851987476 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (36449662703356487665623 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (690311142908627851987476 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (57525928575718987665623 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (9173289627591611009393 : Int) * 36449662703356487665623 * (690311142908627851987476 : Int) = (9173289627591611009393 : Int) * 437395952440277851987476 * (57525928575718987665623 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G034082F00AtanReduced - ((q11EdgeS005G034082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082F00AtanReduced * ((q11EdgeS005G034082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9173289627591611009393) (690311142908627851987476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G034082F00AtanRatio = N3.frac (9173289627591611009393) (690311142908627851987476) := by simp only [q11EdgeS005G034082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (690311142908627851987476 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (690311142908627851987476 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (9173289627591611009393 : Int) * 690311142908627851987476 = (9173289627591611009393 : Int) * 690311142908627851987476 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G034082F00AtanReduced - ((q11EdgeS005G034082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082F00AtanReduced * ((q11EdgeS005G034082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G034082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G034082F00AtanDown_exact : rdn q11EdgeS005G034082F00AtanRatio = q11EdgeS005G034082F00AtanDown := by
  have hBridge1 : q11EdgeS005G034082F00AtanRatio = N3.frac (9173289627591611009393) (690311142908627851987476) := by simp only [q11EdgeS005G034082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (690311142908627851987476 : Nat) := by decide +kernel
  have hInt3 : (14611003623 : Int) * 690311142908627851987476 ≤ (9173289627591611009393 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (9173289627591611009393 : Int) * 1099511627776 < ((14611003623 : Int)+1) * 690311142908627851987476 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G034082F00AtanRatio) = N3.frac (14611003623) 1099511627776 := root129_rdn_cert (14611003623 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082F00AtanDown = N3.frac (14611003623) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (14611003623 : Int) * 1099511627776 = (14611003623 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G034082F00AtanRatio) = q11EdgeS005G034082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G034082F00AtanUp_exact : rup q11EdgeS005G034082F00AtanRatio = q11EdgeS005G034082F00AtanUp := by
  have hBridge1 : q11EdgeS005G034082F00AtanRatio = N3.frac (9173289627591611009393) (690311142908627851987476) := by simp only [q11EdgeS005G034082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (690311142908627851987476 : Nat) := by decide +kernel
  have hInt3 : ((14611003624 : Int)-1) * 690311142908627851987476 < (9173289627591611009393 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (9173289627591611009393 : Int) * 1099511627776 ≤ (14611003624 : Int) * 690311142908627851987476 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G034082F00AtanRatio) = N3.frac (14611003624) 1099511627776 := root129_rup_cert (14611003624 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082F00AtanUp = N3.frac (1826375453) (137438953472) := by simp only [q11EdgeS005G034082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (14611003624 : Int) * 137438953472 = (1826375453 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G034082F00AtanRatio) = q11EdgeS005G034082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G034082F00AtanH0 : Rat := ((994107690089377616851776937419171304929511338879134303903278055703470008738723577353830005333819760015355206604501166224717 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G034082F00AtanH1 : Rat := ((822267889151690220751304348587490020925776839319453535836395397336300304460514612348124395061481001 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G034082F00AtanH2 : Rat := ((136030066154458133314902888421418445601065782235771819370477902468046162157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G034082F00AtanH3 : Rat := ((16074310284428016758936255926335802931846424534311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G034082F00AtanH4 : Rat := ((13296262682919079049632775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G034082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082F00AtanP1 : Rat := ((213481426871319126129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G034082F00AtanP2 : Rat := ((45574319619014375853382579466204210524641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G034082F00AtanP3 : Rat := ((9729270780956742016043426168861261439209520821056540741444689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G034082F00AtanP4 : Rat := ((2077018608736078644634707324424074675768585525908485682450525169181786152468178881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G034082F00AtanP5 : Rat := ((443404896231260165822355978548028010854425728774026420855100921224318742744554039450891085072973081649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G034082F00AtanP6 : Rat := ((94658709929178612682294550156841273125572719663660744713341755569105346692910825787577270540233018786182453172346846306721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G034082F00AtanH6_exact : hsum (-q11EdgeS005G034082F00AtanDown ^ 2) 6 0 = q11EdgeS005G034082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G034082F00AtanDown = N3.frac (14611003623) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14611003623 : Int) * (14611003623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (213481426871319126129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F00AtanDown ^ 2) = (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) := pow_two q11EdgeS005G034082F00AtanDown
  have hBridge8 : (q11EdgeS005G034082F00AtanDown ^ 2) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F00AtanDown ^ 2)) = N3.frac (-213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G034082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G034082F00AtanH5_exact : hsum (-q11EdgeS005G034082F00AtanDown ^ 2) 5 1 = q11EdgeS005G034082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G034082F00AtanDown = N3.frac (14611003623) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14611003623 : Int) * (14611003623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (213481426871319126129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F00AtanDown ^ 2) = (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) := pow_two q11EdgeS005G034082F00AtanDown
  have hBridge8 : (q11EdgeS005G034082F00AtanDown ^ 2) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F00AtanDown ^ 2)) = N3.frac (-213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-213481426871319126129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F00AtanDown ^ 2)) * q11EdgeS005G034082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082F00AtanDown ^ 2)) * q11EdgeS005G034082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082F00AtanDown ^ 2)) * q11EdgeS005G034082F00AtanH6)) = q11EdgeS005G034082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F00AtanDown ^ 2) 5 0 q11EdgeS005G034082F00AtanH6 q11EdgeS005G034082F00AtanH5 q11EdgeS005G034082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0202bf5a54c63e5b : q11EdgeS005G034082F00AtanH4 = N3.frac (13296262682919079049632775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G034082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F00AtanH4_exact : hsum (-q11EdgeS005G034082F00AtanDown ^ 2) 4 2 = q11EdgeS005G034082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G034082F00AtanDown = N3.frac (14611003623) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14611003623 : Int) * (14611003623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (213481426871319126129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F00AtanDown ^ 2) = (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) := pow_two q11EdgeS005G034082F00AtanDown
  have hBridge8 : (q11EdgeS005G034082F00AtanDown ^ 2) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F00AtanDown ^ 2)) = N3.frac (-213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F00AtanH4 = N3.frac (13296262682919079049632775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0202bf5a54c63e5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-213481426871319126129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-213481426871319126129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F00AtanDown ^ 2)) * q11EdgeS005G034082F00AtanH5) = N3.frac (-213481426871319126129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-213481426871319126129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296262682919079049632775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082F00AtanDown ^ 2)) * q11EdgeS005G034082F00AtanH5)) = N3.frac (13296262682919079049632775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296262682919079049632775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296262682919079049632775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082F00AtanDown ^ 2)) * q11EdgeS005G034082F00AtanH5)) = q11EdgeS005G034082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F00AtanDown ^ 2) 4 1 q11EdgeS005G034082F00AtanH5 q11EdgeS005G034082F00AtanH4 q11EdgeS005G034082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1b57111c4212e019 : q11EdgeS005G034082F00AtanH3 = N3.frac (16074310284428016758936255926335802931846424534311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G034082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F00AtanH3_exact : hsum (-q11EdgeS005G034082F00AtanDown ^ 2) 3 3 = q11EdgeS005G034082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G034082F00AtanDown = N3.frac (14611003623) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14611003623 : Int) * (14611003623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (213481426871319126129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F00AtanDown ^ 2) = (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) := pow_two q11EdgeS005G034082F00AtanDown
  have hBridge8 : (q11EdgeS005G034082F00AtanDown ^ 2) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F00AtanDown ^ 2)) = N3.frac (-213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F00AtanH3 = N3.frac (16074310284428016758936255926335802931846424534311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b57111c4212e019
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F00AtanH4 = N3.frac (13296262682919079049632775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0202bf5a54c63e5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-213481426871319126129 : Int) * (13296262682919079049632775 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-315389458845048757753890506187183481261919775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F00AtanDown ^ 2)) * q11EdgeS005G034082F00AtanH4) = N3.frac (-315389458845048757753890506187183481261919775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-315389458845048757753890506187183481261919775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16074310284428016758936255926335802931846424534311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082F00AtanDown ^ 2)) * q11EdgeS005G034082F00AtanH4)) = N3.frac (16074310284428016758936255926335802931846424534311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16074310284428016758936255926335802931846424534311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16074310284428016758936255926335802931846424534311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082F00AtanDown ^ 2)) * q11EdgeS005G034082F00AtanH4)) = q11EdgeS005G034082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F00AtanDown ^ 2) 3 2 q11EdgeS005G034082F00AtanH4 q11EdgeS005G034082F00AtanH3 q11EdgeS005G034082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_14fd0bf97ddfb840 : q11EdgeS005G034082F00AtanH2 = N3.frac (136030066154458133314902888421418445601065782235771819370477902468046162157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G034082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F00AtanH2_exact : hsum (-q11EdgeS005G034082F00AtanDown ^ 2) 2 4 = q11EdgeS005G034082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G034082F00AtanDown = N3.frac (14611003623) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14611003623 : Int) * (14611003623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (213481426871319126129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F00AtanDown ^ 2) = (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) := pow_two q11EdgeS005G034082F00AtanDown
  have hBridge8 : (q11EdgeS005G034082F00AtanDown ^ 2) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F00AtanDown ^ 2)) = N3.frac (-213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F00AtanH2 = N3.frac (136030066154458133314902888421418445601065782235771819370477902468046162157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_14fd0bf97ddfb840
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F00AtanH3 = N3.frac (16074310284428016758936255926335802931846424534311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b57111c4212e019
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-213481426871319126129 : Int) * (16074310284428016758936255926335802931846424534311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-3431566695492012602203827157256023530095564730168080977155006297112119 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F00AtanDown ^ 2)) * q11EdgeS005G034082F00AtanH3) = N3.frac (-3431566695492012602203827157256023530095564730168080977155006297112119) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-3431566695492012602203827157256023530095564730168080977155006297112119 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136030066154458133314902888421418445601065782235771819370477902468046162157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082F00AtanDown ^ 2)) * q11EdgeS005G034082F00AtanH3)) = N3.frac (136030066154458133314902888421418445601065782235771819370477902468046162157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136030066154458133314902888421418445601065782235771819370477902468046162157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136030066154458133314902888421418445601065782235771819370477902468046162157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082F00AtanDown ^ 2)) * q11EdgeS005G034082F00AtanH3)) = q11EdgeS005G034082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F00AtanDown ^ 2) 2 3 q11EdgeS005G034082F00AtanH3 q11EdgeS005G034082F00AtanH2 q11EdgeS005G034082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c252bebb4dbcc9b9 : q11EdgeS005G034082F00AtanH1 = N3.frac (822267889151690220751304348587490020925776839319453535836395397336300304460514612348124395061481001) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G034082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F00AtanH1_exact : hsum (-q11EdgeS005G034082F00AtanDown ^ 2) 1 5 = q11EdgeS005G034082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G034082F00AtanDown = N3.frac (14611003623) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14611003623 : Int) * (14611003623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (213481426871319126129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F00AtanDown ^ 2) = (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) := pow_two q11EdgeS005G034082F00AtanDown
  have hBridge8 : (q11EdgeS005G034082F00AtanDown ^ 2) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F00AtanDown ^ 2)) = N3.frac (-213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F00AtanH1 = N3.frac (822267889151690220751304348587490020925776839319453535836395397336300304460514612348124395061481001) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c252bebb4dbcc9b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F00AtanH2 = N3.frac (136030066154458133314902888421418445601065782235771819370477902468046162157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_14fd0bf97ddfb840
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-213481426871319126129 : Int) * (136030066154458133314902888421418445601065782235771819370477902468046162157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-29039892620053656926336095929181065421467262619260197738540558418096655010666470238669469700253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F00AtanDown ^ 2)) * q11EdgeS005G034082F00AtanH2) = N3.frac (-29039892620053656926336095929181065421467262619260197738540558418096655010666470238669469700253) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-29039892620053656926336095929181065421467262619260197738540558418096655010666470238669469700253 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822267889151690220751304348587490020925776839319453535836395397336300304460514612348124395061481001 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082F00AtanDown ^ 2)) * q11EdgeS005G034082F00AtanH2)) = N3.frac (822267889151690220751304348587490020925776839319453535836395397336300304460514612348124395061481001) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822267889151690220751304348587490020925776839319453535836395397336300304460514612348124395061481001 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822267889151690220751304348587490020925776839319453535836395397336300304460514612348124395061481001 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082F00AtanDown ^ 2)) * q11EdgeS005G034082F00AtanH2)) = q11EdgeS005G034082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F00AtanDown ^ 2) 1 4 q11EdgeS005G034082F00AtanH2 q11EdgeS005G034082F00AtanH1 q11EdgeS005G034082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dfa57bf07440edc5 : q11EdgeS005G034082F00AtanH0 = N3.frac (994107690089377616851776937419171304929511338879134303903278055703470008738723577353830005333819760015355206604501166224717) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G034082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F00AtanH0_exact : hsum (-q11EdgeS005G034082F00AtanDown ^ 2) 0 6 = q11EdgeS005G034082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G034082F00AtanDown = N3.frac (14611003623) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14611003623 : Int) * (14611003623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (213481426871319126129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F00AtanDown ^ 2) = (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) := pow_two q11EdgeS005G034082F00AtanDown
  have hBridge8 : (q11EdgeS005G034082F00AtanDown ^ 2) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F00AtanDown ^ 2)) = N3.frac (-213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F00AtanH0 = N3.frac (994107690089377616851776937419171304929511338879134303903278055703470008738723577353830005333819760015355206604501166224717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dfa57bf07440edc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F00AtanH1 = N3.frac (822267889151690220751304348587490020925776839319453535836395397336300304460514612348124395061481001) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c252bebb4dbcc9b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-213481426871319126129 : Int) * (822267889151690220751304348587490020925776839319453535836395397336300304460514612348124395061481001 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-58512974082190165751943801988266687425391360116748536525796564679325737760282578583455679033305087467514605006618725043 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F00AtanDown ^ 2)) * q11EdgeS005G034082F00AtanH1) = N3.frac (-58512974082190165751943801988266687425391360116748536525796564679325737760282578583455679033305087467514605006618725043) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-58512974082190165751943801988266687425391360116748536525796564679325737760282578583455679033305087467514605006618725043 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994107690089377616851776937419171304929511338879134303903278055703470008738723577353830005333819760015355206604501166224717 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082F00AtanDown ^ 2)) * q11EdgeS005G034082F00AtanH1)) = N3.frac (994107690089377616851776937419171304929511338879134303903278055703470008738723577353830005333819760015355206604501166224717) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994107690089377616851776937419171304929511338879134303903278055703470008738723577353830005333819760015355206604501166224717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994107690089377616851776937419171304929511338879134303903278055703470008738723577353830005333819760015355206604501166224717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082F00AtanDown ^ 2)) * q11EdgeS005G034082F00AtanH1)) = q11EdgeS005G034082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F00AtanDown ^ 2) 0 5 q11EdgeS005G034082F00AtanH1 q11EdgeS005G034082F00AtanH0 q11EdgeS005G034082F00AtanH1_exact hBridge33
theorem q11EdgeS005G034082F00AtanP0_exact : (q11EdgeS005G034082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G034082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G034082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_22215a859f5f1d39 : q11EdgeS005G034082F00AtanP1 = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G034082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F00AtanP1_exact : (q11EdgeS005G034082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G034082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G034082F00AtanP1 = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22215a859f5f1d39
  have hBridge2 : q11EdgeS005G034082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F00AtanDown = N3.frac (14611003623) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14611003623 : Int) * (14611003623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (213481426871319126129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F00AtanDown ^ 2) = (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) := pow_two q11EdgeS005G034082F00AtanDown
  have hBridge10 : (q11EdgeS005G034082F00AtanDown ^ 2) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (213481426871319126129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (213481426871319126129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F00AtanP0 * (q11EdgeS005G034082F00AtanDown ^ 2)) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213481426871319126129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (213481426871319126129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F00AtanP0 * (q11EdgeS005G034082F00AtanDown ^ 2)) = q11EdgeS005G034082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F00AtanDown ^ 2) 0 q11EdgeS005G034082F00AtanP0 q11EdgeS005G034082F00AtanP1 q11EdgeS005G034082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_07142e4321196338 : q11EdgeS005G034082F00AtanP2 = N3.frac (45574319619014375853382579466204210524641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G034082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F00AtanP2_exact : (q11EdgeS005G034082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G034082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G034082F00AtanP2 = N3.frac (45574319619014375853382579466204210524641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07142e4321196338
  have hBridge2 : q11EdgeS005G034082F00AtanP1 = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22215a859f5f1d39
  have hBridge3 : q11EdgeS005G034082F00AtanDown = N3.frac (14611003623) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14611003623 : Int) * (14611003623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (213481426871319126129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F00AtanDown ^ 2) = (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) := pow_two q11EdgeS005G034082F00AtanDown
  have hBridge10 : (q11EdgeS005G034082F00AtanDown ^ 2) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213481426871319126129 : Int) * (213481426871319126129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (45574319619014375853382579466204210524641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F00AtanP1 * (q11EdgeS005G034082F00AtanDown ^ 2)) = N3.frac (45574319619014375853382579466204210524641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45574319619014375853382579466204210524641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (45574319619014375853382579466204210524641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F00AtanP1 * (q11EdgeS005G034082F00AtanDown ^ 2)) = q11EdgeS005G034082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F00AtanDown ^ 2) 1 q11EdgeS005G034082F00AtanP1 q11EdgeS005G034082F00AtanP2 q11EdgeS005G034082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6c287082a4eb26a6 : q11EdgeS005G034082F00AtanP3 = N3.frac (9729270780956742016043426168861261439209520821056540741444689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G034082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F00AtanP3_exact : (q11EdgeS005G034082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G034082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G034082F00AtanP3 = N3.frac (9729270780956742016043426168861261439209520821056540741444689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6c287082a4eb26a6
  have hBridge2 : q11EdgeS005G034082F00AtanP2 = N3.frac (45574319619014375853382579466204210524641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07142e4321196338
  have hBridge3 : q11EdgeS005G034082F00AtanDown = N3.frac (14611003623) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14611003623 : Int) * (14611003623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (213481426871319126129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F00AtanDown ^ 2) = (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) := pow_two q11EdgeS005G034082F00AtanDown
  have hBridge10 : (q11EdgeS005G034082F00AtanDown ^ 2) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45574319619014375853382579466204210524641 : Int) * (213481426871319126129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9729270780956742016043426168861261439209520821056540741444689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F00AtanP2 * (q11EdgeS005G034082F00AtanDown ^ 2)) = N3.frac (9729270780956742016043426168861261439209520821056540741444689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9729270780956742016043426168861261439209520821056540741444689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9729270780956742016043426168861261439209520821056540741444689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F00AtanP2 * (q11EdgeS005G034082F00AtanDown ^ 2)) = q11EdgeS005G034082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F00AtanDown ^ 2) 2 q11EdgeS005G034082F00AtanP2 q11EdgeS005G034082F00AtanP3 q11EdgeS005G034082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b7d5c1c4b732ef19 : q11EdgeS005G034082F00AtanP4 = N3.frac (2077018608736078644634707324424074675768585525908485682450525169181786152468178881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G034082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F00AtanP4_exact : (q11EdgeS005G034082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G034082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G034082F00AtanP4 = N3.frac (2077018608736078644634707324424074675768585525908485682450525169181786152468178881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b7d5c1c4b732ef19
  have hBridge2 : q11EdgeS005G034082F00AtanP3 = N3.frac (9729270780956742016043426168861261439209520821056540741444689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6c287082a4eb26a6
  have hBridge3 : q11EdgeS005G034082F00AtanDown = N3.frac (14611003623) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14611003623 : Int) * (14611003623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (213481426871319126129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F00AtanDown ^ 2) = (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) := pow_two q11EdgeS005G034082F00AtanDown
  have hBridge10 : (q11EdgeS005G034082F00AtanDown ^ 2) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9729270780956742016043426168861261439209520821056540741444689 : Int) * (213481426871319126129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2077018608736078644634707324424074675768585525908485682450525169181786152468178881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F00AtanP3 * (q11EdgeS005G034082F00AtanDown ^ 2)) = N3.frac (2077018608736078644634707324424074675768585525908485682450525169181786152468178881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2077018608736078644634707324424074675768585525908485682450525169181786152468178881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2077018608736078644634707324424074675768585525908485682450525169181786152468178881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F00AtanP3 * (q11EdgeS005G034082F00AtanDown ^ 2)) = q11EdgeS005G034082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F00AtanDown ^ 2) 3 q11EdgeS005G034082F00AtanP3 q11EdgeS005G034082F00AtanP4 q11EdgeS005G034082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4e30e5af06067a92 : q11EdgeS005G034082F00AtanP5 = N3.frac (443404896231260165822355978548028010854425728774026420855100921224318742744554039450891085072973081649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G034082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F00AtanP5_exact : (q11EdgeS005G034082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G034082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G034082F00AtanP5 = N3.frac (443404896231260165822355978548028010854425728774026420855100921224318742744554039450891085072973081649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e30e5af06067a92
  have hBridge2 : q11EdgeS005G034082F00AtanP4 = N3.frac (2077018608736078644634707324424074675768585525908485682450525169181786152468178881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b7d5c1c4b732ef19
  have hBridge3 : q11EdgeS005G034082F00AtanDown = N3.frac (14611003623) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14611003623 : Int) * (14611003623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (213481426871319126129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F00AtanDown ^ 2) = (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) := pow_two q11EdgeS005G034082F00AtanDown
  have hBridge10 : (q11EdgeS005G034082F00AtanDown ^ 2) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2077018608736078644634707324424074675768585525908485682450525169181786152468178881 : Int) * (213481426871319126129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (443404896231260165822355978548028010854425728774026420855100921224318742744554039450891085072973081649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F00AtanP4 * (q11EdgeS005G034082F00AtanDown ^ 2)) = N3.frac (443404896231260165822355978548028010854425728774026420855100921224318742744554039450891085072973081649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (443404896231260165822355978548028010854425728774026420855100921224318742744554039450891085072973081649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (443404896231260165822355978548028010854425728774026420855100921224318742744554039450891085072973081649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F00AtanP4 * (q11EdgeS005G034082F00AtanDown ^ 2)) = q11EdgeS005G034082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F00AtanDown ^ 2) 4 q11EdgeS005G034082F00AtanP4 q11EdgeS005G034082F00AtanP5 q11EdgeS005G034082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b8013a954bcfc276 : q11EdgeS005G034082F00AtanP6 = N3.frac (94658709929178612682294550156841273125572719663660744713341755569105346692910825787577270540233018786182453172346846306721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G034082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F00AtanP6_exact : (q11EdgeS005G034082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G034082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G034082F00AtanP6 = N3.frac (94658709929178612682294550156841273125572719663660744713341755569105346692910825787577270540233018786182453172346846306721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b8013a954bcfc276
  have hBridge2 : q11EdgeS005G034082F00AtanP5 = N3.frac (443404896231260165822355978548028010854425728774026420855100921224318742744554039450891085072973081649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e30e5af06067a92
  have hBridge3 : q11EdgeS005G034082F00AtanDown = N3.frac (14611003623) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14611003623 : Int) * (14611003623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (213481426871319126129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F00AtanDown ^ 2) = (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanDown) := pow_two q11EdgeS005G034082F00AtanDown
  have hBridge10 : (q11EdgeS005G034082F00AtanDown ^ 2) = N3.frac (213481426871319126129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (443404896231260165822355978548028010854425728774026420855100921224318742744554039450891085072973081649 : Int) * (213481426871319126129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (94658709929178612682294550156841273125572719663660744713341755569105346692910825787577270540233018786182453172346846306721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F00AtanP5 * (q11EdgeS005G034082F00AtanDown ^ 2)) = N3.frac (94658709929178612682294550156841273125572719663660744713341755569105346692910825787577270540233018786182453172346846306721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94658709929178612682294550156841273125572719663660744713341755569105346692910825787577270540233018786182453172346846306721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (94658709929178612682294550156841273125572719663660744713341755569105346692910825787577270540233018786182453172346846306721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F00AtanP5 * (q11EdgeS005G034082F00AtanDown ^ 2)) = q11EdgeS005G034082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F00AtanDown ^ 2) 5 q11EdgeS005G034082F00AtanP5 q11EdgeS005G034082F00AtanP6 q11EdgeS005G034082F00AtanP5_exact hBridge19
def q11EdgeS005G034082F00AtanSeries : QI := ⟨((228274020128850526796275599879551599876256678200946138644313605185939870179390650540106341216220598530709634791514798754620274978881131078792842398504524170553 : Rat) / (5005 * 2 ^ 520)), ((228274020144474878290608205952856861287154628203171499315907888526156486659387122219054302326481227645723290731432489507652571963414791141531076362481699142343 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G034082F00AtanShifted : QI := ⟨((1076038365100161404833814064879827139010469934434833512212054697809732099975406301307068991367616379322702579497680296916698427266949564339580285068808292883026045800716199401 : Rat) / (477313995361328125 * 2 ^ 520)), ((1076038365101651459108517258755882104241663491864330901738213130310459299364578484962384369835816420462825027602602875802431362314460745304047918482022639375119224216567650839 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G034082F00AtanPositive : QI := ⟨((1497447521393959310888479255451384390972717931905883160249318239319831495544832809771905179908615507480139064174936356909816328292176154185630278404490132196379100198115239401 : Rat) / (477313995361328125 * 2 ^ 520)), ((1497447521395449365171374109323699451233619496551691616653898818540781464569686930075881133202318246693856895685904510948819357266716554227798478002210556884588233254259104279 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G034082F00AtanValue : QI := ⟨((1004961730899 : Rat) / 1099511627776), ((1004961730901 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3aa82076daa0e80d : q11EdgeS005G034082F00AtanSeries.lo = N3.frac (228274020128850526796275599879551599876256678200946138644313605185939870179390650540106341216220598530709634791514798754620274978881131078792842398504524170553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d22647cf401b7ad6 : q11EdgeS005G034082F00AtanSeries.hi = N3.frac (228274020144474878290608205952856861287154628203171499315907888526156486659387122219054302326481227645723290731432489507652571963414791141531076362481699142343) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F00AtanSeries_exact : atser q11EdgeS005G034082F00AtanRatio = q11EdgeS005G034082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G034082F00AtanRatio q11EdgeS005G034082F00AtanDown q11EdgeS005G034082F00AtanUp q11EdgeS005G034082F00AtanH0 q11EdgeS005G034082F00AtanP6 q11EdgeS005G034082F00AtanSeries
    q11EdgeS005G034082F00AtanDown_exact q11EdgeS005G034082F00AtanUp_exact q11EdgeS005G034082F00AtanH0_exact q11EdgeS005G034082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F00AtanDown = N3.frac (14611003623) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082F00AtanUp = N3.frac (1826375453) (137438953472) := by simp only [q11EdgeS005G034082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082F00AtanH0 = N3.frac (994107690089377616851776937419171304929511338879134303903278055703470008738723577353830005333819760015355206604501166224717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dfa57bf07440edc5
  have hBridge7 : q11EdgeS005G034082F00AtanP6 = N3.frac (94658709929178612682294550156841273125572719663660744713341755569105346692910825787577270540233018786182453172346846306721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b8013a954bcfc276
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (14611003623 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G034082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (14611003623 : Int) * (994107690089377616851776937419171304929511338879134303903278055703470008738723577353830005333819760015355206604501166224717 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (14524911061548057553636418686619356205982727931982612073434378713459796111353331849112330960858549838013345459330280067817065319149691 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanH0) = N3.frac (14524911061548057553636418686619356205982727931982612073434378713459796111353331849112330960858549838013345459330280067817065319149691) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14611003623 : Int) * (94658709929178612682294550156841273125572719663660744713341755569105346692910825787577270540233018786182453172346846306721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1383058753723734783315119420294763059873675540955710482449514487057378647398791143998213328255795804749138885640187614800124700250183 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanP6) = N3.frac (1383058753723734783315119420294763059873675540955710482449514487057378647398791143998213328255795804749138885640187614800124700250183) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1383058753723734783315119420294763059873675540955710482449514487057378647398791143998213328255795804749138885640187614800124700250183 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1383058753723734783315119420294763059873675540955710482449514487057378647398791143998213328255795804749138885640187614800124700250183 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanP6) / (13 : Rat)) = N3.frac (1383058753723734783315119420294763059873675540955710482449514487057378647398791143998213328255795804749138885640187614800124700250183) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((14524911061548057553636418686619356205982727931982612073434378713459796111353331849112330960858549838013345459330280067817065319149691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1383058753723734783315119420294763059873675540955710482449514487057378647398791143998213328255795804749138885640187614800124700250183 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (228274020128850526796275599879551599876256678200946138644313605185939870179390650540106341216220598530709634791514798754620274978881131078792842398504524170553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanH0) - ((q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanP6) / (13 : Rat))) = N3.frac (228274020128850526796275599879551599876256678200946138644313605185939870179390650540106341216220598530709634791514798754620274978881131078792842398504524170553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((14524911061548057553636418686619356205982727931982612073434378713459796111353331849112330960858549838013345459330280067817065319149691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1383058753723734783315119420294763059873675540955710482449514487057378647398791143998213328255795804749138885640187614800124700250183 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (228274020128850526796276664834791967152039830842899765611869707916106406076462136666261375397779095599890513415777555717389931815823074023256238494523716811463 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanH0) + ((q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanP6) / (13 : Rat))) = N3.frac (228274020128850526796276664834791967152039830842899765611869707916106406076462136666261375397779095599890513415777555717389931815823074023256238494523716811463) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1826375453 : Int) * 1099511627776 - (14611003623 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G034082F00AtanUp - q11EdgeS005G034082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((228274020128850526796276664834791967152039830842899765611869707916106406076462136666261375397779095599890513415777555717389931815823074023256238494523716811463 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (228274020144474878290608205952856861287154628203171499315907888526156486659387122219054302326481227645723290731432489507652571963414791141531076362481699142343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanH0) + ((q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G034082F00AtanUp - q11EdgeS005G034082F00AtanDown)) = N3.frac (228274020144474878290608205952856861287154628203171499315907888526156486659387122219054302326481227645723290731432489507652571963414791141531076362481699142343) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G034082F00AtanSeries.lo = N3.frac (228274020128850526796275599879551599876256678200946138644313605185939870179390650540106341216220598530709634791514798754620274978881131078792842398504524170553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3aa82076daa0e80d
  have hBridge52 : q11EdgeS005G034082F00AtanSeries.hi = N3.frac (228274020144474878290608205952856861287154628203171499315907888526156486659387122219054302326481227645723290731432489507652571963414791141531076362481699142343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d22647cf401b7ad6
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (228274020128850526796275599879551599876256678200946138644313605185939870179390650540106341216220598530709634791514798754620274978881131078792842398504524170553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (228274020128850526796275599879551599876256678200946138644313605185939870179390650540106341216220598530709634791514798754620274978881131078792842398504524170553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanH0) - ((q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanP6) / (13 : Rat))) = q11EdgeS005G034082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (228274020144474878290608205952856861287154628203171499315907888526156486659387122219054302326481227645723290731432489507652571963414791141531076362481699142343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (228274020144474878290608205952856861287154628203171499315907888526156486659387122219054302326481227645723290731432489507652571963414791141531076362481699142343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanH0) + ((q11EdgeS005G034082F00AtanDown * q11EdgeS005G034082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G034082F00AtanUp - q11EdgeS005G034082F00AtanDown)) = q11EdgeS005G034082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a7d8313e7972a949 : q11EdgeS005G034082F00AtanShifted.lo = N3.frac (1076038365100161404833814064879827139010469934434833512212054697809732099975406301307068991367616379322702579497680296916698427266949564339580285068808292883026045800716199401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_036800d4dc90e9bb : q11EdgeS005G034082F00AtanShifted.hi = N3.frac (1076038365101651459108517258755882104241663491864330901738213130310459299364578484962384369835816420462825027602602875802431362314460745304047918482022639375119224216567650839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F00AtanShifted_exact : atanS q11EdgeS005G034082F00AtanReduced = q11EdgeS005G034082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G034082F00AtanReduced q11EdgeS005G034082F00AtanRatio q11EdgeS005G034082F00AtanIndex q11EdgeS005G034082F00AtanSeries q11EdgeS005G034082F00AtanShifted
    q11EdgeS005G034082F00AtanIndex_exact q11EdgeS005G034082F00AtanRatio_exact q11EdgeS005G034082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082F00AtanSeries.lo = N3.frac (228274020128850526796275599879551599876256678200946138644313605185939870179390650540106341216220598530709634791514798754620274978881131078792842398504524170553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3aa82076daa0e80d
  have hBridge9 : q11EdgeS005G034082F00AtanSeries.hi = N3.frac (228274020144474878290608205952856861287154628203171499315907888526156486659387122219054302326481227645723290731432489507652571963414791141531076362481699142343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d22647cf401b7ad6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (228274020128850526796275599879551599876256678200946138644313605185939870179390650540106341216220598530709634791514798754620274978881131078792842398504524170553 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1076038365100161404833814064879827139010469934434833512212054697809732099975406301307068991367616379322702579497680296916698427266949564339580285068808292883026045800716199401 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G034082F00AtanSeries.lo) = N3.frac (1076038365100161404833814064879827139010469934434833512212054697809732099975406301307068991367616379322702579497680296916698427266949564339580285068808292883026045800716199401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (228274020144474878290608205952856861287154628203171499315907888526156486659387122219054302326481227645723290731432489507652571963414791141531076362481699142343 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1076038365101651459108517258755882104241663491864330901738213130310459299364578484962384369835816420462825027602602875802431362314460745304047918482022639375119224216567650839 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G034082F00AtanSeries.hi) = N3.frac (1076038365101651459108517258755882104241663491864330901738213130310459299364578484962384369835816420462825027602602875802431362314460745304047918482022639375119224216567650839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G034082F00AtanShifted.lo = N3.frac (1076038365100161404833814064879827139010469934434833512212054697809732099975406301307068991367616379322702579497680296916698427266949564339580285068808292883026045800716199401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7d8313e7972a949
  have hBridge21 : q11EdgeS005G034082F00AtanShifted.hi = N3.frac (1076038365101651459108517258755882104241663491864330901738213130310459299364578484962384369835816420462825027602602875802431362314460745304047918482022639375119224216567650839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_036800d4dc90e9bb
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1076038365100161404833814064879827139010469934434833512212054697809732099975406301307068991367616379322702579497680296916698427266949564339580285068808292883026045800716199401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1076038365100161404833814064879827139010469934434833512212054697809732099975406301307068991367616379322702579497680296916698427266949564339580285068808292883026045800716199401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G034082F00AtanSeries.lo) = q11EdgeS005G034082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1076038365101651459108517258755882104241663491864330901738213130310459299364578484962384369835816420462825027602602875802431362314460745304047918482022639375119224216567650839 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1076038365101651459108517258755882104241663491864330901738213130310459299364578484962384369835816420462825027602602875802431362314460745304047918482022639375119224216567650839 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G034082F00AtanSeries.hi) = q11EdgeS005G034082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G034082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_405e79a22c7c98cc : q11EdgeS005G034082F00AtanPositive.lo = N3.frac (1497447521393959310888479255451384390972717931905883160249318239319831495544832809771905179908615507480139064174936356909816328292176154185630278404490132196379100198115239401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73e30e28522ec828 : q11EdgeS005G034082F00AtanPositive.hi = N3.frac (1497447521395449365171374109323699451233619496551691616653898818540781464569686930075881133202318246693856895685904510948819357266716554227798478002210556884588233254259104279) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F00AtanPositive_exact : atanP q11EdgeS005G034082F00AtanMagnitude = q11EdgeS005G034082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G034082F00AtanMagnitude q11EdgeS005G034082F00AtanReduced q11EdgeS005G034082F00AtanShifted q11EdgeS005G034082F00AtanPositive
    q11EdgeS005G034082F00AtanReduced_exact q11EdgeS005G034082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F00AtanMagnitude = N3.frac (109348988110069462996869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 84305063489450000000000 < (109348988110069462996869 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G034082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G034082F00AtanShifted.lo = N3.frac (1076038365100161404833814064879827139010469934434833512212054697809732099975406301307068991367616379322702579497680296916698427266949564339580285068808292883026045800716199401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7d8313e7972a949
  have hBridge24 : q11EdgeS005G034082F00AtanShifted.hi = N3.frac (1076038365101651459108517258755882104241663491864330901738213130310459299364578484962384369835816420462825027602602875802431362314460745304047918482022639375119224216567650839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_036800d4dc90e9bb
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1076038365101651459108517258755882104241663491864330901738213130310459299364578484962384369835816420462825027602602875802431362314460745304047918482022639375119224216567650839 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1497447521393959310888479255451384390972717931905883160249318239319831495544832809771905179908615507480139064174936356909816328292176154185630278404490132196379100198115239401 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082F00AtanShifted.hi) = N3.frac (1497447521393959310888479255451384390972717931905883160249318239319831495544832809771905179908615507480139064174936356909816328292176154185630278404490132196379100198115239401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1076038365100161404833814064879827139010469934434833512212054697809732099975406301307068991367616379322702579497680296916698427266949564339580285068808292883026045800716199401 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1497447521395449365171374109323699451233619496551691616653898818540781464569686930075881133202318246693856895685904510948819357266716554227798478002210556884588233254259104279 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082F00AtanShifted.lo) = N3.frac (1497447521395449365171374109323699451233619496551691616653898818540781464569686930075881133202318246693856895685904510948819357266716554227798478002210556884588233254259104279) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G034082F00AtanPositive.lo = N3.frac (1497447521393959310888479255451384390972717931905883160249318239319831495544832809771905179908615507480139064174936356909816328292176154185630278404490132196379100198115239401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_405e79a22c7c98cc
  have hBridge46 : q11EdgeS005G034082F00AtanPositive.hi = N3.frac (1497447521395449365171374109323699451233619496551691616653898818540781464569686930075881133202318246693856895685904510948819357266716554227798478002210556884588233254259104279) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73e30e28522ec828
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1497447521393959310888479255451384390972717931905883160249318239319831495544832809771905179908615507480139064174936356909816328292176154185630278404490132196379100198115239401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1497447521393959310888479255451384390972717931905883160249318239319831495544832809771905179908615507480139064174936356909816328292176154185630278404490132196379100198115239401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082F00AtanShifted.hi) = q11EdgeS005G034082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1497447521395449365171374109323699451233619496551691616653898818540781464569686930075881133202318246693856895685904510948819357266716554227798478002210556884588233254259104279 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1497447521395449365171374109323699451233619496551691616653898818540781464569686930075881133202318246693856895685904510948819357266716554227798478002210556884588233254259104279 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082F00AtanShifted.lo) = q11EdgeS005G034082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G034082F00AtanValue_exact : atanI q11EdgeS005G034082F00AtanArgument = q11EdgeS005G034082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G034082F00AtanArgument q11EdgeS005G034082F00AtanMagnitude q11EdgeS005G034082F00AtanPositive q11EdgeS005G034082F00AtanValue
    q11EdgeS005G034082F00AtanMagnitude_exact q11EdgeS005G034082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F00AtanArgument = N3.frac (109348988110069462996869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 84305063489450000000000 ≤ (109348988110069462996869 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G034082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082F00AtanPositive.lo = N3.frac (1497447521393959310888479255451384390972717931905883160249318239319831495544832809771905179908615507480139064174936356909816328292176154185630278404490132196379100198115239401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_405e79a22c7c98cc
  have hBridge10 : q11EdgeS005G034082F00AtanPositive.hi = N3.frac (1497447521395449365171374109323699451233619496551691616653898818540781464569686930075881133202318246693856895685904510948819357266716554227798478002210556884588233254259104279) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73e30e28522ec828
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1004961730899 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1497447521393959310888479255451384390972717931905883160249318239319831495544832809771905179908615507480139064174936356909816328292176154185630278404490132196379100198115239401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1480592956985915233769678201397620922659827567263217975515353429032345891077344451027298173943843849911159152268783231006897542987232233426057766464034040015890961025441202176 rfl
  have hInt13 : (1497447521393959310888479255451384390972717931905883160249318239319831495544832809771905179908615507480139064174936356909816328292176154185630278404490132196379100198115239401 : Int) * 1099511627776 < ((1004961730899 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 157739042266103772171923241864592453024601776781335951621033900699769074023195163691778507265271180742859633137060584533215693913983405797133161594448647984109038974558797823 rfl
  have hBridge14 : (rdn q11EdgeS005G034082F00AtanPositive.lo) = N3.frac (1004961730899) 1099511627776 := root129_rdn_cert (1004961730899 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1004961730901 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1497447521395449365171374109323699451233619496551691616653898818540781464569686930075881133202318246693856895685904510948819357266716554227798478002210556884588233254259104279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1480592967794217402430865527118818139993547020124989130162588502874364142341937167028668895879648092638641011985068795458191617924592774275719366300392512886401430671016853503 rfl
  have hInt17 : (1497447521395449365171374109323699451233619496551691616653898818540781464569686930075881133202318246693856895685904510948819357266716554227798478002210556884588233254259104279 : Int) * 1099511627776 ≤ (1004961730901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 157739031457801603510735916143395235690882323919564796973798826857750822758602447690407785329466938015377773420775020081921618976622864947471561758090175113598569328983146496 rfl
  have hBridge18 : (rup q11EdgeS005G034082F00AtanPositive.hi) = N3.frac (1004961730901) 1099511627776 := root129_rup_cert (1004961730901 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G034082F00AtanValue.lo = N3.frac (1004961730899) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G034082F00AtanValue.hi = N3.frac (1004961730901) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1004961730899 : Int) * 1099511627776 = (1004961730899 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G034082F00AtanPositive.lo) = q11EdgeS005G034082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1004961730901 : Int) * 1099511627776 = (1004961730901 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G034082F00AtanPositive.hi) = q11EdgeS005G034082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G034082F00 : EV := ⟨⟨((-53795307769 : Rat) / 137438953472), ((-215181231075 : Rat) / 549755813888)⟩, ⟨((-1523543794123 : Rat) / 2199023255552), ((-1523543794121 : Rat) / 2199023255552)⟩, ⟨((1004961730899 : Rat) / 1099511627776), ((1004961730901 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G034082F00AtU_exact : edge q11EdgeS005G034082F00U q11EdgeS005G034082Y = q11EdgeS005G034082F00 := by
  refine q11Edge082_exact q11EdgeS005G034082F00U q11EdgeS005G034082Y q11EdgeS005G034082F00LogArgument q11EdgeS005G034082F00AtanArgument q11EdgeS005G034082F00LogValue q11EdgeS005G034082F00AtanValue q11EdgeS005G034082F00
    q11EdgeS005G034082F00LogArgument_exact q11EdgeS005G034082F00AtanArgument_exact q11EdgeS005G034082F00LogValue_exact q11EdgeS005G034082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F00U = N3.frac (109348988110069462996869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 276060572069952724405000 ≤ (109348988110069462996869 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G034082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (55212114413990544881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 55212114413990544881 ≤ (16861012697890000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G034082F00LogValue.lo = N3.frac (-1523543794123) (1099511627776) := by simp only [q11EdgeS005G034082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G034082F00LogValue.hi = N3.frac (-1523543794121) (1099511627776) := by simp only [q11EdgeS005G034082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1523543794123 : Int) * (2199023255552 : Int) = (-1523543794123 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F00LogValue.lo) = N3.frac (-1523543794123) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1523543794121 : Int) * (2199023255552 : Int) = (-1523543794121 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F00LogValue.hi) = N3.frac (-1523543794121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G034082F00AtanValue.lo = N3.frac (1004961730899) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G034082F00AtanValue.hi = N3.frac (1004961730901) (1099511627776) := by simp only [q11EdgeS005G034082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1523543794123 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3722567049675 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F00LogValue.lo) - (1 : Rat)) = N3.frac (-3722567049675) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (24282544716912598539992597685862400 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (109348988110069462996869 : Int) * (-3722567049675 : Int) * (24282544716912598539992597685862400 : Int) = (-16282357602153917401102648683698703 : Int) * 276060572069952724405000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F00LogValue.lo) - (1 : Rat))) = N3.frac (-16282357602153917401102648683698703) (24282544716912598539992597685862400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16861012697890000000 : Int) * (1004961730899 : Int) * (474268451502199190234230423552 : Int) = (132380253949855876289868046875 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G034082Y * q11EdgeS005G034082F00AtanValue.lo) = N3.frac (132380253949855876289868046875) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (24282544716912598539992597685862400 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (24282544716912598539992597685862400 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-16282357602153917401102648683698703 : Int) * 474268451502199190234230423552 + (132380253949855876289868046875 : Int) * 24282544716912598539992597685862400) * (24282544716912598539992597685862400 : Int) = (-9504488599921296535061404683698703 : Int) * 24282544716912598539992597685862400 * 474268451502199190234230423552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F00AtanValue.lo)) = N3.frac (-9504488599921296535061404683698703) (24282544716912598539992597685862400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1523543794121 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3722567049673 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F00LogValue.hi) - (1 : Rat)) = N3.frac (-3722567049673) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (109348988110069462996869 : Int) * (-3722567049673 : Int) * (607063617922814963499814942146560000 : Int) = (-407058940053629237051346078166473837 : Int) * 276060572069952724405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F00LogValue.hi) - (1 : Rat))) = N3.frac (-407058940053629237051346078166473837) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (16861012697890000000 : Int) * (1004961730901 : Int) * (474268451502199190234230423552 : Int) = (132380253950119329613272578125 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G034082Y * q11EdgeS005G034082F00AtanValue.hi) = N3.frac (132380253950119329613272578125) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-407058940053629237051346078166473837 : Int) * 474268451502199190234230423552 + (132380253950119329613272578125 : Int) * 607063617922814963499814942146560000) * (607063617922814963499814942146560000 : Int) = (-237612214997476495146357178166473837 : Int) * 607063617922814963499814942146560000 * 474268451502199190234230423552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F00AtanValue.hi)) = N3.frac (-237612214997476495146357178166473837) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (24282544716912598539992597685862400 : Nat) := by decide +kernel
  have hInt79 : (-430362462152 : Int) * 24282544716912598539992597685862400 ≤ (-9504488599921296535061404683698703 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-9504488599921296535061404683698703 : Int) * 1099511627776 < ((-430362462152 : Int)+1) * 24282544716912598539992597685862400 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F00AtanValue.lo))) = N3.frac (-430362462152) 1099511627776 := root129_rdn_cert (-430362462152 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (607063617922814963499814942146560000 : Nat) := by decide +kernel
  have hInt83 : ((-430362462150 : Int)-1) * 607063617922814963499814942146560000 < (-237612214997476495146357178166473837 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-237612214997476495146357178166473837 : Int) * 1099511627776 ≤ (-430362462150 : Int) * 607063617922814963499814942146560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F00AtanValue.hi))) = N3.frac (-430362462150) 1099511627776 := root129_rup_cert (-430362462150 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G034082F00.g.lo = N3.frac (-53795307769) (137438953472) := by simp only [q11EdgeS005G034082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-430362462152 : Int) * 137438953472 = (-53795307769 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F00AtanValue.lo))) = q11EdgeS005G034082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G034082F00.g.hi = N3.frac (-215181231075) (549755813888) := by simp only [q11EdgeS005G034082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-430362462150 : Int) * 549755813888 = (-215181231075 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G034082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F00AtanValue.hi))) = q11EdgeS005G034082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G034082F00.l.lo = N3.frac (-1523543794123) (2199023255552) := by simp only [q11EdgeS005G034082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1523543794123 : Int) * 2199023255552 = (-1523543794123 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F00LogValue.lo) = q11EdgeS005G034082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G034082F00.l.hi = N3.frac (-1523543794121) (2199023255552) := by simp only [q11EdgeS005G034082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1523543794121 : Int) * 2199023255552 = (-1523543794121 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F00LogValue.hi) = q11EdgeS005G034082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G034082F00.a.lo = N3.frac (1004961730899) (1099511627776) := by simp only [q11EdgeS005G034082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1004961730899 : Int) * 1099511627776 = (1004961730899 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G034082F00AtanValue.lo = q11EdgeS005G034082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G034082F00.a.hi = N3.frac (1004961730901) (1099511627776) := by simp only [q11EdgeS005G034082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1004961730901 : Int) * 1099511627776 = (1004961730901 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G034082F00AtanValue.hi = q11EdgeS005G034082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G034082F00_exact : edge (q11EdgeS005G034082X + frequencyEdge 0) q11EdgeS005G034082Y = q11EdgeS005G034082F00 := by
  rw [q11EdgeS005G034082F00U_exact]
  exact q11EdgeS005G034082F00AtU_exact

end Li2Lean.P0.Q11Data
end
