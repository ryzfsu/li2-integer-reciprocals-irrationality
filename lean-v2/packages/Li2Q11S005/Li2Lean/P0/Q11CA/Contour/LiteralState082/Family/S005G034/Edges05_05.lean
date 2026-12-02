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

def q11EdgeS005G034082P05U : Rat := ((-135117149243057766530003 : Rat) / 138030286034976362202500)
def q11EdgeS005G034082P05LogArgument : Rat := ((20033479952060794823325660138447446587499180009 : Rat) / 19052359862897390557324675742920470651006250000)
def q11EdgeS005G034082P05AtanArgument : Rat := ((-135117149243057766530003 : Rat) / 42152531744725000000000)
theorem q11EdgeS005G034082P05U_exact : q11EdgeS005G034082X - pinnedEdge 5 = q11EdgeS005G034082P05U := by
  have hBridge1 : q11EdgeS005G034082X = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (138030286034976362202500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-28681297924906899205631 : Int) * 32 - (28 : Int) * 276060572069952724405000) * (138030286034976362202500 : Int) = (-135117149243057766530003 : Int) * 276060572069952724405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082X - pinnedEdge 5) = N3.frac (-135117149243057766530003) (138030286034976362202500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G034082P05U = N3.frac (-135117149243057766530003) (138030286034976362202500) := by simp only [q11EdgeS005G034082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (138030286034976362202500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (138030286034976362202500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-135117149243057766530003 : Int) * 138030286034976362202500 = (-135117149243057766530003 : Int) * 138030286034976362202500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G034082X - pinnedEdge 5) = q11EdgeS005G034082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G034082P05LogArgument_exact : q11EdgeS005G034082P05U ^ 2 + q11EdgeS005G034082Y ^ 2 = q11EdgeS005G034082P05LogArgument := by
  have hBridge1 : q11EdgeS005G034082P05U = N3.frac (-135117149243057766530003) (138030286034976362202500) := by simp only [q11EdgeS005G034082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (138030286034976362202500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (138030286034976362202500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-135117149243057766530003 : Int) * (-135117149243057766530003 : Int) * (19052359862897390557324675742920470651006250000 : Int) = (18256644019570745970760334513447446587499180009 : Int) * 138030286034976362202500 * 138030286034976362202500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P05U * q11EdgeS005G034082P05U) = N3.frac (18256644019570745970760334513447446587499180009) (19052359862897390557324675742920470651006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P05U ^ 2) = (q11EdgeS005G034082P05U * q11EdgeS005G034082P05U) := pow_two q11EdgeS005G034082P05U
  have hBridge8 : (q11EdgeS005G034082P05U ^ 2) = N3.frac (18256644019570745970760334513447446587499180009) (19052359862897390557324675742920470651006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3048377578063582489171948118867275304161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16861012697890000000 : Int) * (16861012697890000000 : Int) * (3048377578063582489171948118867275304161 : Int) = (284293749198407816410452100000000000000 : Int) * 55212114413990544881 * 55212114413990544881 := by decide +kernel
  have hBridge14 : (q11EdgeS005G034082Y * q11EdgeS005G034082Y) = N3.frac (284293749198407816410452100000000000000) (3048377578063582489171948118867275304161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G034082Y ^ 2) = (q11EdgeS005G034082Y * q11EdgeS005G034082Y) := pow_two q11EdgeS005G034082Y
  have hBridge16 : (q11EdgeS005G034082Y ^ 2) = N3.frac (284293749198407816410452100000000000000) (3048377578063582489171948118867275304161) := hBridge15.trans hBridge14
  have hInt17 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3048377578063582489171948118867275304161 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((18256644019570745970760334513447446587499180009 : Int) * 3048377578063582489171948118867275304161 + (284293749198407816410452100000000000000 : Int) * 19052359862897390557324675742920470651006250000) * (19052359862897390557324675742920470651006250000 : Int) = (20033479952060794823325660138447446587499180009 : Int) * 19052359862897390557324675742920470651006250000 * 3048377578063582489171948118867275304161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G034082P05U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = N3.frac (20033479952060794823325660138447446587499180009) (19052359862897390557324675742920470651006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082P05LogArgument = N3.frac (20033479952060794823325660138447446587499180009) (19052359862897390557324675742920470651006250000) := by simp only [q11EdgeS005G034082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20033479952060794823325660138447446587499180009 : Int) * 19052359862897390557324675742920470651006250000 = (20033479952060794823325660138447446587499180009 : Int) * 19052359862897390557324675742920470651006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G034082P05U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = q11EdgeS005G034082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G034082P05AtanArgument_exact : q11EdgeS005G034082P05U / q11EdgeS005G034082Y = q11EdgeS005G034082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G034082P05U = N3.frac (-135117149243057766530003) (138030286034976362202500) := by simp only [q11EdgeS005G034082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (138030286034976362202500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (42152531744725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16861012697890000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-135117149243057766530003 : Int) * 55212114413990544881 * (42152531744725000000000 : Int) = (-135117149243057766530003 : Int) * 138030286034976362202500 * (16861012697890000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P05U / q11EdgeS005G034082Y) = N3.frac (-135117149243057766530003) (42152531744725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G034082P05AtanArgument = N3.frac (-135117149243057766530003) (42152531744725000000000) := by simp only [q11EdgeS005G034082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (42152531744725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (42152531744725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-135117149243057766530003 : Int) * 42152531744725000000000 = (-135117149243057766530003 : Int) * 42152531744725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082P05U / q11EdgeS005G034082Y) = q11EdgeS005G034082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G034082P05LogK : Int := 0
def q11EdgeS005G034082P05LogDown : Rat := ((289033016259 : Rat) / 274877906944)
def q11EdgeS005G034082P05LogUp : Rat := ((1156132065037 : Rat) / 1099511627776)
def q11EdgeS005G034082P05LogY : Rat := ((14155109315 : Rat) / 563910923203)
theorem q11EdgeS005G034082P05LogK_exact : logRed q11EdgeS005G034082P05LogArgument = q11EdgeS005G034082P05LogK := by
  have hBridge1 : q11EdgeS005G034082P05LogArgument = N3.frac (20033479952060794823325660138447446587499180009) (19052359862897390557324675742920470651006250000) := by simp only [q11EdgeS005G034082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19052359862897390557324675742920470651006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (3611542173390680787846861465597508986357108889 : Int) * 20033479952060794823325660138447446587499180009 + (-3797522104731091815932481958028565904018327588 : Int) * 19052359862897390557324675742920470651006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G034082P05LogArgument.num = (20033479952060794823325660138447446587499180009 : Int) ∧ q11EdgeS005G034082P05LogArgument.den = (19052359862897390557324675742920470651006250000 : Nat) := N3.canonical hInt2 (3611542173390680787846861465597508986357108889) (-3797522104731091815932481958028565904018327588) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 153 ≤ 20033479952060794823325660138447446587499180009 := by decide +kernel
  have hInt6 : (20033479952060794823325660138447446587499180009 : Nat) < 2 ^ (153 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 20033479952060794823325660138447446587499180009 = 153 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 153 ≤ 19052359862897390557324675742920470651006250000 := by decide +kernel
  have hInt9 : (19052359862897390557324675742920470651006250000 : Nat) < 2 ^ (153 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 19052359862897390557324675742920470651006250000 = 153 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20033479952060794823325660138447446587499180009 : Int) * 1 * (19052359862897390557324675742920470651006250000 : Int) = (20033479952060794823325660138447446587499180009 : Int) * 19052359862897390557324675742920470651006250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P05LogArgument / pow2z (0 : Int)) = N3.frac (20033479952060794823325660138447446587499180009) (19052359862897390557324675742920470651006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (19052359862897390557324675742920470651006250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (20033479952060794823325660138447446587499180009 : Int) * 3 ≤ (4 : Int) * 19052359862897390557324675742920470651006250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G034082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (19052359862897390557324675742920470651006250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 19052359862897390557324675742920470651006250000 ≤ (20033479952060794823325660138447446587499180009 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G034082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (153 : Int) - 153 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G034082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G034082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 20033479952060794823325660138447446587499180009 : Int) - (Nat.log2 19052359862897390557324675742920470651006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G034082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G034082P05LogDown_exact : rdn (q11EdgeS005G034082P05LogArgument / pow2z q11EdgeS005G034082P05LogK) = q11EdgeS005G034082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G034082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G034082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P05LogArgument = N3.frac (20033479952060794823325660138447446587499180009) (19052359862897390557324675742920470651006250000) := by simp only [q11EdgeS005G034082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20033479952060794823325660138447446587499180009 : Int) * 1 * (19052359862897390557324675742920470651006250000 : Int) = (20033479952060794823325660138447446587499180009 : Int) * 19052359862897390557324675742920470651006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P05LogArgument / pow2z q11EdgeS005G034082P05LogK) = N3.frac (20033479952060794823325660138447446587499180009) (19052359862897390557324675742920470651006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (19052359862897390557324675742920470651006250000 : Nat) := by decide +kernel
  have hInt17 : (1156132065036 : Int) * 19052359862897390557324675742920470651006250000 ≤ (20033479952060794823325660138447446587499180009 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (20033479952060794823325660138447446587499180009 : Int) * 1099511627776 < ((1156132065036 : Int)+1) * 19052359862897390557324675742920470651006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G034082P05LogArgument / pow2z q11EdgeS005G034082P05LogK)) = N3.frac (1156132065036) 1099511627776 := root129_rdn_cert (1156132065036 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082P05LogDown = N3.frac (289033016259) (274877906944) := by simp only [q11EdgeS005G034082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1156132065036 : Int) * 274877906944 = (289033016259 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G034082P05LogArgument / pow2z q11EdgeS005G034082P05LogK)) = q11EdgeS005G034082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082P05LogUp_exact : rup (q11EdgeS005G034082P05LogArgument / pow2z q11EdgeS005G034082P05LogK) = q11EdgeS005G034082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G034082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G034082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P05LogArgument = N3.frac (20033479952060794823325660138447446587499180009) (19052359862897390557324675742920470651006250000) := by simp only [q11EdgeS005G034082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (19052359862897390557324675742920470651006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20033479952060794823325660138447446587499180009 : Int) * 1 * (19052359862897390557324675742920470651006250000 : Int) = (20033479952060794823325660138447446587499180009 : Int) * 19052359862897390557324675742920470651006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P05LogArgument / pow2z q11EdgeS005G034082P05LogK) = N3.frac (20033479952060794823325660138447446587499180009) (19052359862897390557324675742920470651006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (19052359862897390557324675742920470651006250000 : Nat) := by decide +kernel
  have hInt17 : ((1156132065037 : Int)-1) * 19052359862897390557324675742920470651006250000 < (20033479952060794823325660138447446587499180009 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (20033479952060794823325660138447446587499180009 : Int) * 1099511627776 ≤ (1156132065037 : Int) * 19052359862897390557324675742920470651006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G034082P05LogArgument / pow2z q11EdgeS005G034082P05LogK)) = N3.frac (1156132065037) 1099511627776 := root129_rup_cert (1156132065037 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082P05LogUp = N3.frac (1156132065037) (1099511627776) := by simp only [q11EdgeS005G034082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1156132065037 : Int) * 1099511627776 = (1156132065037 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G034082P05LogArgument / pow2z q11EdgeS005G034082P05LogK)) = q11EdgeS005G034082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082P05LogY_exact : logCoordinate q11EdgeS005G034082P05LogDown = q11EdgeS005G034082P05LogY := by
  have hBridge1 : q11EdgeS005G034082P05LogDown = N3.frac (289033016259) (274877906944) := by simp only [q11EdgeS005G034082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((289033016259 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (14155109315 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082P05LogDown - (1 : Rat)) = N3.frac (14155109315) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((289033016259 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (563910923203 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082P05LogDown + (1 : Rat)) = N3.frac (563910923203) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14155109315 : Int) * 274877906944 * (563910923203 : Int) = (14155109315 : Int) * 274877906944 * (563910923203 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G034082P05LogDown - (1 : Rat)) / (q11EdgeS005G034082P05LogDown + (1 : Rat))) = N3.frac (14155109315) (563910923203) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G034082P05LogDown = ((q11EdgeS005G034082P05LogDown - (1 : Rat)) / (q11EdgeS005G034082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G034082P05LogDown = N3.frac (14155109315) (563910923203) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G034082P05LogY = N3.frac (14155109315) (563910923203) := by simp only [q11EdgeS005G034082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14155109315 : Int) * 563910923203 = (14155109315 : Int) * 563910923203 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G034082P05LogDown = q11EdgeS005G034082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G034082P05LogH0 : Rat := ((2253873547189415703386077363524723570582823597131234598722289920101347637487552026234886090548414633532362866412395059932 : Rat) / 2253400083450896167740253341064475943861190365664657147852734284222339867353337472382661719416281535048042730378004328957)
def q11EdgeS005G034082P05LogH1 : Rat := ((2362981207605899220159998241387522867733423701930200308103040350841189667593966517027668424366631 : Rat) / 7086263408661755245477446164587302709987996317516102280211055688878702261477826333191448517276373)
def q11EdgeS005G034082P05LogH2 : Rat := ((22294194773517010660321420365703797908611171432217063987905590931683659872 : Rat) / 111420802425901649934658081640029108467745109795701926981676040834425229985)
def q11EdgeS005G034082P05LogH3 : Rat := ((10015903158884532727386020260870761909872647554719 : Rat) / 70076961565143478936884252209327872724475761316933)
def q11EdgeS005G034082P05LogH4 : Rat := ((3499754126461733799494324 : Rat) / 31481557401458316614141691)
def q11EdgeS005G034082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082P05LogP1 : Rat := ((200367119719599769225 : Rat) / 317995529307659763779209)
def q11EdgeS005G034082P05LogP2 : Rat := ((40146982664728426703180053418673257100625 : Rat) / 101121156659658699764623740561800682142100665681)
def q11EdgeS005G034082P05LogP3 : Rat := ((8044135281964337236537506844671355341298972464663842603265625 : Rat) / 32156075736190952362094684455996856700647939334978911105822811207626329)
def q11EdgeS005G034082P05LogP4 : Rat := ((1611780217082004805345659162002044135043702054971735143187523877496041981375390625 : Rat) / 10225488324187237006460961276460754271266949953125688716033269392321359684672188070983331193761)
def q11EdgeS005G034082P05LogP5 : Rat := ((322947759717752561844896586273381234781731368404778931118855509013155378856567657679502216844228515625 : Rat) / 3251659572079215249264434835590874377866075563729663994015489587622424051014916987565168426286120541194866854802315049)
def q11EdgeS005G034082P05LogP6 : Rat := ((64708112434543467336356748483772468128193547428572616210206900138515071692830493912073615384959933707410481991914306640625 : Rat) / 1034013206751648498931006000744703306372991969905166601549015140016651284334509857454302847917208522904966117748854538580362587890330494016241)
theorem q11EdgeS005G034082P05LogH6_exact : hsum (q11EdgeS005G034082P05LogY ^ 2) 6 0 = q11EdgeS005G034082P05LogH6 := by
  have hBridge1 : q11EdgeS005G034082P05LogY = N3.frac (14155109315) (563910923203) := by simp only [q11EdgeS005G034082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14155109315 : Int) * (14155109315 : Int) * (317995529307659763779209 : Int) = (200367119719599769225 : Int) * 563910923203 * 563910923203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) = N3.frac (200367119719599769225) (317995529307659763779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P05LogY ^ 2) = (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) := pow_two q11EdgeS005G034082P05LogY
  have hBridge8 : (q11EdgeS005G034082P05LogY ^ 2) = N3.frac (200367119719599769225) (317995529307659763779209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G034082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G034082P05LogH5_exact : hsum (q11EdgeS005G034082P05LogY ^ 2) 5 1 = q11EdgeS005G034082P05LogH5 := by
  have hBridge1 : q11EdgeS005G034082P05LogY = N3.frac (14155109315) (563910923203) := by simp only [q11EdgeS005G034082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14155109315 : Int) * (14155109315 : Int) * (317995529307659763779209 : Int) = (200367119719599769225 : Int) * 563910923203 * 563910923203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) = N3.frac (200367119719599769225) (317995529307659763779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P05LogY ^ 2) = (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) := pow_two q11EdgeS005G034082P05LogY
  have hBridge8 : (q11EdgeS005G034082P05LogY ^ 2) = N3.frac (200367119719599769225) (317995529307659763779209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (200367119719599769225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 317995529307659763779209 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P05LogY ^ 2) * q11EdgeS005G034082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082P05LogY ^ 2) * q11EdgeS005G034082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082P05LogY ^ 2) * q11EdgeS005G034082P05LogH6)) = q11EdgeS005G034082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P05LogY ^ 2) 5 0 q11EdgeS005G034082P05LogH6 q11EdgeS005G034082P05LogH5 q11EdgeS005G034082P05LogH6_exact hBridge32
theorem q11EdgeS005G034082P05LogH4_exact : hsum (q11EdgeS005G034082P05LogY ^ 2) 4 2 = q11EdgeS005G034082P05LogH4 := by
  have hBridge1 : q11EdgeS005G034082P05LogY = N3.frac (14155109315) (563910923203) := by simp only [q11EdgeS005G034082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14155109315 : Int) * (14155109315 : Int) * (317995529307659763779209 : Int) = (200367119719599769225 : Int) * 563910923203 * 563910923203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) = N3.frac (200367119719599769225) (317995529307659763779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P05LogY ^ 2) = (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) := pow_two q11EdgeS005G034082P05LogY
  have hBridge8 : (q11EdgeS005G034082P05LogY ^ 2) = N3.frac (200367119719599769225) (317995529307659763779209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P05LogH4 = N3.frac (3499754126461733799494324) (31481557401458316614141691) := by simp only [q11EdgeS005G034082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3497950822384257401571299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (200367119719599769225 : Int) * (1 : Int) * (3497950822384257401571299 : Int) = (200367119719599769225 : Int) * 317995529307659763779209 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P05LogY ^ 2) * q11EdgeS005G034082P05LogH5) = N3.frac (200367119719599769225) (3497950822384257401571299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3497950822384257401571299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (31481557401458316614141691 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3497950822384257401571299 + (200367119719599769225 : Int) * 9) * (31481557401458316614141691 : Int) = (3499754126461733799494324 : Int) * 9 * 3497950822384257401571299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082P05LogY ^ 2) * q11EdgeS005G034082P05LogH5)) = N3.frac (3499754126461733799494324) (31481557401458316614141691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31481557401458316614141691 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (31481557401458316614141691 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3499754126461733799494324 : Int) * 31481557401458316614141691 = (3499754126461733799494324 : Int) * 31481557401458316614141691 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082P05LogY ^ 2) * q11EdgeS005G034082P05LogH5)) = q11EdgeS005G034082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P05LogY ^ 2) 4 1 q11EdgeS005G034082P05LogH5 q11EdgeS005G034082P05LogH4 q11EdgeS005G034082P05LogH5_exact hBridge32
theorem q11EdgeS005G034082P05LogH3_exact : hsum (q11EdgeS005G034082P05LogY ^ 2) 3 3 = q11EdgeS005G034082P05LogH3 := by
  have hBridge1 : q11EdgeS005G034082P05LogY = N3.frac (14155109315) (563910923203) := by simp only [q11EdgeS005G034082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14155109315 : Int) * (14155109315 : Int) * (317995529307659763779209 : Int) = (200367119719599769225 : Int) * 563910923203 * 563910923203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) = N3.frac (200367119719599769225) (317995529307659763779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P05LogY ^ 2) = (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) := pow_two q11EdgeS005G034082P05LogY
  have hBridge8 : (q11EdgeS005G034082P05LogY ^ 2) = N3.frac (200367119719599769225) (317995529307659763779209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P05LogH3 = N3.frac (10015903158884532727386020260870761909872647554719) (70076961565143478936884252209327872724475761316933) := by simp only [q11EdgeS005G034082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P05LogH4 = N3.frac (3499754126461733799494324) (31481557401458316614141691) := by simp only [q11EdgeS005G034082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (31481557401458316614141691 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10010994509306211276697750315618267532067965902419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (200367119719599769225 : Int) * (3499754126461733799494324 : Int) * (10010994509306211276697750315618267532067965902419 : Int) = (701235654045921526895706464642053972097378900 : Int) * 317995529307659763779209 * 31481557401458316614141691 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P05LogY ^ 2) * q11EdgeS005G034082P05LogH4) = N3.frac (701235654045921526895706464642053972097378900) (10010994509306211276697750315618267532067965902419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10010994509306211276697750315618267532067965902419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (70076961565143478936884252209327872724475761316933 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10010994509306211276697750315618267532067965902419 + (701235654045921526895706464642053972097378900 : Int) * 7) * (70076961565143478936884252209327872724475761316933 : Int) = (10015903158884532727386020260870761909872647554719 : Int) * 7 * 10010994509306211276697750315618267532067965902419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082P05LogY ^ 2) * q11EdgeS005G034082P05LogH4)) = N3.frac (10015903158884532727386020260870761909872647554719) (70076961565143478936884252209327872724475761316933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70076961565143478936884252209327872724475761316933 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (70076961565143478936884252209327872724475761316933 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10015903158884532727386020260870761909872647554719 : Int) * 70076961565143478936884252209327872724475761316933 = (10015903158884532727386020260870761909872647554719 : Int) * 70076961565143478936884252209327872724475761316933 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082P05LogY ^ 2) * q11EdgeS005G034082P05LogH4)) = q11EdgeS005G034082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P05LogY ^ 2) 3 2 q11EdgeS005G034082P05LogH4 q11EdgeS005G034082P05LogH3 q11EdgeS005G034082P05LogH4_exact hBridge32
theorem q11EdgeS005G034082P05LogH2_exact : hsum (q11EdgeS005G034082P05LogY ^ 2) 2 4 = q11EdgeS005G034082P05LogH2 := by
  have hBridge1 : q11EdgeS005G034082P05LogY = N3.frac (14155109315) (563910923203) := by simp only [q11EdgeS005G034082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14155109315 : Int) * (14155109315 : Int) * (317995529307659763779209 : Int) = (200367119719599769225 : Int) * 563910923203 * 563910923203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) = N3.frac (200367119719599769225) (317995529307659763779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P05LogY ^ 2) = (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) := pow_two q11EdgeS005G034082P05LogY
  have hBridge8 : (q11EdgeS005G034082P05LogY ^ 2) = N3.frac (200367119719599769225) (317995529307659763779209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P05LogH2 = N3.frac (22294194773517010660321420365703797908611171432217063987905590931683659872) (111420802425901649934658081640029108467745109795701926981676040834425229985) := by simp only [q11EdgeS005G034082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P05LogH3 = N3.frac (10015903158884532727386020260870761909872647554719) (70076961565143478936884252209327872724475761316933) := by simp only [q11EdgeS005G034082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (70076961565143478936884252209327872724475761316933 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22284160485180329986931616328005821693549021959140385396335208166885045997 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (200367119719599769225 : Int) * (10015903158884532727386020260870761909872647554719 : Int) * (22284160485180329986931616328005821693549021959140385396335208166885045997 : Int) = (2006857667336134677960807539595243012429894615335718314076552959722775 : Int) * 317995529307659763779209 * 70076961565143478936884252209327872724475761316933 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P05LogY ^ 2) * q11EdgeS005G034082P05LogH3) = N3.frac (2006857667336134677960807539595243012429894615335718314076552959722775) (22284160485180329986931616328005821693549021959140385396335208166885045997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22284160485180329986931616328005821693549021959140385396335208166885045997 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (111420802425901649934658081640029108467745109795701926981676040834425229985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22284160485180329986931616328005821693549021959140385396335208166885045997 + (2006857667336134677960807539595243012429894615335718314076552959722775 : Int) * 5) * (111420802425901649934658081640029108467745109795701926981676040834425229985 : Int) = (22294194773517010660321420365703797908611171432217063987905590931683659872 : Int) * 5 * 22284160485180329986931616328005821693549021959140385396335208166885045997 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082P05LogY ^ 2) * q11EdgeS005G034082P05LogH3)) = N3.frac (22294194773517010660321420365703797908611171432217063987905590931683659872) (111420802425901649934658081640029108467745109795701926981676040834425229985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111420802425901649934658081640029108467745109795701926981676040834425229985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (111420802425901649934658081640029108467745109795701926981676040834425229985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22294194773517010660321420365703797908611171432217063987905590931683659872 : Int) * 111420802425901649934658081640029108467745109795701926981676040834425229985 = (22294194773517010660321420365703797908611171432217063987905590931683659872 : Int) * 111420802425901649934658081640029108467745109795701926981676040834425229985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082P05LogY ^ 2) * q11EdgeS005G034082P05LogH3)) = q11EdgeS005G034082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P05LogY ^ 2) 2 3 q11EdgeS005G034082P05LogH3 q11EdgeS005G034082P05LogH2 q11EdgeS005G034082P05LogH3_exact hBridge32
theorem q11EdgeS005G034082P05LogH1_exact : hsum (q11EdgeS005G034082P05LogY ^ 2) 1 5 = q11EdgeS005G034082P05LogH1 := by
  have hBridge1 : q11EdgeS005G034082P05LogY = N3.frac (14155109315) (563910923203) := by simp only [q11EdgeS005G034082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14155109315 : Int) * (14155109315 : Int) * (317995529307659763779209 : Int) = (200367119719599769225 : Int) * 563910923203 * 563910923203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) = N3.frac (200367119719599769225) (317995529307659763779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P05LogY ^ 2) = (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) := pow_two q11EdgeS005G034082P05LogY
  have hBridge8 : (q11EdgeS005G034082P05LogY ^ 2) = N3.frac (200367119719599769225) (317995529307659763779209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P05LogH1 = N3.frac (2362981207605899220159998241387522867733423701930200308103040350841189667593966517027668424366631) (7086263408661755245477446164587302709987996317516102280211055688878702261477826333191448517276373) := by simp only [q11EdgeS005G034082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P05LogH2 = N3.frac (22294194773517010660321420365703797908611171432217063987905590931683659872) (111420802425901649934658081640029108467745109795701926981676040834425229985) := by simp only [q11EdgeS005G034082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (111420802425901649934658081640029108467745109795701926981676040834425229985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7086263408661755245477446164587302709987996317516102280211055688878702261477826333191448517276373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (200367119719599769225 : Int) * (22294194773517010660321420365703797908611171432217063987905590931683659872 : Int) * (7086263408661755245477446164587302709987996317516102280211055688878702261477826333191448517276373 : Int) = (893404718647471667516186525088631070758262758166214699355121214955580434691072630518918607840 : Int) * 317995529307659763779209 * 111420802425901649934658081640029108467745109795701926981676040834425229985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P05LogY ^ 2) * q11EdgeS005G034082P05LogH2) = N3.frac (893404718647471667516186525088631070758262758166214699355121214955580434691072630518918607840) (7086263408661755245477446164587302709987996317516102280211055688878702261477826333191448517276373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7086263408661755245477446164587302709987996317516102280211055688878702261477826333191448517276373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7086263408661755245477446164587302709987996317516102280211055688878702261477826333191448517276373 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7086263408661755245477446164587302709987996317516102280211055688878702261477826333191448517276373 + (893404718647471667516186525088631070758262758166214699355121214955580434691072630518918607840 : Int) * 3) * (7086263408661755245477446164587302709987996317516102280211055688878702261477826333191448517276373 : Int) = (2362981207605899220159998241387522867733423701930200308103040350841189667593966517027668424366631 : Int) * 3 * 7086263408661755245477446164587302709987996317516102280211055688878702261477826333191448517276373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082P05LogY ^ 2) * q11EdgeS005G034082P05LogH2)) = N3.frac (2362981207605899220159998241387522867733423701930200308103040350841189667593966517027668424366631) (7086263408661755245477446164587302709987996317516102280211055688878702261477826333191448517276373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7086263408661755245477446164587302709987996317516102280211055688878702261477826333191448517276373 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7086263408661755245477446164587302709987996317516102280211055688878702261477826333191448517276373 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2362981207605899220159998241387522867733423701930200308103040350841189667593966517027668424366631 : Int) * 7086263408661755245477446164587302709987996317516102280211055688878702261477826333191448517276373 = (2362981207605899220159998241387522867733423701930200308103040350841189667593966517027668424366631 : Int) * 7086263408661755245477446164587302709987996317516102280211055688878702261477826333191448517276373 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082P05LogY ^ 2) * q11EdgeS005G034082P05LogH2)) = q11EdgeS005G034082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P05LogY ^ 2) 1 4 q11EdgeS005G034082P05LogH2 q11EdgeS005G034082P05LogH1 q11EdgeS005G034082P05LogH2_exact hBridge32
theorem q11EdgeS005G034082P05LogH0_exact : hsum (q11EdgeS005G034082P05LogY ^ 2) 0 6 = q11EdgeS005G034082P05LogH0 := by
  have hBridge1 : q11EdgeS005G034082P05LogY = N3.frac (14155109315) (563910923203) := by simp only [q11EdgeS005G034082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14155109315 : Int) * (14155109315 : Int) * (317995529307659763779209 : Int) = (200367119719599769225 : Int) * 563910923203 * 563910923203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) = N3.frac (200367119719599769225) (317995529307659763779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P05LogY ^ 2) = (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) := pow_two q11EdgeS005G034082P05LogY
  have hBridge8 : (q11EdgeS005G034082P05LogY ^ 2) = N3.frac (200367119719599769225) (317995529307659763779209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P05LogH0 = N3.frac (2253873547189415703386077363524723570582823597131234598722289920101347637487552026234886090548414633532362866412395059932) (2253400083450896167740253341064475943861190365664657147852734284222339867353337472382661719416281535048042730378004328957) := by simp only [q11EdgeS005G034082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P05LogH1 = N3.frac (2362981207605899220159998241387522867733423701930200308103040350841189667593966517027668424366631) (7086263408661755245477446164587302709987996317516102280211055688878702261477826333191448517276373) := by simp only [q11EdgeS005G034082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7086263408661755245477446164587302709987996317516102280211055688878702261477826333191448517276373 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2253400083450896167740253341064475943861190365664657147852734284222339867353337472382661719416281535048042730378004328957 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (200367119719599769225 : Int) * (2362981207605899220159998241387522867733423701930200308103040350841189667593966517027668424366631 : Int) * (2253400083450896167740253341064475943861190365664657147852734284222339867353337472382661719416281535048042730378004328957 : Int) = (473463738519535645824022460247626721633231466577450869555635879007770134214553852224371132133098484320136034390730975 : Int) * 317995529307659763779209 * 7086263408661755245477446164587302709987996317516102280211055688878702261477826333191448517276373 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P05LogY ^ 2) * q11EdgeS005G034082P05LogH1) = N3.frac (473463738519535645824022460247626721633231466577450869555635879007770134214553852224371132133098484320136034390730975) (2253400083450896167740253341064475943861190365664657147852734284222339867353337472382661719416281535048042730378004328957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2253400083450896167740253341064475943861190365664657147852734284222339867353337472382661719416281535048042730378004328957 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2253400083450896167740253341064475943861190365664657147852734284222339867353337472382661719416281535048042730378004328957 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2253400083450896167740253341064475943861190365664657147852734284222339867353337472382661719416281535048042730378004328957 + (473463738519535645824022460247626721633231466577450869555635879007770134214553852224371132133098484320136034390730975 : Int) * 1) * (2253400083450896167740253341064475943861190365664657147852734284222339867353337472382661719416281535048042730378004328957 : Int) = (2253873547189415703386077363524723570582823597131234598722289920101347637487552026234886090548414633532362866412395059932 : Int) * 1 * 2253400083450896167740253341064475943861190365664657147852734284222339867353337472382661719416281535048042730378004328957 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082P05LogY ^ 2) * q11EdgeS005G034082P05LogH1)) = N3.frac (2253873547189415703386077363524723570582823597131234598722289920101347637487552026234886090548414633532362866412395059932) (2253400083450896167740253341064475943861190365664657147852734284222339867353337472382661719416281535048042730378004328957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2253400083450896167740253341064475943861190365664657147852734284222339867353337472382661719416281535048042730378004328957 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2253400083450896167740253341064475943861190365664657147852734284222339867353337472382661719416281535048042730378004328957 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2253873547189415703386077363524723570582823597131234598722289920101347637487552026234886090548414633532362866412395059932 : Int) * 2253400083450896167740253341064475943861190365664657147852734284222339867353337472382661719416281535048042730378004328957 = (2253873547189415703386077363524723570582823597131234598722289920101347637487552026234886090548414633532362866412395059932 : Int) * 2253400083450896167740253341064475943861190365664657147852734284222339867353337472382661719416281535048042730378004328957 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082P05LogY ^ 2) * q11EdgeS005G034082P05LogH1)) = q11EdgeS005G034082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P05LogY ^ 2) 0 5 q11EdgeS005G034082P05LogH1 q11EdgeS005G034082P05LogH0 q11EdgeS005G034082P05LogH1_exact hBridge32
theorem q11EdgeS005G034082P05LogP0_exact : (q11EdgeS005G034082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G034082P05LogP0 := by
  have hBridge1 : q11EdgeS005G034082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G034082P05LogP1_exact : (q11EdgeS005G034082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G034082P05LogP1 := by
  have hBridge1 : q11EdgeS005G034082P05LogP1 = N3.frac (200367119719599769225) (317995529307659763779209) := by simp only [q11EdgeS005G034082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P05LogY = N3.frac (14155109315) (563910923203) := by simp only [q11EdgeS005G034082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (14155109315 : Int) * (14155109315 : Int) * (317995529307659763779209 : Int) = (200367119719599769225 : Int) * 563910923203 * 563910923203 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) = N3.frac (200367119719599769225) (317995529307659763779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P05LogY ^ 2) = (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) := pow_two q11EdgeS005G034082P05LogY
  have hBridge10 : (q11EdgeS005G034082P05LogY ^ 2) = N3.frac (200367119719599769225) (317995529307659763779209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (200367119719599769225 : Int) * (317995529307659763779209 : Int) = (200367119719599769225 : Int) * 1 * 317995529307659763779209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P05LogP0 * (q11EdgeS005G034082P05LogY ^ 2)) = N3.frac (200367119719599769225) (317995529307659763779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (200367119719599769225 : Int) * 317995529307659763779209 = (200367119719599769225 : Int) * 317995529307659763779209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P05LogP0 * (q11EdgeS005G034082P05LogY ^ 2)) = q11EdgeS005G034082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P05LogY ^ 2) 0 q11EdgeS005G034082P05LogP0 q11EdgeS005G034082P05LogP1 q11EdgeS005G034082P05LogP0_exact hBridge19
theorem q11EdgeS005G034082P05LogP2_exact : (q11EdgeS005G034082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G034082P05LogP2 := by
  have hBridge1 : q11EdgeS005G034082P05LogP2 = N3.frac (40146982664728426703180053418673257100625) (101121156659658699764623740561800682142100665681) := by simp only [q11EdgeS005G034082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P05LogP1 = N3.frac (200367119719599769225) (317995529307659763779209) := by simp only [q11EdgeS005G034082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P05LogY = N3.frac (14155109315) (563910923203) := by simp only [q11EdgeS005G034082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (14155109315 : Int) * (14155109315 : Int) * (317995529307659763779209 : Int) = (200367119719599769225 : Int) * 563910923203 * 563910923203 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) = N3.frac (200367119719599769225) (317995529307659763779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P05LogY ^ 2) = (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) := pow_two q11EdgeS005G034082P05LogY
  have hBridge10 : (q11EdgeS005G034082P05LogY ^ 2) = N3.frac (200367119719599769225) (317995529307659763779209) := hBridge9.trans hBridge8
  have hInt11 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (101121156659658699764623740561800682142100665681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (200367119719599769225 : Int) * (200367119719599769225 : Int) * (101121156659658699764623740561800682142100665681 : Int) = (40146982664728426703180053418673257100625 : Int) * 317995529307659763779209 * 317995529307659763779209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P05LogP1 * (q11EdgeS005G034082P05LogY ^ 2)) = N3.frac (40146982664728426703180053418673257100625) (101121156659658699764623740561800682142100665681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101121156659658699764623740561800682142100665681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (101121156659658699764623740561800682142100665681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (40146982664728426703180053418673257100625 : Int) * 101121156659658699764623740561800682142100665681 = (40146982664728426703180053418673257100625 : Int) * 101121156659658699764623740561800682142100665681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P05LogP1 * (q11EdgeS005G034082P05LogY ^ 2)) = q11EdgeS005G034082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P05LogY ^ 2) 1 q11EdgeS005G034082P05LogP1 q11EdgeS005G034082P05LogP2 q11EdgeS005G034082P05LogP1_exact hBridge19
theorem q11EdgeS005G034082P05LogP3_exact : (q11EdgeS005G034082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G034082P05LogP3 := by
  have hBridge1 : q11EdgeS005G034082P05LogP3 = N3.frac (8044135281964337236537506844671355341298972464663842603265625) (32156075736190952362094684455996856700647939334978911105822811207626329) := by simp only [q11EdgeS005G034082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P05LogP2 = N3.frac (40146982664728426703180053418673257100625) (101121156659658699764623740561800682142100665681) := by simp only [q11EdgeS005G034082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P05LogY = N3.frac (14155109315) (563910923203) := by simp only [q11EdgeS005G034082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (14155109315 : Int) * (14155109315 : Int) * (317995529307659763779209 : Int) = (200367119719599769225 : Int) * 563910923203 * 563910923203 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) = N3.frac (200367119719599769225) (317995529307659763779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P05LogY ^ 2) = (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) := pow_two q11EdgeS005G034082P05LogY
  have hBridge10 : (q11EdgeS005G034082P05LogY ^ 2) = N3.frac (200367119719599769225) (317995529307659763779209) := hBridge9.trans hBridge8
  have hInt11 : (101121156659658699764623740561800682142100665681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32156075736190952362094684455996856700647939334978911105822811207626329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (40146982664728426703180053418673257100625 : Int) * (200367119719599769225 : Int) * (32156075736190952362094684455996856700647939334978911105822811207626329 : Int) = (8044135281964337236537506844671355341298972464663842603265625 : Int) * 101121156659658699764623740561800682142100665681 * 317995529307659763779209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P05LogP2 * (q11EdgeS005G034082P05LogY ^ 2)) = N3.frac (8044135281964337236537506844671355341298972464663842603265625) (32156075736190952362094684455996856700647939334978911105822811207626329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32156075736190952362094684455996856700647939334978911105822811207626329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (32156075736190952362094684455996856700647939334978911105822811207626329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8044135281964337236537506844671355341298972464663842603265625 : Int) * 32156075736190952362094684455996856700647939334978911105822811207626329 = (8044135281964337236537506844671355341298972464663842603265625 : Int) * 32156075736190952362094684455996856700647939334978911105822811207626329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P05LogP2 * (q11EdgeS005G034082P05LogY ^ 2)) = q11EdgeS005G034082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P05LogY ^ 2) 2 q11EdgeS005G034082P05LogP2 q11EdgeS005G034082P05LogP3 q11EdgeS005G034082P05LogP2_exact hBridge19
theorem q11EdgeS005G034082P05LogP4_exact : (q11EdgeS005G034082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G034082P05LogP4 := by
  have hBridge1 : q11EdgeS005G034082P05LogP4 = N3.frac (1611780217082004805345659162002044135043702054971735143187523877496041981375390625) (10225488324187237006460961276460754271266949953125688716033269392321359684672188070983331193761) := by simp only [q11EdgeS005G034082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P05LogP3 = N3.frac (8044135281964337236537506844671355341298972464663842603265625) (32156075736190952362094684455996856700647939334978911105822811207626329) := by simp only [q11EdgeS005G034082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P05LogY = N3.frac (14155109315) (563910923203) := by simp only [q11EdgeS005G034082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (14155109315 : Int) * (14155109315 : Int) * (317995529307659763779209 : Int) = (200367119719599769225 : Int) * 563910923203 * 563910923203 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) = N3.frac (200367119719599769225) (317995529307659763779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P05LogY ^ 2) = (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) := pow_two q11EdgeS005G034082P05LogY
  have hBridge10 : (q11EdgeS005G034082P05LogY ^ 2) = N3.frac (200367119719599769225) (317995529307659763779209) := hBridge9.trans hBridge8
  have hInt11 : (32156075736190952362094684455996856700647939334978911105822811207626329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10225488324187237006460961276460754271266949953125688716033269392321359684672188070983331193761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8044135281964337236537506844671355341298972464663842603265625 : Int) * (200367119719599769225 : Int) * (10225488324187237006460961276460754271266949953125688716033269392321359684672188070983331193761 : Int) = (1611780217082004805345659162002044135043702054971735143187523877496041981375390625 : Int) * 32156075736190952362094684455996856700647939334978911105822811207626329 * 317995529307659763779209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P05LogP3 * (q11EdgeS005G034082P05LogY ^ 2)) = N3.frac (1611780217082004805345659162002044135043702054971735143187523877496041981375390625) (10225488324187237006460961276460754271266949953125688716033269392321359684672188070983331193761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10225488324187237006460961276460754271266949953125688716033269392321359684672188070983331193761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10225488324187237006460961276460754271266949953125688716033269392321359684672188070983331193761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1611780217082004805345659162002044135043702054971735143187523877496041981375390625 : Int) * 10225488324187237006460961276460754271266949953125688716033269392321359684672188070983331193761 = (1611780217082004805345659162002044135043702054971735143187523877496041981375390625 : Int) * 10225488324187237006460961276460754271266949953125688716033269392321359684672188070983331193761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P05LogP3 * (q11EdgeS005G034082P05LogY ^ 2)) = q11EdgeS005G034082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P05LogY ^ 2) 3 q11EdgeS005G034082P05LogP3 q11EdgeS005G034082P05LogP4 q11EdgeS005G034082P05LogP3_exact hBridge19
theorem q11EdgeS005G034082P05LogP5_exact : (q11EdgeS005G034082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G034082P05LogP5 := by
  have hBridge1 : q11EdgeS005G034082P05LogP5 = N3.frac (322947759717752561844896586273381234781731368404778931118855509013155378856567657679502216844228515625) (3251659572079215249264434835590874377866075563729663994015489587622424051014916987565168426286120541194866854802315049) := by simp only [q11EdgeS005G034082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P05LogP4 = N3.frac (1611780217082004805345659162002044135043702054971735143187523877496041981375390625) (10225488324187237006460961276460754271266949953125688716033269392321359684672188070983331193761) := by simp only [q11EdgeS005G034082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P05LogY = N3.frac (14155109315) (563910923203) := by simp only [q11EdgeS005G034082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (14155109315 : Int) * (14155109315 : Int) * (317995529307659763779209 : Int) = (200367119719599769225 : Int) * 563910923203 * 563910923203 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) = N3.frac (200367119719599769225) (317995529307659763779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P05LogY ^ 2) = (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) := pow_two q11EdgeS005G034082P05LogY
  have hBridge10 : (q11EdgeS005G034082P05LogY ^ 2) = N3.frac (200367119719599769225) (317995529307659763779209) := hBridge9.trans hBridge8
  have hInt11 : (10225488324187237006460961276460754271266949953125688716033269392321359684672188070983331193761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3251659572079215249264434835590874377866075563729663994015489587622424051014916987565168426286120541194866854802315049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1611780217082004805345659162002044135043702054971735143187523877496041981375390625 : Int) * (200367119719599769225 : Int) * (3251659572079215249264434835590874377866075563729663994015489587622424051014916987565168426286120541194866854802315049 : Int) = (322947759717752561844896586273381234781731368404778931118855509013155378856567657679502216844228515625 : Int) * 10225488324187237006460961276460754271266949953125688716033269392321359684672188070983331193761 * 317995529307659763779209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P05LogP4 * (q11EdgeS005G034082P05LogY ^ 2)) = N3.frac (322947759717752561844896586273381234781731368404778931118855509013155378856567657679502216844228515625) (3251659572079215249264434835590874377866075563729663994015489587622424051014916987565168426286120541194866854802315049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3251659572079215249264434835590874377866075563729663994015489587622424051014916987565168426286120541194866854802315049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3251659572079215249264434835590874377866075563729663994015489587622424051014916987565168426286120541194866854802315049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (322947759717752561844896586273381234781731368404778931118855509013155378856567657679502216844228515625 : Int) * 3251659572079215249264434835590874377866075563729663994015489587622424051014916987565168426286120541194866854802315049 = (322947759717752561844896586273381234781731368404778931118855509013155378856567657679502216844228515625 : Int) * 3251659572079215249264434835590874377866075563729663994015489587622424051014916987565168426286120541194866854802315049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P05LogP4 * (q11EdgeS005G034082P05LogY ^ 2)) = q11EdgeS005G034082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P05LogY ^ 2) 4 q11EdgeS005G034082P05LogP4 q11EdgeS005G034082P05LogP5 q11EdgeS005G034082P05LogP4_exact hBridge19
theorem q11EdgeS005G034082P05LogP6_exact : (q11EdgeS005G034082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G034082P05LogP6 := by
  have hBridge1 : q11EdgeS005G034082P05LogP6 = N3.frac (64708112434543467336356748483772468128193547428572616210206900138515071692830493912073615384959933707410481991914306640625) (1034013206751648498931006000744703306372991969905166601549015140016651284334509857454302847917208522904966117748854538580362587890330494016241) := by simp only [q11EdgeS005G034082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P05LogP5 = N3.frac (322947759717752561844896586273381234781731368404778931118855509013155378856567657679502216844228515625) (3251659572079215249264434835590874377866075563729663994015489587622424051014916987565168426286120541194866854802315049) := by simp only [q11EdgeS005G034082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P05LogY = N3.frac (14155109315) (563910923203) := by simp only [q11EdgeS005G034082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (14155109315 : Int) * (14155109315 : Int) * (317995529307659763779209 : Int) = (200367119719599769225 : Int) * 563910923203 * 563910923203 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) = N3.frac (200367119719599769225) (317995529307659763779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P05LogY ^ 2) = (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) := pow_two q11EdgeS005G034082P05LogY
  have hBridge10 : (q11EdgeS005G034082P05LogY ^ 2) = N3.frac (200367119719599769225) (317995529307659763779209) := hBridge9.trans hBridge8
  have hInt11 : (3251659572079215249264434835590874377866075563729663994015489587622424051014916987565168426286120541194866854802315049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1034013206751648498931006000744703306372991969905166601549015140016651284334509857454302847917208522904966117748854538580362587890330494016241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (322947759717752561844896586273381234781731368404778931118855509013155378856567657679502216844228515625 : Int) * (200367119719599769225 : Int) * (1034013206751648498931006000744703306372991969905166601549015140016651284334509857454302847917208522904966117748854538580362587890330494016241 : Int) = (64708112434543467336356748483772468128193547428572616210206900138515071692830493912073615384959933707410481991914306640625 : Int) * 3251659572079215249264434835590874377866075563729663994015489587622424051014916987565168426286120541194866854802315049 * 317995529307659763779209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P05LogP5 * (q11EdgeS005G034082P05LogY ^ 2)) = N3.frac (64708112434543467336356748483772468128193547428572616210206900138515071692830493912073615384959933707410481991914306640625) (1034013206751648498931006000744703306372991969905166601549015140016651284334509857454302847917208522904966117748854538580362587890330494016241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1034013206751648498931006000744703306372991969905166601549015140016651284334509857454302847917208522904966117748854538580362587890330494016241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1034013206751648498931006000744703306372991969905166601549015140016651284334509857454302847917208522904966117748854538580362587890330494016241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (64708112434543467336356748483772468128193547428572616210206900138515071692830493912073615384959933707410481991914306640625 : Int) * 1034013206751648498931006000744703306372991969905166601549015140016651284334509857454302847917208522904966117748854538580362587890330494016241 = (64708112434543467336356748483772468128193547428572616210206900138515071692830493912073615384959933707410481991914306640625 : Int) * 1034013206751648498931006000744703306372991969905166601549015140016651284334509857454302847917208522904966117748854538580362587890330494016241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P05LogP5 * (q11EdgeS005G034082P05LogY ^ 2)) = q11EdgeS005G034082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P05LogY ^ 2) 5 q11EdgeS005G034082P05LogP5 q11EdgeS005G034082P05LogP6 q11EdgeS005G034082P05LogP5_exact hBridge19
def q11EdgeS005G034082P05LogPositive : QI := ⟨((1725336479 : Rat) / 34359738368), ((27605383665 : Rat) / 549755813888)⟩
theorem q11EdgeS005G034082P05LogPositive_exact : logPos q11EdgeS005G034082P05LogArgument q11EdgeS005G034082P05LogK = q11EdgeS005G034082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G034082P05LogArgument q11EdgeS005G034082P05LogK q11EdgeS005G034082P05LogDown q11EdgeS005G034082P05LogUp q11EdgeS005G034082P05LogY q11EdgeS005G034082P05LogH0 q11EdgeS005G034082P05LogP6 q11EdgeS005G034082P05LogPositive
    q11EdgeS005G034082P05LogDown_exact q11EdgeS005G034082P05LogUp_exact q11EdgeS005G034082P05LogY_exact q11EdgeS005G034082P05LogH0_exact q11EdgeS005G034082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P05LogDown = N3.frac (289033016259) (274877906944) := by simp only [q11EdgeS005G034082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082P05LogUp = N3.frac (1156132065037) (1099511627776) := by simp only [q11EdgeS005G034082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082P05LogY = N3.frac (14155109315) (563910923203) := by simp only [q11EdgeS005G034082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G034082P05LogH0 = N3.frac (2253873547189415703386077363524723570582823597131234598722289920101347637487552026234886090548414633532362866412395059932) (2253400083450896167740253341064475943861190365664657147852734284222339867353337472382661719416281535048042730378004328957) := by simp only [q11EdgeS005G034082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082P05LogP6 = N3.frac (64708112434543467336356748483772468128193547428572616210206900138515071692830493912073615384959933707410481991914306640625) (1034013206751648498931006000744703306372991969905166601549015140016651284334509857454302847917208522904966117748854538580362587890330494016241) := by simp only [q11EdgeS005G034082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (289033016259 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G034082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (563910923203 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 563910923203 ≤ (14155109315 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G034082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2253400083450896167740253341064475943861190365664657147852734284222339867353337472382661719416281535048042730378004328957 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1270716921404512100068101007864773860250148659584485964954108259303669071516053094254521286286482670698303777045653234306872376089271 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14155109315 : Int) * (2253873547189415703386077363524723570582823597131234598722289920101347637487552026234886090548414633532362866412395059932 : Int) * (1270716921404512100068101007864773860250148659584485964954108259303669071516053094254521286286482670698303777045653234306872376089271 : Int) = (31903826442652990292407540729739455846756986278754146145824173146157191687453290883104560478285797437596260964314193944303436466580 : Int) * 563910923203 * 2253400083450896167740253341064475943861190365664657147852734284222339867353337472382661719416281535048042730378004328957 := by decide +kernel
  have hBridge21 : (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogH0) = N3.frac (31903826442652990292407540729739455846756986278754146145824173146157191687453290883104560478285797437596260964314193944303436466580) (1270716921404512100068101007864773860250148659584485964954108259303669071516053094254521286286482670698303777045653234306872376089271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1270716921404512100068101007864773860250148659584485964954108259303669071516053094254521286286482670698303777045653234306872376089271 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1270716921404512100068101007864773860250148659584485964954108259303669071516053094254521286286482670698303777045653234306872376089271 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (31903826442652990292407540729739455846756986278754146145824173146157191687453290883104560478285797437596260964314193944303436466580 : Int) * (1270716921404512100068101007864773860250148659584485964954108259303669071516053094254521286286482670698303777045653234306872376089271 : Int) = (63807652885305980584815081459478911693513972557508292291648346292314383374906581766209120956571594875192521928628387888606872933160 : Int) * 1 * 1270716921404512100068101007864773860250148659584485964954108259303669071516053094254521286286482670698303777045653234306872376089271 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogH0)) = N3.frac (63807652885305980584815081459478911693513972557508292291648346292314383374906581766209120956571594875192521928628387888606872933160) (1270716921404512100068101007864773860250148659584485964954108259303669071516053094254521286286482670698303777045653234306872376089271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1034013206751648498931006000744703306372991969905166601549015140016651284334509857454302847917208522904966117748854538580362587890330494016241 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (583091342023416617774332752481478547009120455214528090639027177462214134541589105189559850353745163861999414893191366946608847943718496997481529585739923 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14155109315 : Int) * (64708112434543467336356748483772468128193547428572616210206900138515071692830493912073615384959933707410481991914306640625 : Int) * (583091342023416617774332752481478547009120455214528090639027177462214134541589105189559850353745163861999414893191366946608847943718496997481529585739923 : Int) = (915950405078273562265261648625759789941933097329082536871019690227969481587077743090844024101373668523548598172385956610477294921875 : Int) * 563910923203 * 1034013206751648498931006000744703306372991969905166601549015140016651284334509857454302847917208522904966117748854538580362587890330494016241 := by decide +kernel
  have hBridge31 : (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogP6) = N3.frac (915950405078273562265261648625759789941933097329082536871019690227969481587077743090844024101373668523548598172385956610477294921875) (583091342023416617774332752481478547009120455214528090639027177462214134541589105189559850353745163861999414893191366946608847943718496997481529585739923) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (563910923203 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (14155109315 : Int) * (14155109315 : Int) * (317995529307659763779209 : Int) = (200367119719599769225 : Int) * 563910923203 * 563910923203 := by decide +kernel
  have hBridge36 : (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) = N3.frac (200367119719599769225) (317995529307659763779209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G034082P05LogY ^ 2) = (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogY) := pow_two q11EdgeS005G034082P05LogY
  have hBridge38 : (q11EdgeS005G034082P05LogY ^ 2) = N3.frac (200367119719599769225) (317995529307659763779209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 317995529307659763779209 - (200367119719599769225 : Int) * 1) * (317995529307659763779209 : Int) = (317795162187940164009984 : Int) * 1 * 317995529307659763779209 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G034082P05LogY ^ 2)) = N3.frac (317795162187940164009984) (317995529307659763779209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (583091342023416617774332752481478547009120455214528090639027177462214134541589105189559850353745163861999414893191366946608847943718496997481529585739923 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (317995529307659763779209 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (582723939585435695513893683978116950079815531569383105695155995898141971685745435285078557842394806816695161021524820139116643182399172420648029124558848 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (317795162187940164009984 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (915950405078273562265261648625759789941933097329082536871019690227969481587077743090844024101373668523548598172385956610477294921875 : Int) * 317995529307659763779209 * (582723939585435695513893683978116950079815531569383105695155995898141971685745435285078557842394806816695161021524820139116643182399172420648029124558848 : Int) = (915950405078273562265261648625759789941933097329082536871019690227969481587077743090844024101373668523548598172385956610477294921875 : Int) * 583091342023416617774332752481478547009120455214528090639027177462214134541589105189559850353745163861999414893191366946608847943718496997481529585739923 * (317795162187940164009984 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogP6) / ((1 : Rat) - (q11EdgeS005G034082P05LogY ^ 2))) = N3.frac (915950405078273562265261648625759789941933097329082536871019690227969481587077743090844024101373668523548598172385956610477294921875) (582723939585435695513893683978116950079815531569383105695155995898141971685745435285078557842394806816695161021524820139116643182399172420648029124558848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (582723939585435695513893683978116950079815531569383105695155995898141971685745435285078557842394806816695161021524820139116643182399172420648029124558848 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (291361969792717847756946841989058475039907765784691552847577997949070985842872717642539278921197403408347580510762410069558321591199586210324014562279424 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (915950405078273562265261648625759789941933097329082536871019690227969481587077743090844024101373668523548598172385956610477294921875 : Int) * (291361969792717847756946841989058475039907765784691552847577997949070985842872717642539278921197403408347580510762410069558321591199586210324014562279424 : Int) = (915950405078273562265261648625759789941933097329082536871019690227969481587077743090844024101373668523548598172385956610477294921875 : Int) * 1 * 582723939585435695513893683978116950079815531569383105695155995898141971685745435285078557842394806816695161021524820139116643182399172420648029124558848 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogP6) / ((1 : Rat) - (q11EdgeS005G034082P05LogY ^ 2)))) = N3.frac (915950405078273562265261648625759789941933097329082536871019690227969481587077743090844024101373668523548598172385956610477294921875) (291361969792717847756946841989058475039907765784691552847577997949070985842872717642539278921197403408347580510762410069558321591199586210324014562279424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G034082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G034082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G034082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G034082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1156132065037 : Int) * 274877906944 - (289033016259 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G034082P05LogUp - q11EdgeS005G034082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1156132065036 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (289033016259 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1156132065036 : Int) = (1 : Int) * 1099511627776 * (289033016259 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G034082P05LogUp - q11EdgeS005G034082P05LogDown) / q11EdgeS005G034082P05LogDown) = N3.frac (1) (1156132065036) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1270716921404512100068101007864773860250148659584485964954108259303669071516053094254521286286482670698303777045653234306872376089271 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (291361969792717847756946841989058475039907765784691552847577997949070985842872717642539278921197403408347580510762410069558321591199586210324014562279424 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((63807652885305980584815081459478911693513972557508292291648346292314383374906581766209120956571594875192521928628387888606872933160 : Int) * 291361969792717847756946841989058475039907765784691552847577997949070985842872717642539278921197403408347580510762410069558321591199586210324014562279424 - (915950405078273562265261648625759789941933097329082536871019690227969481587077743090844024101373668523548598172385956610477294921875 : Int) * 1270716921404512100068101007864773860250148659584485964954108259303669071516053094254521286286482670698303777045653234306872376089271) * (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 : Int) = (3379627232919600377767865179786277874875155734115595031567644928461088207700247472837331880704565728210666958718026661393159739135980948553830154473825115 : Int) * 1270716921404512100068101007864773860250148659584485964954108259303669071516053094254521286286482670698303777045653234306872376089271 * 291361969792717847756946841989058475039907765784691552847577997949070985842872717642539278921197403408347580510762410069558321591199586210324014562279424 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogP6) / ((1 : Rat) - (q11EdgeS005G034082P05LogY ^ 2))))) = N3.frac (3379627232919600377767865179786277874875155734115595031567644928461088207700247472837331880704565728210666958718026661393159739135980948553830154473825115) (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G034082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((3379627232919600377767865179786277874875155734115595031567644928461088207700247472837331880704565728210666958718026661393159739135980948553830154473825115 : Int) * 1 + (0 : Int) * 67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944) * (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 : Int) = (3379627232919600377767865179786277874875155734115595031567644928461088207700247472837331880704565728210666958718026661393159739135980948553830154473825115 : Int) * 67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogP6) / ((1 : Rat) - (q11EdgeS005G034082P05LogY ^ 2))))) + ((q11EdgeS005G034082P05LogK : Rat) * L2.lo)) = N3.frac (3379627232919600377767865179786277874875155734115595031567644928461088207700247472837331880704565728210666958718026661393159739135980948553830154473825115) (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1270716921404512100068101007864773860250148659584485964954108259303669071516053094254521286286482670698303777045653234306872376089271 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (291361969792717847756946841989058475039907765784691552847577997949070985842872717642539278921197403408347580510762410069558321591199586210324014562279424 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((63807652885305980584815081459478911693513972557508292291648346292314383374906581766209120956571594875192521928628387888606872933160 : Int) * 291361969792717847756946841989058475039907765784691552847577997949070985842872717642539278921197403408347580510762410069558321591199586210324014562279424 + (915950405078273562265261648625759789941933097329082536871019690227969481587077743090844024101373668523548598172385956610477294921875 : Int) * 1270716921404512100068101007864773860250148659584485964954108259303669071516053094254521286286482670698303777045653234306872376089271) * (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 : Int) = (3379627232919600378191034266932440260641706615780696054520818019427124339734658569722653781197795645518636897852861296251039191491623260507870664727731365 : Int) * 1270716921404512100068101007864773860250148659584485964954108259303669071516053094254521286286482670698303777045653234306872376089271 * 291361969792717847756946841989058475039907765784691552847577997949070985842872717642539278921197403408347580510762410069558321591199586210324014562279424 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogP6) / ((1 : Rat) - (q11EdgeS005G034082P05LogY ^ 2))))) = N3.frac (3379627232919600378191034266932440260641706615780696054520818019427124339734658569722653781197795645518636897852861296251039191491623260507870664727731365) (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1156132065036 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((3379627232919600378191034266932440260641706615780696054520818019427124339734658569722653781197795645518636897852861296251039191491623260507870664727731365 : Int) * 1156132065036 + (1 : Int) * 67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944) * (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 : Int) = (3379627232977815712803366873403147174792147602662936725156056463890579242289887864602313868438571906049157392333074119771938990321539442730262465490197669 : Int) * 67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 * 1156132065036 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogP6) / ((1 : Rat) - (q11EdgeS005G034082P05LogY ^ 2))))) + ((q11EdgeS005G034082P05LogUp - q11EdgeS005G034082P05LogDown) / q11EdgeS005G034082P05LogDown)) = N3.frac (3379627232977815712803366873403147174792147602662936725156056463890579242289887864602313868438571906049157392333074119771938990321539442730262465490197669) (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G034082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((3379627232977815712803366873403147174792147602662936725156056463890579242289887864602313868438571906049157392333074119771938990321539442730262465490197669 : Int) * 1 + (0 : Int) * 67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944) * (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 : Int) = (3379627232977815712803366873403147174792147602662936725156056463890579242289887864602313868438571906049157392333074119771938990321539442730262465490197669 : Int) * 67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogP6) / ((1 : Rat) - (q11EdgeS005G034082P05LogY ^ 2))))) + ((q11EdgeS005G034082P05LogUp - q11EdgeS005G034082P05LogDown) / q11EdgeS005G034082P05LogDown)) + ((q11EdgeS005G034082P05LogK : Rat) * L2.hi)) = N3.frac (3379627232977815712803366873403147174792147602662936725156056463890579242289887864602313868438571906049157392333074119771938990321539442730262465490197669) (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 : Nat) := by decide +kernel
  have hInt113 : (55210767328 : Int) * 67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 ≤ (3379627232919600377767865179786277874875155734115595031567644928461088207700247472837331880704565728210666958718026661393159739135980948553830154473825115 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (3379627232919600377767865179786277874875155734115595031567644928461088207700247472837331880704565728210666958718026661393159739135980948553830154473825115 : Int) * 1099511627776 < ((55210767328 : Int)+1) * 67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogP6) / ((1 : Rat) - (q11EdgeS005G034082P05LogY ^ 2))))) + ((q11EdgeS005G034082P05LogK : Rat) * L2.lo))) = N3.frac (55210767328) 1099511627776 := root129_rdn_cert (55210767328 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 : Nat) := by decide +kernel
  have hInt117 : ((55210767330 : Int)-1) * 67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 < (3379627232977815712803366873403147174792147602662936725156056463890579242289887864602313868438571906049157392333074119771938990321539442730262465490197669 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (3379627232977815712803366873403147174792147602662936725156056463890579242289887864602313868438571906049157392333074119771938990321539442730262465490197669 : Int) * 1099511627776 ≤ (55210767330 : Int) * 67304615022117822831854720499472507734218693896263748707790517526235397729703597775426573430796600187328291097986116726067972287567104414584847363886546944 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogP6) / ((1 : Rat) - (q11EdgeS005G034082P05LogY ^ 2))))) + ((q11EdgeS005G034082P05LogUp - q11EdgeS005G034082P05LogDown) / q11EdgeS005G034082P05LogDown)) + ((q11EdgeS005G034082P05LogK : Rat) * L2.hi))) = N3.frac (55210767330) 1099511627776 := root129_rup_cert (55210767330 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G034082P05LogPositive.lo = N3.frac (1725336479) (34359738368) := by simp only [q11EdgeS005G034082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G034082P05LogPositive.hi = N3.frac (27605383665) (549755813888) := by simp only [q11EdgeS005G034082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (55210767328 : Int) * 34359738368 = (1725336479 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogP6) / ((1 : Rat) - (q11EdgeS005G034082P05LogY ^ 2))))) + ((q11EdgeS005G034082P05LogK : Rat) * L2.lo))) = q11EdgeS005G034082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (55210767330 : Int) * 549755813888 = (27605383665 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P05LogY * q11EdgeS005G034082P05LogP6) / ((1 : Rat) - (q11EdgeS005G034082P05LogY ^ 2))))) + ((q11EdgeS005G034082P05LogUp - q11EdgeS005G034082P05LogDown) / q11EdgeS005G034082P05LogDown)) + ((q11EdgeS005G034082P05LogK : Rat) * L2.hi))) = q11EdgeS005G034082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G034082P05LogValue : QI := ⟨((1725336479 : Rat) / 34359738368), ((27605383665 : Rat) / 549755813888)⟩
theorem q11EdgeS005G034082P05LogValue_exact : logI q11EdgeS005G034082P05LogArgument = q11EdgeS005G034082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G034082P05LogArgument q11EdgeS005G034082P05LogK q11EdgeS005G034082P05LogPositive q11EdgeS005G034082P05LogValue q11EdgeS005G034082P05LogK_exact q11EdgeS005G034082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P05LogArgument = N3.frac (20033479952060794823325660138447446587499180009) (19052359862897390557324675742920470651006250000) := by simp only [q11EdgeS005G034082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (19052359862897390557324675742920470651006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 19052359862897390557324675742920470651006250000 < (20033479952060794823325660138447446587499180009 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G034082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082P05LogPositive.lo = N3.frac (1725336479) (34359738368) := by simp only [q11EdgeS005G034082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G034082P05LogPositive.hi = N3.frac (27605383665) (549755813888) := by simp only [q11EdgeS005G034082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G034082P05LogValue.lo = N3.frac (1725336479) (34359738368) := by simp only [q11EdgeS005G034082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G034082P05LogValue.hi = N3.frac (27605383665) (549755813888) := by simp only [q11EdgeS005G034082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1725336479 : Int) * 34359738368 = (1725336479 : Int) * 34359738368 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082P05LogPositive.lo = q11EdgeS005G034082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (27605383665 : Int) * 549755813888 = (27605383665 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G034082P05LogPositive.hi = q11EdgeS005G034082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G034082P05AtanMagnitude : Rat := ((135117149243057766530003 : Rat) / 42152531744725000000000)
def q11EdgeS005G034082P05AtanReduced : Rat := ((42152531744725000000000 : Rat) / 135117149243057766530003)
def q11EdgeS005G034082P05AtanRatio : Rat := ((33492977735842233469997 : Rat) / 582621128716956066120012)
def q11EdgeS005G034082P05AtanDown : Rat := ((15801829291 : Rat) / 274877906944)
def q11EdgeS005G034082P05AtanUp : Rat := ((63207317165 : Rat) / 1099511627776)
def q11EdgeS005G034082P05AtanIndex : Nat := 1
theorem q11EdgeS005G034082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G034082P05AtanArgument = q11EdgeS005G034082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G034082P05AtanArgument = N3.frac (-135117149243057766530003) (42152531744725000000000) := by simp only [q11EdgeS005G034082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (42152531744725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-135117149243057766530003 : Int) * 1 < (0 : Int) * 42152531744725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G034082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G034082P05AtanArgument) = N3.frac (135117149243057766530003) (42152531744725000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-135117149243057766530003) (42152531744725000000000))
  have hBridge8 : q11EdgeS005G034082P05AtanMagnitude = N3.frac (135117149243057766530003) (42152531744725000000000) := by simp only [q11EdgeS005G034082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (42152531744725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (42152531744725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (135117149243057766530003 : Int) * 42152531744725000000000 = (135117149243057766530003 : Int) * 42152531744725000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G034082P05AtanArgument) = q11EdgeS005G034082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G034082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G034082P05AtanMagnitude = q11EdgeS005G034082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G034082P05AtanMagnitude = N3.frac (135117149243057766530003) (42152531744725000000000) := by simp only [q11EdgeS005G034082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (42152531744725000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 42152531744725000000000 < (135117149243057766530003 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G034082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (42152531744725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (135117149243057766530003 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (135117149243057766530003 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 42152531744725000000000 * (135117149243057766530003 : Int) = (42152531744725000000000 : Int) * 1 * (135117149243057766530003 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G034082P05AtanMagnitude) = N3.frac (42152531744725000000000) (135117149243057766530003) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G034082P05AtanReduced = N3.frac (42152531744725000000000) (135117149243057766530003) := by simp only [q11EdgeS005G034082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (135117149243057766530003 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (135117149243057766530003 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (42152531744725000000000 : Int) * 135117149243057766530003 = (42152531744725000000000 : Int) * 135117149243057766530003 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G034082P05AtanMagnitude) = q11EdgeS005G034082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G034082P05AtanIndex_exact : atIdx q11EdgeS005G034082P05AtanReduced = q11EdgeS005G034082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G034082P05AtanReduced = N3.frac (42152531744725000000000) (135117149243057766530003) := by simp only [q11EdgeS005G034082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (135117149243057766530003 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 135117149243057766530003 ≤ (42152531744725000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (135117149243057766530003 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (42152531744725000000000 : Int) * 8 < (3 : Int) * 135117149243057766530003 := by decide +kernel
  have hBridge25 : q11EdgeS005G034082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G034082P05AtanIndex]
theorem q11EdgeS005G034082P05AtanRatio_exact : (q11EdgeS005G034082P05AtanReduced - (q11EdgeS005G034082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G034082P05AtanReduced * ((q11EdgeS005G034082P05AtanIndex : Rat) / 4)) = q11EdgeS005G034082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G034082P05AtanReduced = N3.frac (42152531744725000000000) (135117149243057766530003) := by simp only [q11EdgeS005G034082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G034082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G034082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G034082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G034082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (135117149243057766530003 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (540468596972231066120012 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((42152531744725000000000 : Int) * 4 - (1 : Int) * 135117149243057766530003) * (540468596972231066120012 : Int) = (33492977735842233469997 : Int) * 135117149243057766530003 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082P05AtanReduced - ((q11EdgeS005G034082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (33492977735842233469997) (540468596972231066120012) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (135117149243057766530003 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (135117149243057766530003 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42152531744725000000000 : Int) * (1 : Int) * (135117149243057766530003 : Int) = (10538132936181250000000 : Int) * 135117149243057766530003 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P05AtanReduced * ((q11EdgeS005G034082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (10538132936181250000000) (135117149243057766530003) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (135117149243057766530003 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (135117149243057766530003 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 135117149243057766530003 + (10538132936181250000000 : Int) * 1) * (135117149243057766530003 : Int) = (145655282179239016530003 : Int) * 1 * 135117149243057766530003 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G034082P05AtanReduced * ((q11EdgeS005G034082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (145655282179239016530003) (135117149243057766530003) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (540468596972231066120012 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (135117149243057766530003 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (582621128716956066120012 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (145655282179239016530003 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (33492977735842233469997 : Int) * 135117149243057766530003 * (582621128716956066120012 : Int) = (33492977735842233469997 : Int) * 540468596972231066120012 * (145655282179239016530003 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G034082P05AtanReduced - ((q11EdgeS005G034082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082P05AtanReduced * ((q11EdgeS005G034082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (33492977735842233469997) (582621128716956066120012) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G034082P05AtanRatio = N3.frac (33492977735842233469997) (582621128716956066120012) := by simp only [q11EdgeS005G034082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (582621128716956066120012 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (582621128716956066120012 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (33492977735842233469997 : Int) * 582621128716956066120012 = (33492977735842233469997 : Int) * 582621128716956066120012 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G034082P05AtanReduced - ((q11EdgeS005G034082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082P05AtanReduced * ((q11EdgeS005G034082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G034082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G034082P05AtanDown_exact : rdn q11EdgeS005G034082P05AtanRatio = q11EdgeS005G034082P05AtanDown := by
  have hBridge1 : q11EdgeS005G034082P05AtanRatio = N3.frac (33492977735842233469997) (582621128716956066120012) := by simp only [q11EdgeS005G034082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (582621128716956066120012 : Nat) := by decide +kernel
  have hInt3 : (63207317164 : Int) * 582621128716956066120012 ≤ (33492977735842233469997 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (33492977735842233469997 : Int) * 1099511627776 < ((63207317164 : Int)+1) * 582621128716956066120012 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G034082P05AtanRatio) = N3.frac (63207317164) 1099511627776 := root129_rdn_cert (63207317164 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082P05AtanDown = N3.frac (15801829291) (274877906944) := by simp only [q11EdgeS005G034082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (63207317164 : Int) * 274877906944 = (15801829291 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G034082P05AtanRatio) = q11EdgeS005G034082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G034082P05AtanUp_exact : rup q11EdgeS005G034082P05AtanRatio = q11EdgeS005G034082P05AtanUp := by
  have hBridge1 : q11EdgeS005G034082P05AtanRatio = N3.frac (33492977735842233469997) (582621128716956066120012) := by simp only [q11EdgeS005G034082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (582621128716956066120012 : Nat) := by decide +kernel
  have hInt3 : ((63207317165 : Int)-1) * 582621128716956066120012 < (33492977735842233469997 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (33492977735842233469997 : Int) * 1099511627776 ≤ (63207317165 : Int) * 582621128716956066120012 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G034082P05AtanRatio) = N3.frac (63207317165) 1099511627776 := root129_rup_cert (63207317165 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082P05AtanUp = N3.frac (63207317165) (1099511627776) := by simp only [q11EdgeS005G034082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (63207317165 : Int) * 1099511627776 = (63207317165 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G034082P05AtanRatio) = q11EdgeS005G034082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G034082P05AtanH0 : Rat := ((8523615830724884876340802003658089197036982574735561393619536605147075554539081749237640740022914440469727493103542973 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G034082P05AtanH1 : Rat := ((37569957948558265625380805876655510373763557602447611653963387023956611914712912595144932470107 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G034082P05AtanH2 : Rat := ((298228063828796513072083845660295647880525968818949344040069976101097933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G034082P05AtanH3 : Rat := ((563741283555701631721016978585847538253441353615 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G034082P05AtanH4 : Rat := ((828889220704580407546367 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G034082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082P05AtanP1 : Rat := ((249697808941905562681 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G034082P05AtanP2 : Rat := ((62348995790388373576090695505411219907761 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G034082P05AtanP3 : Rat := ((15568407638588070313176029221604772467886876655398253623867241 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G034082P05AtanP4 : Rat := ((3887397276069867129021402871484717619747045145979280856066241976441148965348033121 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G034082P05AtanP5 : Rat := ((970674582321377795649072376524450191707616766948301998286828443815747558677773789513378875832129557401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G034082P05AtanP6 : Rat := ((242375316401247375755007317437524821700527836585558949400191254626715164686378792506384677548819713673241099870280392952081 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G034082P05AtanH6_exact : hsum (-q11EdgeS005G034082P05AtanDown ^ 2) 6 0 = q11EdgeS005G034082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G034082P05AtanDown = N3.frac (15801829291) (274877906944) := by simp only [q11EdgeS005G034082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15801829291 : Int) * (15801829291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (249697808941905562681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P05AtanDown ^ 2) = (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) := pow_two q11EdgeS005G034082P05AtanDown
  have hBridge8 : (q11EdgeS005G034082P05AtanDown ^ 2) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P05AtanDown ^ 2)) = N3.frac (-249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G034082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G034082P05AtanH5_exact : hsum (-q11EdgeS005G034082P05AtanDown ^ 2) 5 1 = q11EdgeS005G034082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G034082P05AtanDown = N3.frac (15801829291) (274877906944) := by simp only [q11EdgeS005G034082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15801829291 : Int) * (15801829291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (249697808941905562681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P05AtanDown ^ 2) = (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) := pow_two q11EdgeS005G034082P05AtanDown
  have hBridge8 : (q11EdgeS005G034082P05AtanDown ^ 2) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P05AtanDown ^ 2)) = N3.frac (-249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-249697808941905562681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P05AtanDown ^ 2)) * q11EdgeS005G034082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082P05AtanDown ^ 2)) * q11EdgeS005G034082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082P05AtanDown ^ 2)) * q11EdgeS005G034082P05AtanH6)) = q11EdgeS005G034082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P05AtanDown ^ 2) 5 0 q11EdgeS005G034082P05AtanH6 q11EdgeS005G034082P05AtanH5 q11EdgeS005G034082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cac3f6f8b8791868 : q11EdgeS005G034082P05AtanH4 = N3.frac (828889220704580407546367) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G034082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P05AtanH4_exact : hsum (-q11EdgeS005G034082P05AtanDown ^ 2) 4 2 = q11EdgeS005G034082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G034082P05AtanDown = N3.frac (15801829291) (274877906944) := by simp only [q11EdgeS005G034082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15801829291 : Int) * (15801829291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (249697808941905562681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P05AtanDown ^ 2) = (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) := pow_two q11EdgeS005G034082P05AtanDown
  have hBridge8 : (q11EdgeS005G034082P05AtanDown ^ 2) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P05AtanDown ^ 2)) = N3.frac (-249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P05AtanH4 = N3.frac (828889220704580407546367) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cac3f6f8b8791868
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-249697808941905562681 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-249697808941905562681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P05AtanDown ^ 2)) * q11EdgeS005G034082P05AtanH5) = N3.frac (-249697808941905562681) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-249697808941905562681 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828889220704580407546367 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082P05AtanDown ^ 2)) * q11EdgeS005G034082P05AtanH5)) = N3.frac (828889220704580407546367) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828889220704580407546367 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828889220704580407546367 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082P05AtanDown ^ 2)) * q11EdgeS005G034082P05AtanH5)) = q11EdgeS005G034082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P05AtanDown ^ 2) 4 1 q11EdgeS005G034082P05AtanH5 q11EdgeS005G034082P05AtanH4 q11EdgeS005G034082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_75361a85a0cfa85a : q11EdgeS005G034082P05AtanH3 = N3.frac (563741283555701631721016978585847538253441353615) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G034082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P05AtanH3_exact : hsum (-q11EdgeS005G034082P05AtanDown ^ 2) 3 3 = q11EdgeS005G034082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G034082P05AtanDown = N3.frac (15801829291) (274877906944) := by simp only [q11EdgeS005G034082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15801829291 : Int) * (15801829291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (249697808941905562681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P05AtanDown ^ 2) = (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) := pow_two q11EdgeS005G034082P05AtanDown
  have hBridge8 : (q11EdgeS005G034082P05AtanDown ^ 2) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P05AtanDown ^ 2)) = N3.frac (-249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P05AtanH3 = N3.frac (563741283555701631721016978585847538253441353615) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_75361a85a0cfa85a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P05AtanH4 = N3.frac (828889220704580407546367) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cac3f6f8b8791868
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-249697808941905562681 : Int) * (828889220704580407546367 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-206971822265497311152037902307505107732329927 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P05AtanDown ^ 2)) * q11EdgeS005G034082P05AtanH4) = N3.frac (-206971822265497311152037902307505107732329927) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-206971822265497311152037902307505107732329927 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563741283555701631721016978585847538253441353615 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082P05AtanDown ^ 2)) * q11EdgeS005G034082P05AtanH4)) = N3.frac (563741283555701631721016978585847538253441353615) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563741283555701631721016978585847538253441353615 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563741283555701631721016978585847538253441353615 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082P05AtanDown ^ 2)) * q11EdgeS005G034082P05AtanH4)) = q11EdgeS005G034082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P05AtanDown ^ 2) 3 2 q11EdgeS005G034082P05AtanH4 q11EdgeS005G034082P05AtanH3 q11EdgeS005G034082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_71470a9d5bede8a4 : q11EdgeS005G034082P05AtanH2 = N3.frac (298228063828796513072083845660295647880525968818949344040069976101097933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G034082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P05AtanH2_exact : hsum (-q11EdgeS005G034082P05AtanDown ^ 2) 2 4 = q11EdgeS005G034082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G034082P05AtanDown = N3.frac (15801829291) (274877906944) := by simp only [q11EdgeS005G034082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15801829291 : Int) * (15801829291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (249697808941905562681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P05AtanDown ^ 2) = (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) := pow_two q11EdgeS005G034082P05AtanDown
  have hBridge8 : (q11EdgeS005G034082P05AtanDown ^ 2) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P05AtanDown ^ 2)) = N3.frac (-249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P05AtanH2 = N3.frac (298228063828796513072083845660295647880525968818949344040069976101097933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_71470a9d5bede8a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P05AtanH3 = N3.frac (563741283555701631721016978585847538253441353615) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_75361a85a0cfa85a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-249697808941905562681 : Int) * (563741283555701631721016978585847538253441353615 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-140764963313956194236803524915603405752537707636104726081370868441815 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P05AtanDown ^ 2)) * q11EdgeS005G034082P05AtanH3) = N3.frac (-140764963313956194236803524915603405752537707636104726081370868441815) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-140764963313956194236803524915603405752537707636104726081370868441815 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298228063828796513072083845660295647880525968818949344040069976101097933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082P05AtanDown ^ 2)) * q11EdgeS005G034082P05AtanH3)) = N3.frac (298228063828796513072083845660295647880525968818949344040069976101097933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298228063828796513072083845660295647880525968818949344040069976101097933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298228063828796513072083845660295647880525968818949344040069976101097933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082P05AtanDown ^ 2)) * q11EdgeS005G034082P05AtanH3)) = q11EdgeS005G034082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P05AtanDown ^ 2) 2 3 q11EdgeS005G034082P05AtanH3 q11EdgeS005G034082P05AtanH2 q11EdgeS005G034082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_16cbeb4825e7e87f : q11EdgeS005G034082P05AtanH1 = N3.frac (37569957948558265625380805876655510373763557602447611653963387023956611914712912595144932470107) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G034082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P05AtanH1_exact : hsum (-q11EdgeS005G034082P05AtanDown ^ 2) 1 5 = q11EdgeS005G034082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G034082P05AtanDown = N3.frac (15801829291) (274877906944) := by simp only [q11EdgeS005G034082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15801829291 : Int) * (15801829291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (249697808941905562681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P05AtanDown ^ 2) = (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) := pow_two q11EdgeS005G034082P05AtanDown
  have hBridge8 : (q11EdgeS005G034082P05AtanDown ^ 2) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P05AtanDown ^ 2)) = N3.frac (-249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P05AtanH1 = N3.frac (37569957948558265625380805876655510373763557602447611653963387023956611914712912595144932470107) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_16cbeb4825e7e87f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P05AtanH2 = N3.frac (298228063828796513072083845660295647880525968818949344040069976101097933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_71470a9d5bede8a4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-249697808941905562681 : Int) * (298228063828796513072083845660295647880525968818949344040069976101097933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-74466894103037248860070445149798042467578312498890257792488480112354504913549735124251038373 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P05AtanDown ^ 2)) * q11EdgeS005G034082P05AtanH2) = N3.frac (-74466894103037248860070445149798042467578312498890257792488480112354504913549735124251038373) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-74466894103037248860070445149798042467578312498890257792488480112354504913549735124251038373 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37569957948558265625380805876655510373763557602447611653963387023956611914712912595144932470107 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082P05AtanDown ^ 2)) * q11EdgeS005G034082P05AtanH2)) = N3.frac (37569957948558265625380805876655510373763557602447611653963387023956611914712912595144932470107) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37569957948558265625380805876655510373763557602447611653963387023956611914712912595144932470107 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37569957948558265625380805876655510373763557602447611653963387023956611914712912595144932470107 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082P05AtanDown ^ 2)) * q11EdgeS005G034082P05AtanH2)) = q11EdgeS005G034082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P05AtanDown ^ 2) 1 4 q11EdgeS005G034082P05AtanH2 q11EdgeS005G034082P05AtanH1 q11EdgeS005G034082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_87feb48aaa145623 : q11EdgeS005G034082P05AtanH0 = N3.frac (8523615830724884876340802003658089197036982574735561393619536605147075554539081749237640740022914440469727493103542973) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G034082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P05AtanH0_exact : hsum (-q11EdgeS005G034082P05AtanDown ^ 2) 0 6 = q11EdgeS005G034082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G034082P05AtanDown = N3.frac (15801829291) (274877906944) := by simp only [q11EdgeS005G034082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15801829291 : Int) * (15801829291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (249697808941905562681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P05AtanDown ^ 2) = (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) := pow_two q11EdgeS005G034082P05AtanDown
  have hBridge8 : (q11EdgeS005G034082P05AtanDown ^ 2) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P05AtanDown ^ 2)) = N3.frac (-249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P05AtanH0 = N3.frac (8523615830724884876340802003658089197036982574735561393619536605147075554539081749237640740022914440469727493103542973) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_87feb48aaa145623
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P05AtanH1 = N3.frac (37569957948558265625380805876655510373763557602447611653963387023956611914712912595144932470107) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_16cbeb4825e7e87f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-249697808941905562681 : Int) * (37569957948558265625380805876655510373763557602447611653963387023956611914712912595144932470107 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-9381136181794528068377618029262167625598461024611900408015685209888566600782923796761295800600102992457881047276867 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P05AtanDown ^ 2)) * q11EdgeS005G034082P05AtanH1) = N3.frac (-9381136181794528068377618029262167625598461024611900408015685209888566600782923796761295800600102992457881047276867) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-9381136181794528068377618029262167625598461024611900408015685209888566600782923796761295800600102992457881047276867 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8523615830724884876340802003658089197036982574735561393619536605147075554539081749237640740022914440469727493103542973 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082P05AtanDown ^ 2)) * q11EdgeS005G034082P05AtanH1)) = N3.frac (8523615830724884876340802003658089197036982574735561393619536605147075554539081749237640740022914440469727493103542973) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8523615830724884876340802003658089197036982574735561393619536605147075554539081749237640740022914440469727493103542973 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8523615830724884876340802003658089197036982574735561393619536605147075554539081749237640740022914440469727493103542973 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082P05AtanDown ^ 2)) * q11EdgeS005G034082P05AtanH1)) = q11EdgeS005G034082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P05AtanDown ^ 2) 0 5 q11EdgeS005G034082P05AtanH1 q11EdgeS005G034082P05AtanH0 q11EdgeS005G034082P05AtanH1_exact hBridge33
theorem q11EdgeS005G034082P05AtanP0_exact : (q11EdgeS005G034082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G034082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G034082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b2b18f37c9c5edce : q11EdgeS005G034082P05AtanP1 = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G034082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P05AtanP1_exact : (q11EdgeS005G034082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G034082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G034082P05AtanP1 = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b2b18f37c9c5edce
  have hBridge2 : q11EdgeS005G034082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P05AtanDown = N3.frac (15801829291) (274877906944) := by simp only [q11EdgeS005G034082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15801829291 : Int) * (15801829291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (249697808941905562681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P05AtanDown ^ 2) = (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) := pow_two q11EdgeS005G034082P05AtanDown
  have hBridge10 : (q11EdgeS005G034082P05AtanDown ^ 2) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (249697808941905562681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (249697808941905562681 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P05AtanP0 * (q11EdgeS005G034082P05AtanDown ^ 2)) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (249697808941905562681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (249697808941905562681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P05AtanP0 * (q11EdgeS005G034082P05AtanDown ^ 2)) = q11EdgeS005G034082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P05AtanDown ^ 2) 0 q11EdgeS005G034082P05AtanP0 q11EdgeS005G034082P05AtanP1 q11EdgeS005G034082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fbfd724cdfb59c28 : q11EdgeS005G034082P05AtanP2 = N3.frac (62348995790388373576090695505411219907761) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G034082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P05AtanP2_exact : (q11EdgeS005G034082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G034082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G034082P05AtanP2 = N3.frac (62348995790388373576090695505411219907761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fbfd724cdfb59c28
  have hBridge2 : q11EdgeS005G034082P05AtanP1 = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b2b18f37c9c5edce
  have hBridge3 : q11EdgeS005G034082P05AtanDown = N3.frac (15801829291) (274877906944) := by simp only [q11EdgeS005G034082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15801829291 : Int) * (15801829291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (249697808941905562681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P05AtanDown ^ 2) = (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) := pow_two q11EdgeS005G034082P05AtanDown
  have hBridge10 : (q11EdgeS005G034082P05AtanDown ^ 2) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (249697808941905562681 : Int) * (249697808941905562681 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (62348995790388373576090695505411219907761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P05AtanP1 * (q11EdgeS005G034082P05AtanDown ^ 2)) = N3.frac (62348995790388373576090695505411219907761) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62348995790388373576090695505411219907761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (62348995790388373576090695505411219907761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P05AtanP1 * (q11EdgeS005G034082P05AtanDown ^ 2)) = q11EdgeS005G034082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P05AtanDown ^ 2) 1 q11EdgeS005G034082P05AtanP1 q11EdgeS005G034082P05AtanP2 q11EdgeS005G034082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3dbd80868fc94fa3 : q11EdgeS005G034082P05AtanP3 = N3.frac (15568407638588070313176029221604772467886876655398253623867241) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G034082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P05AtanP3_exact : (q11EdgeS005G034082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G034082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G034082P05AtanP3 = N3.frac (15568407638588070313176029221604772467886876655398253623867241) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3dbd80868fc94fa3
  have hBridge2 : q11EdgeS005G034082P05AtanP2 = N3.frac (62348995790388373576090695505411219907761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fbfd724cdfb59c28
  have hBridge3 : q11EdgeS005G034082P05AtanDown = N3.frac (15801829291) (274877906944) := by simp only [q11EdgeS005G034082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15801829291 : Int) * (15801829291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (249697808941905562681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P05AtanDown ^ 2) = (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) := pow_two q11EdgeS005G034082P05AtanDown
  have hBridge10 : (q11EdgeS005G034082P05AtanDown ^ 2) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62348995790388373576090695505411219907761 : Int) * (249697808941905562681 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (15568407638588070313176029221604772467886876655398253623867241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P05AtanP2 * (q11EdgeS005G034082P05AtanDown ^ 2)) = N3.frac (15568407638588070313176029221604772467886876655398253623867241) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15568407638588070313176029221604772467886876655398253623867241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (15568407638588070313176029221604772467886876655398253623867241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P05AtanP2 * (q11EdgeS005G034082P05AtanDown ^ 2)) = q11EdgeS005G034082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P05AtanDown ^ 2) 2 q11EdgeS005G034082P05AtanP2 q11EdgeS005G034082P05AtanP3 q11EdgeS005G034082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_61368fa3bb00a755 : q11EdgeS005G034082P05AtanP4 = N3.frac (3887397276069867129021402871484717619747045145979280856066241976441148965348033121) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G034082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P05AtanP4_exact : (q11EdgeS005G034082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G034082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G034082P05AtanP4 = N3.frac (3887397276069867129021402871484717619747045145979280856066241976441148965348033121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_61368fa3bb00a755
  have hBridge2 : q11EdgeS005G034082P05AtanP3 = N3.frac (15568407638588070313176029221604772467886876655398253623867241) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3dbd80868fc94fa3
  have hBridge3 : q11EdgeS005G034082P05AtanDown = N3.frac (15801829291) (274877906944) := by simp only [q11EdgeS005G034082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15801829291 : Int) * (15801829291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (249697808941905562681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P05AtanDown ^ 2) = (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) := pow_two q11EdgeS005G034082P05AtanDown
  have hBridge10 : (q11EdgeS005G034082P05AtanDown ^ 2) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15568407638588070313176029221604772467886876655398253623867241 : Int) * (249697808941905562681 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (3887397276069867129021402871484717619747045145979280856066241976441148965348033121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P05AtanP3 * (q11EdgeS005G034082P05AtanDown ^ 2)) = N3.frac (3887397276069867129021402871484717619747045145979280856066241976441148965348033121) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3887397276069867129021402871484717619747045145979280856066241976441148965348033121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (3887397276069867129021402871484717619747045145979280856066241976441148965348033121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P05AtanP3 * (q11EdgeS005G034082P05AtanDown ^ 2)) = q11EdgeS005G034082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P05AtanDown ^ 2) 3 q11EdgeS005G034082P05AtanP3 q11EdgeS005G034082P05AtanP4 q11EdgeS005G034082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6698a3d0ae09c0e4 : q11EdgeS005G034082P05AtanP5 = N3.frac (970674582321377795649072376524450191707616766948301998286828443815747558677773789513378875832129557401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G034082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P05AtanP5_exact : (q11EdgeS005G034082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G034082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G034082P05AtanP5 = N3.frac (970674582321377795649072376524450191707616766948301998286828443815747558677773789513378875832129557401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6698a3d0ae09c0e4
  have hBridge2 : q11EdgeS005G034082P05AtanP4 = N3.frac (3887397276069867129021402871484717619747045145979280856066241976441148965348033121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_61368fa3bb00a755
  have hBridge3 : q11EdgeS005G034082P05AtanDown = N3.frac (15801829291) (274877906944) := by simp only [q11EdgeS005G034082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15801829291 : Int) * (15801829291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (249697808941905562681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P05AtanDown ^ 2) = (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) := pow_two q11EdgeS005G034082P05AtanDown
  have hBridge10 : (q11EdgeS005G034082P05AtanDown ^ 2) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3887397276069867129021402871484717619747045145979280856066241976441148965348033121 : Int) * (249697808941905562681 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (970674582321377795649072376524450191707616766948301998286828443815747558677773789513378875832129557401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P05AtanP4 * (q11EdgeS005G034082P05AtanDown ^ 2)) = N3.frac (970674582321377795649072376524450191707616766948301998286828443815747558677773789513378875832129557401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (970674582321377795649072376524450191707616766948301998286828443815747558677773789513378875832129557401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (970674582321377795649072376524450191707616766948301998286828443815747558677773789513378875832129557401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P05AtanP4 * (q11EdgeS005G034082P05AtanDown ^ 2)) = q11EdgeS005G034082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P05AtanDown ^ 2) 4 q11EdgeS005G034082P05AtanP4 q11EdgeS005G034082P05AtanP5 q11EdgeS005G034082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_087edd01cd1e0ddb : q11EdgeS005G034082P05AtanP6 = N3.frac (242375316401247375755007317437524821700527836585558949400191254626715164686378792506384677548819713673241099870280392952081) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G034082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P05AtanP6_exact : (q11EdgeS005G034082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G034082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G034082P05AtanP6 = N3.frac (242375316401247375755007317437524821700527836585558949400191254626715164686378792506384677548819713673241099870280392952081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_087edd01cd1e0ddb
  have hBridge2 : q11EdgeS005G034082P05AtanP5 = N3.frac (970674582321377795649072376524450191707616766948301998286828443815747558677773789513378875832129557401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6698a3d0ae09c0e4
  have hBridge3 : q11EdgeS005G034082P05AtanDown = N3.frac (15801829291) (274877906944) := by simp only [q11EdgeS005G034082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15801829291 : Int) * (15801829291 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (249697808941905562681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P05AtanDown ^ 2) = (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanDown) := pow_two q11EdgeS005G034082P05AtanDown
  have hBridge10 : (q11EdgeS005G034082P05AtanDown ^ 2) = N3.frac (249697808941905562681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (970674582321377795649072376524450191707616766948301998286828443815747558677773789513378875832129557401 : Int) * (249697808941905562681 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (242375316401247375755007317437524821700527836585558949400191254626715164686378792506384677548819713673241099870280392952081 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P05AtanP5 * (q11EdgeS005G034082P05AtanDown ^ 2)) = N3.frac (242375316401247375755007317437524821700527836585558949400191254626715164686378792506384677548819713673241099870280392952081) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (242375316401247375755007317437524821700527836585558949400191254626715164686378792506384677548819713673241099870280392952081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (242375316401247375755007317437524821700527836585558949400191254626715164686378792506384677548819713673241099870280392952081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P05AtanP5 * (q11EdgeS005G034082P05AtanDown ^ 2)) = q11EdgeS005G034082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P05AtanDown ^ 2) 5 q11EdgeS005G034082P05AtanP5 q11EdgeS005G034082P05AtanP6 q11EdgeS005G034082P05AtanP5_exact hBridge19
def q11EdgeS005G034082P05AtanSeries : QI := ⟨((132298297623686256411680138730321436487974807897436460988471577534378408357825982481812889189075772146698554050479749797526742520958469726184603140031309 : Rat) / (45045 * 2 ^ 494)), ((132298297625781671774892940606589064723799007832484381896955497371532272100404169024625277748181360592783115035752538476192109968302883129489394827197619 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G034082P05AtanShifted : QI := ⟨((66443034279407441857643101176406879723450377598028180818886227182358997081754578321346976442380112042038589211385006877969080292820866939738907410790363966956783402941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((66443034279607276239492448350494779092693518199589049656967241564461884393942657765057681426897291160431720863375270311652456155066269193320084184429182611033628999747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G034082P05AtanPositive : QI := ⟨((278688317943259988060689545906856954009649457147630753644840733111917932647584101689678520749016271487368081350499980123375459314635797219353862613099903027243378933693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((278688317943459822443637480295390039863756535618066881672315853770086004533916327424376138780214203280435581661962860712065822709009041358312581996617421208911020163139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G034082P05AtanValue : QI := ⟨((-1394614110173 : Rat) / 1099511627776), ((-1394614110171 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7dfcdbb7b7464031 : q11EdgeS005G034082P05AtanSeries.lo = N3.frac (132298297623686256411680138730321436487974807897436460988471577534378408357825982481812889189075772146698554050479749797526742520958469726184603140031309) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_12b4bda75fbc675e : q11EdgeS005G034082P05AtanSeries.hi = N3.frac (132298297625781671774892940606589064723799007832484381896955497371532272100404169024625277748181360592783115035752538476192109968302883129489394827197619) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P05AtanSeries_exact : atser q11EdgeS005G034082P05AtanRatio = q11EdgeS005G034082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G034082P05AtanRatio q11EdgeS005G034082P05AtanDown q11EdgeS005G034082P05AtanUp q11EdgeS005G034082P05AtanH0 q11EdgeS005G034082P05AtanP6 q11EdgeS005G034082P05AtanSeries
    q11EdgeS005G034082P05AtanDown_exact q11EdgeS005G034082P05AtanUp_exact q11EdgeS005G034082P05AtanH0_exact q11EdgeS005G034082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P05AtanDown = N3.frac (15801829291) (274877906944) := by simp only [q11EdgeS005G034082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082P05AtanUp = N3.frac (63207317165) (1099511627776) := by simp only [q11EdgeS005G034082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082P05AtanH0 = N3.frac (8523615830724884876340802003658089197036982574735561393619536605147075554539081749237640740022914440469727493103542973) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_87feb48aaa145623
  have hBridge7 : q11EdgeS005G034082P05AtanP6 = N3.frac (242375316401247375755007317437524821700527836585558949400191254626715164686378792506384677548819713673241099870280392952081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_087edd01cd1e0ddb
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (15801829291 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G034082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15801829291 : Int) * (8523615830724884876340802003658089197036982574735561393619536605147075554539081749237640740022914440469727493103542973 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (134688722299179783601564997999835883022829661659712990609025974037059759860705729989346868365429005416601415699311565846628622143 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanH0) = N3.frac (134688722299179783601564997999835883022829661659712990609025974037059759860705729989346868365429005416601415699311565846628622143) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15801829291 : Int) * (242375316401247375755007317437524821700527836585558949400191254626715164686378792506384677548819713673241099870280392952081 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (3829973374124623491142357868603614790086953198318546834239129048362466960455109232148600702204529434000054414835253013733183505204571 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanP6) = N3.frac (3829973374124623491142357868603614790086953198318546834239129048362466960455109232148600702204529434000054414835253013733183505204571) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3829973374124623491142357868603614790086953198318546834239129048362466960455109232148600702204529434000054414835253013733183505204571 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (3829973374124623491142357868603614790086953198318546834239129048362466960455109232148600702204529434000054414835253013733183505204571 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanP6) / (13 : Rat)) = N3.frac (3829973374124623491142357868603614790086953198318546834239129048362466960455109232148600702204529434000054414835253013733183505204571) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((134688722299179783601564997999835883022829661659712990609025974037059759860705729989346868365429005416601415699311565846628622143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (3829973374124623491142357868603614790086953198318546834239129048362466960455109232148600702204529434000054414835253013733183505204571 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (132298297623686256411680138730321436487974807897436460988471577534378408357825982481812889189075772146698554050479749797526742520958469726184603140031309 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanH0) - ((q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanP6) / (13 : Rat))) = N3.frac (132298297623686256411680138730321436487974807897436460988471577534378408357825982481812889189075772146698554050479749797526742520958469726184603140031309) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((134688722299179783601564997999835883022829661659712990609025974037059759860705729989346868365429005416601415699311565846628622143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (3829973374124623491142357868603614790086953198318546834239129048362466960455109232148600702204529434000054414835253013733183505204571 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (132298297623686282953395621413962230104514837320486956291057241881907969634990287633708925142982750936501420327868727417903837329261854897146294207708339 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanH0) + ((q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanP6) / (13 : Rat))) = N3.frac (132298297623686282953395621413962230104514837320486956291057241881907969634990287633708925142982750936501420327868727417903837329261854897146294207708339) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((63207317165 : Int) * 274877906944 - (15801829291 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G034082P05AtanUp - q11EdgeS005G034082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((132298297623686282953395621413962230104514837320486956291057241881907969634990287633708925142982750936501420327868727417903837329261854897146294207708339 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (132298297625781671774892940606589064723799007832484381896955497371532272100404169024625277748181360592783115035752538476192109968302883129489394827197619 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanH0) + ((q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G034082P05AtanUp - q11EdgeS005G034082P05AtanDown)) = N3.frac (132298297625781671774892940606589064723799007832484381896955497371532272100404169024625277748181360592783115035752538476192109968302883129489394827197619) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G034082P05AtanSeries.lo = N3.frac (132298297623686256411680138730321436487974807897436460988471577534378408357825982481812889189075772146698554050479749797526742520958469726184603140031309) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7dfcdbb7b7464031
  have hBridge52 : q11EdgeS005G034082P05AtanSeries.hi = N3.frac (132298297625781671774892940606589064723799007832484381896955497371532272100404169024625277748181360592783115035752538476192109968302883129489394827197619) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_12b4bda75fbc675e
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (132298297623686256411680138730321436487974807897436460988471577534378408357825982481812889189075772146698554050479749797526742520958469726184603140031309 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (132298297623686256411680138730321436487974807897436460988471577534378408357825982481812889189075772146698554050479749797526742520958469726184603140031309 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanH0) - ((q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanP6) / (13 : Rat))) = q11EdgeS005G034082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (132298297625781671774892940606589064723799007832484381896955497371532272100404169024625277748181360592783115035752538476192109968302883129489394827197619 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (132298297625781671774892940606589064723799007832484381896955497371532272100404169024625277748181360592783115035752538476192109968302883129489394827197619 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanH0) + ((q11EdgeS005G034082P05AtanDown * q11EdgeS005G034082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G034082P05AtanUp - q11EdgeS005G034082P05AtanDown)) = q11EdgeS005G034082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f967adac10ef61ab : q11EdgeS005G034082P05AtanShifted.lo = N3.frac (66443034279407441857643101176406879723450377598028180818886227182358997081754578321346976442380112042038589211385006877969080292820866939738907410790363966956783402941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_47ad12a1b83febc9 : q11EdgeS005G034082P05AtanShifted.hi = N3.frac (66443034279607276239492448350494779092693518199589049656967241564461884393942657765057681426897291160431720863375270311652456155066269193320084184429182611033628999747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P05AtanShifted_exact : atanS q11EdgeS005G034082P05AtanReduced = q11EdgeS005G034082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G034082P05AtanReduced q11EdgeS005G034082P05AtanRatio q11EdgeS005G034082P05AtanIndex q11EdgeS005G034082P05AtanSeries q11EdgeS005G034082P05AtanShifted
    q11EdgeS005G034082P05AtanIndex_exact q11EdgeS005G034082P05AtanRatio_exact q11EdgeS005G034082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082P05AtanSeries.lo = N3.frac (132298297623686256411680138730321436487974807897436460988471577534378408357825982481812889189075772146698554050479749797526742520958469726184603140031309) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7dfcdbb7b7464031
  have hBridge9 : q11EdgeS005G034082P05AtanSeries.hi = N3.frac (132298297625781671774892940606589064723799007832484381896955497371532272100404169024625277748181360592783115035752538476192109968302883129489394827197619) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_12b4bda75fbc675e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (132298297623686256411680138730321436487974807897436460988471577534378408357825982481812889189075772146698554050479749797526742520958469726184603140031309 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (66443034279407441857643101176406879723450377598028180818886227182358997081754578321346976442380112042038589211385006877969080292820866939738907410790363966956783402941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G034082P05AtanSeries.lo) = N3.frac (66443034279407441857643101176406879723450377598028180818886227182358997081754578321346976442380112042038589211385006877969080292820866939738907410790363966956783402941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (132298297625781671774892940606589064723799007832484381896955497371532272100404169024625277748181360592783115035752538476192109968302883129489394827197619 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (66443034279607276239492448350494779092693518199589049656967241564461884393942657765057681426897291160431720863375270311652456155066269193320084184429182611033628999747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G034082P05AtanSeries.hi) = N3.frac (66443034279607276239492448350494779092693518199589049656967241564461884393942657765057681426897291160431720863375270311652456155066269193320084184429182611033628999747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G034082P05AtanShifted.lo = N3.frac (66443034279407441857643101176406879723450377598028180818886227182358997081754578321346976442380112042038589211385006877969080292820866939738907410790363966956783402941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f967adac10ef61ab
  have hBridge21 : q11EdgeS005G034082P05AtanShifted.hi = N3.frac (66443034279607276239492448350494779092693518199589049656967241564461884393942657765057681426897291160431720863375270311652456155066269193320084184429182611033628999747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_47ad12a1b83febc9
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (66443034279407441857643101176406879723450377598028180818886227182358997081754578321346976442380112042038589211385006877969080292820866939738907410790363966956783402941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (66443034279407441857643101176406879723450377598028180818886227182358997081754578321346976442380112042038589211385006877969080292820866939738907410790363966956783402941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G034082P05AtanSeries.lo) = q11EdgeS005G034082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (66443034279607276239492448350494779092693518199589049656967241564461884393942657765057681426897291160431720863375270311652456155066269193320084184429182611033628999747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (66443034279607276239492448350494779092693518199589049656967241564461884393942657765057681426897291160431720863375270311652456155066269193320084184429182611033628999747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G034082P05AtanSeries.hi) = q11EdgeS005G034082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G034082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e0e11b73b340bc98 : q11EdgeS005G034082P05AtanPositive.lo = N3.frac (278688317943259988060689545906856954009649457147630753644840733111917932647584101689678520749016271487368081350499980123375459314635797219353862613099903027243378933693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd3c6efb4b3bc1ab : q11EdgeS005G034082P05AtanPositive.hi = N3.frac (278688317943459822443637480295390039863756535618066881672315853770086004533916327424376138780214203280435581661962860712065822709009041358312581996617421208911020163139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P05AtanPositive_exact : atanP q11EdgeS005G034082P05AtanMagnitude = q11EdgeS005G034082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G034082P05AtanMagnitude q11EdgeS005G034082P05AtanReduced q11EdgeS005G034082P05AtanShifted q11EdgeS005G034082P05AtanPositive
    q11EdgeS005G034082P05AtanReduced_exact q11EdgeS005G034082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P05AtanMagnitude = N3.frac (135117149243057766530003) (42152531744725000000000) := by simp only [q11EdgeS005G034082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (42152531744725000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 42152531744725000000000 < (135117149243057766530003 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G034082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G034082P05AtanShifted.lo = N3.frac (66443034279407441857643101176406879723450377598028180818886227182358997081754578321346976442380112042038589211385006877969080292820866939738907410790363966956783402941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f967adac10ef61ab
  have hBridge24 : q11EdgeS005G034082P05AtanShifted.hi = N3.frac (66443034279607276239492448350494779092693518199589049656967241564461884393942657765057681426897291160431720863375270311652456155066269193320084184429182611033628999747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_47ad12a1b83febc9
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (66443034279607276239492448350494779092693518199589049656967241564461884393942657765057681426897291160431720863375270311652456155066269193320084184429182611033628999747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (278688317943259988060689545906856954009649457147630753644840733111917932647584101689678520749016271487368081350499980123375459314635797219353862613099903027243378933693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082P05AtanShifted.hi) = N3.frac (278688317943259988060689545906856954009649457147630753644840733111917932647584101689678520749016271487368081350499980123375459314635797219353862613099903027243378933693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (66443034279407441857643101176406879723450377598028180818886227182358997081754578321346976442380112042038589211385006877969080292820866939738907410790363966956783402941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (278688317943459822443637480295390039863756535618066881672315853770086004533916327424376138780214203280435581661962860712065822709009041358312581996617421208911020163139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082P05AtanShifted.lo) = N3.frac (278688317943459822443637480295390039863756535618066881672315853770086004533916327424376138780214203280435581661962860712065822709009041358312581996617421208911020163139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G034082P05AtanPositive.lo = N3.frac (278688317943259988060689545906856954009649457147630753644840733111917932647584101689678520749016271487368081350499980123375459314635797219353862613099903027243378933693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e0e11b73b340bc98
  have hBridge46 : q11EdgeS005G034082P05AtanPositive.hi = N3.frac (278688317943459822443637480295390039863756535618066881672315853770086004533916327424376138780214203280435581661962860712065822709009041358312581996617421208911020163139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fd3c6efb4b3bc1ab
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (278688317943259988060689545906856954009649457147630753644840733111917932647584101689678520749016271487368081350499980123375459314635797219353862613099903027243378933693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (278688317943259988060689545906856954009649457147630753644840733111917932647584101689678520749016271487368081350499980123375459314635797219353862613099903027243378933693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082P05AtanShifted.hi) = q11EdgeS005G034082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (278688317943459822443637480295390039863756535618066881672315853770086004533916327424376138780214203280435581661962860712065822709009041358312581996617421208911020163139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (278688317943459822443637480295390039863756535618066881672315853770086004533916327424376138780214203280435581661962860712065822709009041358312581996617421208911020163139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082P05AtanShifted.lo) = q11EdgeS005G034082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G034082P05AtanValue_exact : atanI q11EdgeS005G034082P05AtanArgument = q11EdgeS005G034082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G034082P05AtanArgument q11EdgeS005G034082P05AtanMagnitude q11EdgeS005G034082P05AtanPositive q11EdgeS005G034082P05AtanValue
    q11EdgeS005G034082P05AtanMagnitude_exact q11EdgeS005G034082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P05AtanArgument = N3.frac (-135117149243057766530003) (42152531744725000000000) := by simp only [q11EdgeS005G034082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (42152531744725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-135117149243057766530003 : Int) * 1 < (0 : Int) * 42152531744725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G034082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082P05AtanPositive.lo = N3.frac (278688317943259988060689545906856954009649457147630753644840733111917932647584101689678520749016271487368081350499980123375459314635797219353862613099903027243378933693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e0e11b73b340bc98
  have hBridge10 : q11EdgeS005G034082P05AtanPositive.hi = N3.frac (278688317943459822443637480295390039863756535618066881672315853770086004533916327424376138780214203280435581661962860712065822709009041358312581996617421208911020163139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fd3c6efb4b3bc1ab
  have hBridge11 : (-q11EdgeS005G034082P05AtanPositive.hi) = N3.frac (-278688317943459822443637480295390039863756535618066881672315853770086004533916327424376138780214203280435581661962860712065822709009041358312581996617421208911020163139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (278688317943459822443637480295390039863756535618066881672315853770086004533916327424376138780214203280435581661962860712065822709009041358312581996617421208911020163139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1394614110173 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (-278688317943459822443637480295390039863756535618066881672315853770086004533916327424376138780214203280435581661962860712065822709009041358312581996617421208911020163139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12758186053504821618081310904082897469175221044519113931964416358003152817282220665566467086260335700931686146998236235769972943229982143346050014818464082281036251136 rfl
  have hInt14 : (-278688317943459822443637480295390039863756535618066881672315853770086004533916327424376138780214203280435581661962860712065822709009041358312581996617421208911020163139 : Int) * 1099511627776 < ((-1394614110173 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 206959256835532475354706262870968940409646034168517800896864841839379456518868314269307264808263095300465820278570140839738549032509925374813076513181535917718963748863 rfl
  have hBridge15 : (rdn (-q11EdgeS005G034082P05AtanPositive.hi)) = N3.frac (-1394614110173) 1099511627776 := root129_rdn_cert (-1394614110173 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G034082P05AtanPositive.lo) = N3.frac (-278688317943259988060689545906856954009649457147630753644840733111917932647584101689678520749016271487368081350499980123375459314635797219353862613099903027243378933693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (278688317943259988060689545906856954009649457147630753644840733111917932647584101689678520749016271487368081350499980123375459314635797219353862613099903027243378933693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1394614110171 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-278688317943259988060689545906856954009649457147630753644840733111917932647584101689678520749016271487368081350499980123375459314635797219353862613099903027243378933693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12760970845163401638154193410664163623345385959388165307516348093148907363587210363019072232006564399473007594284450952551753495843161664936564023882354496822398943231 rfl
  have hInt19 : (-278688317943259988060689545906856954009649457147630753644840733111917932647584101689678520749016271487368081350499980123375459314635797219353862613099903027243378933693 : Int) * 1099511627776 ≤ (-1394614110171 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 206956472043873895334633380364387674255475869253648749521312910104233701972563324571854659662516866601924498831283926122956768479896745853222562504117645503177601056768 rfl
  have hBridge20 : (rup (-q11EdgeS005G034082P05AtanPositive.lo)) = N3.frac (-1394614110171) 1099511627776 := root129_rup_cert (-1394614110171 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G034082P05AtanValue.lo = N3.frac (-1394614110173) (1099511627776) := by simp only [q11EdgeS005G034082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G034082P05AtanValue.hi = N3.frac (-1394614110171) (1099511627776) := by simp only [q11EdgeS005G034082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1394614110173 : Int) * 1099511627776 = (-1394614110173 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G034082P05AtanPositive.hi)) = q11EdgeS005G034082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1394614110171 : Int) * 1099511627776 = (-1394614110171 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G034082P05AtanPositive.lo)) = q11EdgeS005G034082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G034082P05 : EV := ⟨⟨((623387829447 : Rat) / 1099511627776), ((311693914725 : Rat) / 549755813888)⟩, ⟨((1725336479 : Rat) / 68719476736), ((27605383665 : Rat) / 1099511627776)⟩, ⟨((-1394614110173 : Rat) / 1099511627776), ((-1394614110171 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G034082P05AtU_exact : edge q11EdgeS005G034082P05U q11EdgeS005G034082Y = q11EdgeS005G034082P05 := by
  refine q11Edge082_exact q11EdgeS005G034082P05U q11EdgeS005G034082Y q11EdgeS005G034082P05LogArgument q11EdgeS005G034082P05AtanArgument q11EdgeS005G034082P05LogValue q11EdgeS005G034082P05AtanValue q11EdgeS005G034082P05
    q11EdgeS005G034082P05LogArgument_exact q11EdgeS005G034082P05AtanArgument_exact q11EdgeS005G034082P05LogValue_exact q11EdgeS005G034082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P05U = N3.frac (-135117149243057766530003) (138030286034976362202500) := by simp only [q11EdgeS005G034082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (138030286034976362202500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-135117149243057766530003 : Int) * 1 < (0 : Int) * 138030286034976362202500 := by decide +kernel
  have hBridge19 : q11EdgeS005G034082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (55212114413990544881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 55212114413990544881 ≤ (16861012697890000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G034082P05LogValue.lo = N3.frac (1725336479) (34359738368) := by simp only [q11EdgeS005G034082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G034082P05LogValue.hi = N3.frac (27605383665) (549755813888) := by simp only [q11EdgeS005G034082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1725336479 : Int) * (68719476736 : Int) = (1725336479 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P05LogValue.lo) = N3.frac (1725336479) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (27605383665 : Int) * (1099511627776 : Int) = (27605383665 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P05LogValue.hi) = N3.frac (27605383665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G034082P05AtanValue.lo = N3.frac (-1394614110173) (1099511627776) := by simp only [q11EdgeS005G034082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G034082P05AtanValue.hi = N3.frac (-1394614110171) (1099511627776) := by simp only [q11EdgeS005G034082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((27605383665 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1071906244111 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1071906244111) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (138030286034976362202500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (151765904480703740874953735536640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-135117149243057766530003 : Int) * (-1071906244111 : Int) * (151765904480703740874953735536640000 : Int) = (144832915960111497162183841123562333 : Int) * 138030286034976362202500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P05LogValue.hi) - (1 : Rat))) = N3.frac (144832915960111497162183841123562333) (151765904480703740874953735536640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16861012697890000000 : Int) * (-1394614110173 : Int) * (474268451502199190234230423552 : Int) = (-183707861095964972067460703125 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G034082Y * q11EdgeS005G034082P05AtanValue.lo) = N3.frac (-183707861095964972067460703125) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (151765904480703740874953735536640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (11674300344669518528842595041280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((144832915960111497162183841123562333 : Int) * 474268451502199190234230423552 + (-183707861095964972067460703125 : Int) * 151765904480703740874953735536640000) * (11674300344669518528842595041280000 : Int) = (6618953877646362007738185855658641 : Int) * 151765904480703740874953735536640000 * 474268451502199190234230423552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P05AtanValue.lo)) = N3.frac (6618953877646362007738185855658641) (11674300344669518528842595041280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1725336479 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-66994140257 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P05LogValue.lo) - (1 : Rat)) = N3.frac (-66994140257) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (138030286034976362202500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (9485369030043983804684608471040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-135117149243057766530003 : Int) * (-66994140257 : Int) * (9485369030043983804684608471040000 : Int) = (9052057247515413394464181180630771 : Int) * 138030286034976362202500 * 68719476736 := by decide +kernel
  have hBridge67 : (q11EdgeS005G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P05LogValue.lo) - (1 : Rat))) = N3.frac (9052057247515413394464181180630771) (9485369030043983804684608471040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (16861012697890000000 : Int) * (-1394614110171 : Int) * (474268451502199190234230423552 : Int) = (-183707861095701518744056171875 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G034082Y * q11EdgeS005G034082P05AtanValue.hi) = N3.frac (-183707861095701518744056171875) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (9485369030043983804684608471040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (729643771541844908052662190080000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((9052057247515413394464181180630771 : Int) * 474268451502199190234230423552 + (-183707861095701518744056171875 : Int) * 9485369030043983804684608471040000) * (729643771541844908052662190080000 : Int) = (413684617353952539967927518702367 : Int) * 9485369030043983804684608471040000 * 474268451502199190234230423552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P05AtanValue.hi)) = N3.frac (413684617353952539967927518702367) (729643771541844908052662190080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11674300344669518528842595041280000 : Nat) := by decide +kernel
  have hInt79 : (623387829447 : Int) * 11674300344669518528842595041280000 ≤ (6618953877646362007738185855658641 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (6618953877646362007738185855658641 : Int) * 1099511627776 < ((623387829447 : Int)+1) * 11674300344669518528842595041280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P05AtanValue.lo))) = N3.frac (623387829447) 1099511627776 := root129_rdn_cert (623387829447 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (729643771541844908052662190080000 : Nat) := by decide +kernel
  have hInt83 : ((623387829450 : Int)-1) * 729643771541844908052662190080000 < (413684617353952539967927518702367 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (413684617353952539967927518702367 : Int) * 1099511627776 ≤ (623387829450 : Int) * 729643771541844908052662190080000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P05AtanValue.hi))) = N3.frac (623387829450) 1099511627776 := root129_rup_cert (623387829450 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G034082P05.g.lo = N3.frac (623387829447) (1099511627776) := by simp only [q11EdgeS005G034082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (623387829447 : Int) * 1099511627776 = (623387829447 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P05AtanValue.lo))) = q11EdgeS005G034082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G034082P05.g.hi = N3.frac (311693914725) (549755813888) := by simp only [q11EdgeS005G034082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (623387829450 : Int) * 549755813888 = (311693914725 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P05AtanValue.hi))) = q11EdgeS005G034082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G034082P05.l.lo = N3.frac (1725336479) (68719476736) := by simp only [q11EdgeS005G034082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1725336479 : Int) * 68719476736 = (1725336479 : Int) * 68719476736 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P05LogValue.lo) = q11EdgeS005G034082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G034082P05.l.hi = N3.frac (27605383665) (1099511627776) := by simp only [q11EdgeS005G034082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (27605383665 : Int) * 1099511627776 = (27605383665 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P05LogValue.hi) = q11EdgeS005G034082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G034082P05.a.lo = N3.frac (-1394614110173) (1099511627776) := by simp only [q11EdgeS005G034082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1394614110173 : Int) * 1099511627776 = (-1394614110173 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G034082P05AtanValue.lo = q11EdgeS005G034082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G034082P05.a.hi = N3.frac (-1394614110171) (1099511627776) := by simp only [q11EdgeS005G034082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1394614110171 : Int) * 1099511627776 = (-1394614110171 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G034082P05AtanValue.hi = q11EdgeS005G034082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G034082P05_exact : edge (q11EdgeS005G034082X - pinnedEdge 5) q11EdgeS005G034082Y = q11EdgeS005G034082P05 := by
  rw [q11EdgeS005G034082P05U_exact]
  exact q11EdgeS005G034082P05AtU_exact

end Li2Lean.P0.Q11Data
end
