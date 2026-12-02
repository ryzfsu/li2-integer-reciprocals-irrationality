/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G032.Coordinates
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

def q11EdgeS005G032082P03U : Rat := ((-1029060582680911322361 : Rat) / 1492376912643074461250)
def q11EdgeS005G032082P03LogArgument : Rat := ((1437164121207154066934097027123405658614321 : Rat) / 2227188849390074701746222082711977751562500)
def q11EdgeS005G032082P03AtanArgument : Rat := ((-343020194226970440787 : Rat) / 204992801602500000000)
theorem q11EdgeS005G032082P03U_exact : q11EdgeS005G032082X - pinnedEdge 3 = q11EdgeS005G032082P03U := by
  have hBridge1 : q11EdgeS005G032082X = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1492376912643074461250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-385300049115959136319 : Int) * 32 - (20 : Int) * 5969507650572297845000) * (1492376912643074461250 : Int) = (-1029060582680911322361 : Int) * 5969507650572297845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082X - pinnedEdge 3) = N3.frac (-1029060582680911322361) (1492376912643074461250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G032082P03U = N3.frac (-1029060582680911322361) (1492376912643074461250) := by simp only [q11EdgeS005G032082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1492376912643074461250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1492376912643074461250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1029060582680911322361 : Int) * 1492376912643074461250 = (-1029060582680911322361 : Int) * 1492376912643074461250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G032082X - pinnedEdge 3) = q11EdgeS005G032082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G032082P03LogArgument_exact : q11EdgeS005G032082P03U ^ 2 + q11EdgeS005G032082Y ^ 2 = q11EdgeS005G032082P03LogArgument := by
  have hBridge1 : q11EdgeS005G032082P03U = N3.frac (-1029060582680911322361) (1492376912643074461250) := by simp only [q11EdgeS005G032082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1492376912643074461250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1492376912643074461250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2227188849390074701746222082711977751562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1029060582680911322361 : Int) * (-1029060582680911322361 : Int) * (2227188849390074701746222082711977751562500 : Int) = (1058965682827576727822040777123405658614321 : Int) * 1492376912643074461250 * 1492376912643074461250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P03U * q11EdgeS005G032082P03U) = N3.frac (1058965682827576727822040777123405658614321) (2227188849390074701746222082711977751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P03U ^ 2) = (q11EdgeS005G032082P03U * q11EdgeS005G032082P03U) := pow_two q11EdgeS005G032082P03U
  have hBridge8 : (q11EdgeS005G032082P03U ^ 2) = N3.frac (1058965682827576727822040777123405658614321) (2227188849390074701746222082711977751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27181038950623516125123131384521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2148396174000000 : Int) * (2148396174000000 : Int) * (27181038950623516125123131384521 : Int) = (4615606120457838276000000000000 : Int) * 5213543799626461 * 5213543799626461 := by decide +kernel
  have hBridge14 : (q11EdgeS005G032082Y * q11EdgeS005G032082Y) = N3.frac (4615606120457838276000000000000) (27181038950623516125123131384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G032082Y ^ 2) = (q11EdgeS005G032082Y * q11EdgeS005G032082Y) := pow_two q11EdgeS005G032082Y
  have hBridge16 : (q11EdgeS005G032082Y ^ 2) = N3.frac (4615606120457838276000000000000) (27181038950623516125123131384521) := hBridge15.trans hBridge14
  have hInt17 : (2227188849390074701746222082711977751562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27181038950623516125123131384521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2227188849390074701746222082711977751562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1058965682827576727822040777123405658614321 : Int) * 27181038950623516125123131384521 + (4615606120457838276000000000000 : Int) * 2227188849390074701746222082711977751562500) * (2227188849390074701746222082711977751562500 : Int) = (1437164121207154066934097027123405658614321 : Int) * 2227188849390074701746222082711977751562500 * 27181038950623516125123131384521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G032082P03U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = N3.frac (1437164121207154066934097027123405658614321) (2227188849390074701746222082711977751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082P03LogArgument = N3.frac (1437164121207154066934097027123405658614321) (2227188849390074701746222082711977751562500) := by simp only [q11EdgeS005G032082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2227188849390074701746222082711977751562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2227188849390074701746222082711977751562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1437164121207154066934097027123405658614321 : Int) * 2227188849390074701746222082711977751562500 = (1437164121207154066934097027123405658614321 : Int) * 2227188849390074701746222082711977751562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G032082P03U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = q11EdgeS005G032082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G032082P03AtanArgument_exact : q11EdgeS005G032082P03U / q11EdgeS005G032082Y = q11EdgeS005G032082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G032082P03U = N3.frac (-1029060582680911322361) (1492376912643074461250) := by simp only [q11EdgeS005G032082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1492376912643074461250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (204992801602500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2148396174000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1029060582680911322361 : Int) * 5213543799626461 * (204992801602500000000 : Int) = (-343020194226970440787 : Int) * 1492376912643074461250 * (2148396174000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P03U / q11EdgeS005G032082Y) = N3.frac (-343020194226970440787) (204992801602500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G032082P03AtanArgument = N3.frac (-343020194226970440787) (204992801602500000000) := by simp only [q11EdgeS005G032082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (204992801602500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (204992801602500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-343020194226970440787 : Int) * 204992801602500000000 = (-343020194226970440787 : Int) * 204992801602500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082P03U / q11EdgeS005G032082Y) = q11EdgeS005G032082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G032082P03LogK : Int := -1
def q11EdgeS005G032082P03LogDown : Rat := ((709494690009 : Rat) / 549755813888)
def q11EdgeS005G032082P03LogUp : Rat := ((1418989380019 : Rat) / 1099511627776)
def q11EdgeS005G032082P03LogY : Rat := ((159738876121 : Rat) / 1259250503897)
theorem q11EdgeS005G032082P03LogK_exact : logRed q11EdgeS005G032082P03LogArgument = q11EdgeS005G032082P03LogK := by
  have hBridge1 : q11EdgeS005G032082P03LogArgument = N3.frac (1437164121207154066934097027123405658614321) (2227188849390074701746222082711977751562500) := by simp only [q11EdgeS005G032082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2227188849390074701746222082711977751562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (991235115864855536591611337351713193940081 : Int) * 1437164121207154066934097027123405658614321 + (-639625842501730659407555044802121205920488 : Int) * 2227188849390074701746222082711977751562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G032082P03LogArgument.num = (1437164121207154066934097027123405658614321 : Int) ∧ q11EdgeS005G032082P03LogArgument.den = (2227188849390074701746222082711977751562500 : Nat) := N3.canonical hInt2 (991235115864855536591611337351713193940081) (-639625842501730659407555044802121205920488) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1437164121207154066934097027123405658614321 := by decide +kernel
  have hInt6 : (1437164121207154066934097027123405658614321 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1437164121207154066934097027123405658614321 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2227188849390074701746222082711977751562500 := by decide +kernel
  have hInt9 : (2227188849390074701746222082711977751562500 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 2227188849390074701746222082711977751562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (2227188849390074701746222082711977751562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2227188849390074701746222082711977751562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1437164121207154066934097027123405658614321 : Int) * 1 * (2227188849390074701746222082711977751562500 : Int) = (1437164121207154066934097027123405658614321 : Int) * 2227188849390074701746222082711977751562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P03LogArgument / pow2z (0 : Int)) = N3.frac (1437164121207154066934097027123405658614321) (2227188849390074701746222082711977751562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2227188849390074701746222082711977751562500 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1437164121207154066934097027123405658614321 : Int) * 3 ≤ (4 : Int) * 2227188849390074701746222082711977751562500 := by decide +kernel
  have hBridge42 : (q11EdgeS005G032082P03LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2227188849390074701746222082711977751562500 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (1437164121207154066934097027123405658614321 : Int) * 3 < (2 : Int) * 2227188849390074701746222082711977751562500 := by decide +kernel
  have hBridge46 : (q11EdgeS005G032082P03LogArgument / pow2z (0 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 140 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G032082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G032082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1437164121207154066934097027123405658614321 : Int) - (Nat.log2 2227188849390074701746222082711977751562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G032082P03LogArgument 0 he hBridge42 hBridge46
theorem q11EdgeS005G032082P03LogDown_exact : rdn (q11EdgeS005G032082P03LogArgument / pow2z q11EdgeS005G032082P03LogK) = q11EdgeS005G032082P03LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G032082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G032082P03LogK]
  have hBridge9 : pow2z q11EdgeS005G032082P03LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G032082P03LogArgument = N3.frac (1437164121207154066934097027123405658614321) (2227188849390074701746222082711977751562500) := by simp only [q11EdgeS005G032082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (2227188849390074701746222082711977751562500 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1113594424695037350873111041355988875781250 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1437164121207154066934097027123405658614321 : Int) * 2 * (1113594424695037350873111041355988875781250 : Int) = (1437164121207154066934097027123405658614321 : Int) * 2227188849390074701746222082711977751562500 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082P03LogArgument / pow2z q11EdgeS005G032082P03LogK) = N3.frac (1437164121207154066934097027123405658614321) (1113594424695037350873111041355988875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1113594424695037350873111041355988875781250 : Nat) := by decide +kernel
  have hInt18 : (1418989380018 : Int) * 1113594424695037350873111041355988875781250 ≤ (1437164121207154066934097027123405658614321 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (1437164121207154066934097027123405658614321 : Int) * 1099511627776 < ((1418989380018 : Int)+1) * 1113594424695037350873111041355988875781250 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G032082P03LogArgument / pow2z q11EdgeS005G032082P03LogK)) = N3.frac (1418989380018) 1099511627776 := root129_rdn_cert (1418989380018 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G032082P03LogDown = N3.frac (709494690009) (549755813888) := by simp only [q11EdgeS005G032082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1418989380018 : Int) * 549755813888 = (709494690009 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G032082P03LogArgument / pow2z q11EdgeS005G032082P03LogK)) = q11EdgeS005G032082P03LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G032082P03LogUp_exact : rup (q11EdgeS005G032082P03LogArgument / pow2z q11EdgeS005G032082P03LogK) = q11EdgeS005G032082P03LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G032082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G032082P03LogK]
  have hBridge16 : pow2z q11EdgeS005G032082P03LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G032082P03LogArgument = N3.frac (1437164121207154066934097027123405658614321) (2227188849390074701746222082711977751562500) := by simp only [q11EdgeS005G032082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (2227188849390074701746222082711977751562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1113594424695037350873111041355988875781250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1437164121207154066934097027123405658614321 : Int) * 2 * (1113594424695037350873111041355988875781250 : Int) = (1437164121207154066934097027123405658614321 : Int) * 2227188849390074701746222082711977751562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G032082P03LogArgument / pow2z q11EdgeS005G032082P03LogK) = N3.frac (1437164121207154066934097027123405658614321) (1113594424695037350873111041355988875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1113594424695037350873111041355988875781250 : Nat) := by decide +kernel
  have hInt25 : ((1418989380019 : Int)-1) * 1113594424695037350873111041355988875781250 < (1437164121207154066934097027123405658614321 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (1437164121207154066934097027123405658614321 : Int) * 1099511627776 ≤ (1418989380019 : Int) * 1113594424695037350873111041355988875781250 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G032082P03LogArgument / pow2z q11EdgeS005G032082P03LogK)) = N3.frac (1418989380019) 1099511627776 := root129_rup_cert (1418989380019 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G032082P03LogUp = N3.frac (1418989380019) (1099511627776) := by simp only [q11EdgeS005G032082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1418989380019 : Int) * 1099511627776 = (1418989380019 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G032082P03LogArgument / pow2z q11EdgeS005G032082P03LogK)) = q11EdgeS005G032082P03LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G032082P03LogY_exact : logCoordinate q11EdgeS005G032082P03LogDown = q11EdgeS005G032082P03LogY := by
  have hBridge1 : q11EdgeS005G032082P03LogDown = N3.frac (709494690009) (549755813888) := by simp only [q11EdgeS005G032082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((709494690009 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (159738876121 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082P03LogDown - (1 : Rat)) = N3.frac (159738876121) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((709494690009 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1259250503897 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082P03LogDown + (1 : Rat)) = N3.frac (1259250503897) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (159738876121 : Int) * 549755813888 * (1259250503897 : Int) = (159738876121 : Int) * 549755813888 * (1259250503897 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G032082P03LogDown - (1 : Rat)) / (q11EdgeS005G032082P03LogDown + (1 : Rat))) = N3.frac (159738876121) (1259250503897) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G032082P03LogDown = ((q11EdgeS005G032082P03LogDown - (1 : Rat)) / (q11EdgeS005G032082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G032082P03LogDown = N3.frac (159738876121) (1259250503897) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G032082P03LogY = N3.frac (159738876121) (1259250503897) := by simp only [q11EdgeS005G032082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (159738876121 : Int) * 1259250503897 = (159738876121 : Int) * 1259250503897 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G032082P03LogDown = q11EdgeS005G032082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G032082P03LogH0 : Rat := ((3175248928411996886858358243731798558786203865606529256730463132354338388957140005560150606711382318617167614229717594386052 : Rat) / 3158143698616516948232547214033361248174523329360741054225319413030719423060471798153487496680589009301523053876342169695435)
def q11EdgeS005G032082P03LogH1 : Rat := ((670359338767522235025330870423210924065359139397762234714964113106729814566538965410612781323748937 : Rat) / 1991625234642996490813007036121789963943441877256258895038351337011950928117268229384900916962030715)
def q11EdgeS005G032082P03LogH2 : Rat := ((254120211701655313133265485062045450252585621257753366771202993833548958752 : Rat) / 1255981821537886446646614549451364696658724092383433299130527770360421326635)
def q11EdgeS005G032082P03LogH3 : Rat := ((22917299904023798087990066125476101674432163206285 : Rat) / 158412366804179009413760064266189154335872251889503)
def q11EdgeS005G032082P03LogH4 : Rat := ((1606588974919357653646588 : Rat) / 14271406484083635709679481)
def q11EdgeS005G032082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082P03LogP1 : Rat := ((25516508544400184006641 : Rat) / 1585711831564848412186609)
def q11EdgeS005G032082P03LogP2 : Rat := ((651092208296447597185414605720579243932102881 : Rat) / 2514482012764746181170794670891891338664638918881)
def q11EdgeS005G032082P03LogP3 : Rat := ((16613599896188689487038711079580308005906585999667606682283199232721 : Rat) / 3987243877898052211576554125242427608440393944074391425811199270985464529)
def q11EdgeS005G032082P03LogP4 : Rat := ((423921063704344705303373539945128579604961850384917813747427365785715036647013946768500161 : Rat) / 6322619792517449177184149321021555441090291673829393317582067736545875962277041998047304498292161)
def q11EdgeS005G032082P03LogP5 : Rat := ((10816985444163126392567412309641077117297698214417036033515020635873550679799060207214077735868300672919233569201 : Rat) / 10025853011481006184865229250899559518014359775748384299127998136605458485906259676677738084700282569211184298020133872049)
def q11EdgeS005G032082P03LogP6 : Rat := ((276011701510640834100520851201897837537651196633140899126554175397583480141429401028629382158872986700063983070841827088857763117063841 : Rat) / 15898113741835497493476345679981461179942109254825732276887202274882042678157431626836007217056053163941283410310008730445876764042527997917191841)
theorem q11EdgeS005G032082P03LogH6_exact : hsum (q11EdgeS005G032082P03LogY ^ 2) 6 0 = q11EdgeS005G032082P03LogH6 := by
  have hBridge1 : q11EdgeS005G032082P03LogY = N3.frac (159738876121) (1259250503897) := by simp only [q11EdgeS005G032082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (159738876121 : Int) * (159738876121 : Int) * (1585711831564848412186609 : Int) = (25516508544400184006641 : Int) * 1259250503897 * 1259250503897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) = N3.frac (25516508544400184006641) (1585711831564848412186609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P03LogY ^ 2) = (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) := pow_two q11EdgeS005G032082P03LogY
  have hBridge8 : (q11EdgeS005G032082P03LogY ^ 2) = N3.frac (25516508544400184006641) (1585711831564848412186609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G032082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G032082P03LogH5_exact : hsum (q11EdgeS005G032082P03LogY ^ 2) 5 1 = q11EdgeS005G032082P03LogH5 := by
  have hBridge1 : q11EdgeS005G032082P03LogY = N3.frac (159738876121) (1259250503897) := by simp only [q11EdgeS005G032082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (159738876121 : Int) * (159738876121 : Int) * (1585711831564848412186609 : Int) = (25516508544400184006641 : Int) * 1259250503897 * 1259250503897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) = N3.frac (25516508544400184006641) (1585711831564848412186609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P03LogY ^ 2) = (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) := pow_two q11EdgeS005G032082P03LogY
  have hBridge8 : (q11EdgeS005G032082P03LogY ^ 2) = N3.frac (25516508544400184006641) (1585711831564848412186609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25516508544400184006641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1585711831564848412186609 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P03LogY ^ 2) * q11EdgeS005G032082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082P03LogY ^ 2) * q11EdgeS005G032082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082P03LogY ^ 2) * q11EdgeS005G032082P03LogH6)) = q11EdgeS005G032082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P03LogY ^ 2) 5 0 q11EdgeS005G032082P03LogH6 q11EdgeS005G032082P03LogH5 q11EdgeS005G032082P03LogH6_exact hBridge32
theorem q11EdgeS005G032082P03LogH4_exact : hsum (q11EdgeS005G032082P03LogY ^ 2) 4 2 = q11EdgeS005G032082P03LogH4 := by
  have hBridge1 : q11EdgeS005G032082P03LogY = N3.frac (159738876121) (1259250503897) := by simp only [q11EdgeS005G032082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (159738876121 : Int) * (159738876121 : Int) * (1585711831564848412186609 : Int) = (25516508544400184006641 : Int) * 1259250503897 * 1259250503897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) = N3.frac (25516508544400184006641) (1585711831564848412186609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P03LogY ^ 2) = (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) := pow_two q11EdgeS005G032082P03LogY
  have hBridge8 : (q11EdgeS005G032082P03LogY ^ 2) = N3.frac (25516508544400184006641) (1585711831564848412186609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P03LogH4 = N3.frac (1606588974919357653646588) (14271406484083635709679481) := by simp only [q11EdgeS005G032082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25516508544400184006641 : Int) * (1 : Int) * (1585711831564848412186609 : Int) = (2319682594945471273331 : Int) * 1585711831564848412186609 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P03LogY ^ 2) * q11EdgeS005G032082P03LogH5) = N3.frac (2319682594945471273331) (1585711831564848412186609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14271406484083635709679481 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1585711831564848412186609 + (2319682594945471273331 : Int) * 9) * (14271406484083635709679481 : Int) = (1606588974919357653646588 : Int) * 9 * 1585711831564848412186609 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082P03LogY ^ 2) * q11EdgeS005G032082P03LogH5)) = N3.frac (1606588974919357653646588) (14271406484083635709679481) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14271406484083635709679481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14271406484083635709679481 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1606588974919357653646588 : Int) * 14271406484083635709679481 = (1606588974919357653646588 : Int) * 14271406484083635709679481 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082P03LogY ^ 2) * q11EdgeS005G032082P03LogH5)) = q11EdgeS005G032082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P03LogY ^ 2) 4 1 q11EdgeS005G032082P03LogH5 q11EdgeS005G032082P03LogH4 q11EdgeS005G032082P03LogH5_exact hBridge32
theorem q11EdgeS005G032082P03LogH3_exact : hsum (q11EdgeS005G032082P03LogY ^ 2) 3 3 = q11EdgeS005G032082P03LogH3 := by
  have hBridge1 : q11EdgeS005G032082P03LogY = N3.frac (159738876121) (1259250503897) := by simp only [q11EdgeS005G032082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (159738876121 : Int) * (159738876121 : Int) * (1585711831564848412186609 : Int) = (25516508544400184006641 : Int) * 1259250503897 * 1259250503897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) = N3.frac (25516508544400184006641) (1585711831564848412186609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P03LogY ^ 2) = (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) := pow_two q11EdgeS005G032082P03LogY
  have hBridge8 : (q11EdgeS005G032082P03LogY ^ 2) = N3.frac (25516508544400184006641) (1585711831564848412186609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P03LogH3 = N3.frac (22917299904023798087990066125476101674432163206285) (158412366804179009413760064266189154335872251889503) := by simp only [q11EdgeS005G032082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P03LogH4 = N3.frac (1606588974919357653646588) (14271406484083635709679481) := by simp only [q11EdgeS005G032082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14271406484083635709679481 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22630338114882715630537152038027022047981750269929 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25516508544400184006641 : Int) * (1606588974919357653646588 : Int) * (22630338114882715630537152038027022047981750269929 : Int) = (40994541305868922493273441064154232350058990908 : Int) * 1585711831564848412186609 * 14271406484083635709679481 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P03LogY ^ 2) * q11EdgeS005G032082P03LogH4) = N3.frac (40994541305868922493273441064154232350058990908) (22630338114882715630537152038027022047981750269929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22630338114882715630537152038027022047981750269929 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (158412366804179009413760064266189154335872251889503 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22630338114882715630537152038027022047981750269929 + (40994541305868922493273441064154232350058990908 : Int) * 7) * (158412366804179009413760064266189154335872251889503 : Int) = (22917299904023798087990066125476101674432163206285 : Int) * 7 * 22630338114882715630537152038027022047981750269929 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082P03LogY ^ 2) * q11EdgeS005G032082P03LogH4)) = N3.frac (22917299904023798087990066125476101674432163206285) (158412366804179009413760064266189154335872251889503) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158412366804179009413760064266189154335872251889503 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (158412366804179009413760064266189154335872251889503 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22917299904023798087990066125476101674432163206285 : Int) * 158412366804179009413760064266189154335872251889503 = (22917299904023798087990066125476101674432163206285 : Int) * 158412366804179009413760064266189154335872251889503 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082P03LogY ^ 2) * q11EdgeS005G032082P03LogH4)) = q11EdgeS005G032082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P03LogY ^ 2) 3 2 q11EdgeS005G032082P03LogH4 q11EdgeS005G032082P03LogH3 q11EdgeS005G032082P03LogH4_exact hBridge32
theorem q11EdgeS005G032082P03LogH2_exact : hsum (q11EdgeS005G032082P03LogY ^ 2) 2 4 = q11EdgeS005G032082P03LogH2 := by
  have hBridge1 : q11EdgeS005G032082P03LogY = N3.frac (159738876121) (1259250503897) := by simp only [q11EdgeS005G032082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (159738876121 : Int) * (159738876121 : Int) * (1585711831564848412186609 : Int) = (25516508544400184006641 : Int) * 1259250503897 * 1259250503897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) = N3.frac (25516508544400184006641) (1585711831564848412186609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P03LogY ^ 2) = (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) := pow_two q11EdgeS005G032082P03LogY
  have hBridge8 : (q11EdgeS005G032082P03LogY ^ 2) = N3.frac (25516508544400184006641) (1585711831564848412186609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P03LogH2 = N3.frac (254120211701655313133265485062045450252585621257753366771202993833548958752) (1255981821537886446646614549451364696658724092383433299130527770360421326635) := by simp only [q11EdgeS005G032082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P03LogH3 = N3.frac (22917299904023798087990066125476101674432163206285) (158412366804179009413760064266189154335872251889503) := by simp only [q11EdgeS005G032082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (158412366804179009413760064266189154335872251889503 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (251196364307577289329322909890272939331744818476686659826105554072084265327 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25516508544400184006641 : Int) * (22917299904023798087990066125476101674432163206285 : Int) * (251196364307577289329322909890272939331744818476686659826105554072084265327 : Int) = (584769478815604760788515034354502184168160556213341389019487952292938685 : Int) * 1585711831564848412186609 * 158412366804179009413760064266189154335872251889503 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P03LogY ^ 2) * q11EdgeS005G032082P03LogH3) = N3.frac (584769478815604760788515034354502184168160556213341389019487952292938685) (251196364307577289329322909890272939331744818476686659826105554072084265327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (251196364307577289329322909890272939331744818476686659826105554072084265327 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1255981821537886446646614549451364696658724092383433299130527770360421326635 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 251196364307577289329322909890272939331744818476686659826105554072084265327 + (584769478815604760788515034354502184168160556213341389019487952292938685 : Int) * 5) * (1255981821537886446646614549451364696658724092383433299130527770360421326635 : Int) = (254120211701655313133265485062045450252585621257753366771202993833548958752 : Int) * 5 * 251196364307577289329322909890272939331744818476686659826105554072084265327 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082P03LogY ^ 2) * q11EdgeS005G032082P03LogH3)) = N3.frac (254120211701655313133265485062045450252585621257753366771202993833548958752) (1255981821537886446646614549451364696658724092383433299130527770360421326635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1255981821537886446646614549451364696658724092383433299130527770360421326635 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1255981821537886446646614549451364696658724092383433299130527770360421326635 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (254120211701655313133265485062045450252585621257753366771202993833548958752 : Int) * 1255981821537886446646614549451364696658724092383433299130527770360421326635 = (254120211701655313133265485062045450252585621257753366771202993833548958752 : Int) * 1255981821537886446646614549451364696658724092383433299130527770360421326635 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082P03LogY ^ 2) * q11EdgeS005G032082P03LogH3)) = q11EdgeS005G032082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P03LogY ^ 2) 2 3 q11EdgeS005G032082P03LogH3 q11EdgeS005G032082P03LogH2 q11EdgeS005G032082P03LogH3_exact hBridge32
theorem q11EdgeS005G032082P03LogH1_exact : hsum (q11EdgeS005G032082P03LogY ^ 2) 1 5 = q11EdgeS005G032082P03LogH1 := by
  have hBridge1 : q11EdgeS005G032082P03LogY = N3.frac (159738876121) (1259250503897) := by simp only [q11EdgeS005G032082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (159738876121 : Int) * (159738876121 : Int) * (1585711831564848412186609 : Int) = (25516508544400184006641 : Int) * 1259250503897 * 1259250503897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) = N3.frac (25516508544400184006641) (1585711831564848412186609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P03LogY ^ 2) = (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) := pow_two q11EdgeS005G032082P03LogY
  have hBridge8 : (q11EdgeS005G032082P03LogY ^ 2) = N3.frac (25516508544400184006641) (1585711831564848412186609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P03LogH1 = N3.frac (670359338767522235025330870423210924065359139397762234714964113106729814566538965410612781323748937) (1991625234642996490813007036121789963943441877256258895038351337011950928117268229384900916962030715) := by simp only [q11EdgeS005G032082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P03LogH2 = N3.frac (254120211701655313133265485062045450252585621257753366771202993833548958752) (1255981821537886446646614549451364696658724092383433299130527770360421326635) := by simp only [q11EdgeS005G032082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1255981821537886446646614549451364696658724092383433299130527770360421326635 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1991625234642996490813007036121789963943441877256258895038351337011950928117268229384900916962030715 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25516508544400184006641 : Int) * (254120211701655313133265485062045450252585621257753366771202993833548958752 : Int) * (1991625234642996490813007036121789963943441877256258895038351337011950928117268229384900916962030715 : Int) = (6484260553190071420995191715947602750878513645675936368847000769412838527449555615645809003072032 : Int) * 1585711831564848412186609 * 1255981821537886446646614549451364696658724092383433299130527770360421326635 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P03LogY ^ 2) * q11EdgeS005G032082P03LogH2) = N3.frac (6484260553190071420995191715947602750878513645675936368847000769412838527449555615645809003072032) (1991625234642996490813007036121789963943441877256258895038351337011950928117268229384900916962030715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1991625234642996490813007036121789963943441877256258895038351337011950928117268229384900916962030715 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1991625234642996490813007036121789963943441877256258895038351337011950928117268229384900916962030715 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1991625234642996490813007036121789963943441877256258895038351337011950928117268229384900916962030715 + (6484260553190071420995191715947602750878513645675936368847000769412838527449555615645809003072032 : Int) * 3) * (1991625234642996490813007036121789963943441877256258895038351337011950928117268229384900916962030715 : Int) = (670359338767522235025330870423210924065359139397762234714964113106729814566538965410612781323748937 : Int) * 3 * 1991625234642996490813007036121789963943441877256258895038351337011950928117268229384900916962030715 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082P03LogY ^ 2) * q11EdgeS005G032082P03LogH2)) = N3.frac (670359338767522235025330870423210924065359139397762234714964113106729814566538965410612781323748937) (1991625234642996490813007036121789963943441877256258895038351337011950928117268229384900916962030715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1991625234642996490813007036121789963943441877256258895038351337011950928117268229384900916962030715 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1991625234642996490813007036121789963943441877256258895038351337011950928117268229384900916962030715 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (670359338767522235025330870423210924065359139397762234714964113106729814566538965410612781323748937 : Int) * 1991625234642996490813007036121789963943441877256258895038351337011950928117268229384900916962030715 = (670359338767522235025330870423210924065359139397762234714964113106729814566538965410612781323748937 : Int) * 1991625234642996490813007036121789963943441877256258895038351337011950928117268229384900916962030715 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082P03LogY ^ 2) * q11EdgeS005G032082P03LogH2)) = q11EdgeS005G032082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P03LogY ^ 2) 1 4 q11EdgeS005G032082P03LogH2 q11EdgeS005G032082P03LogH1 q11EdgeS005G032082P03LogH2_exact hBridge32
theorem q11EdgeS005G032082P03LogH0_exact : hsum (q11EdgeS005G032082P03LogY ^ 2) 0 6 = q11EdgeS005G032082P03LogH0 := by
  have hBridge1 : q11EdgeS005G032082P03LogY = N3.frac (159738876121) (1259250503897) := by simp only [q11EdgeS005G032082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (159738876121 : Int) * (159738876121 : Int) * (1585711831564848412186609 : Int) = (25516508544400184006641 : Int) * 1259250503897 * 1259250503897 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) = N3.frac (25516508544400184006641) (1585711831564848412186609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P03LogY ^ 2) = (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) := pow_two q11EdgeS005G032082P03LogY
  have hBridge8 : (q11EdgeS005G032082P03LogY ^ 2) = N3.frac (25516508544400184006641) (1585711831564848412186609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082P03LogH0 = N3.frac (3175248928411996886858358243731798558786203865606529256730463132354338388957140005560150606711382318617167614229717594386052) (3158143698616516948232547214033361248174523329360741054225319413030719423060471798153487496680589009301523053876342169695435) := by simp only [q11EdgeS005G032082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082P03LogH1 = N3.frac (670359338767522235025330870423210924065359139397762234714964113106729814566538965410612781323748937) (1991625234642996490813007036121789963943441877256258895038351337011950928117268229384900916962030715) := by simp only [q11EdgeS005G032082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1991625234642996490813007036121789963943441877256258895038351337011950928117268229384900916962030715 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3158143698616516948232547214033361248174523329360741054225319413030719423060471798153487496680589009301523053876342169695435 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25516508544400184006641 : Int) * (670359338767522235025330870423210924065359139397762234714964113106729814566538965410612781323748937 : Int) * (3158143698616516948232547214033361248174523329360741054225319413030719423060471798153487496680589009301523053876342169695435 : Int) = (17105229795479938625811029698437310611680536245788202505143719323618965896668207406663110030793309315644560353375424690617 : Int) * 1585711831564848412186609 * 1991625234642996490813007036121789963943441877256258895038351337011950928117268229384900916962030715 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082P03LogY ^ 2) * q11EdgeS005G032082P03LogH1) = N3.frac (17105229795479938625811029698437310611680536245788202505143719323618965896668207406663110030793309315644560353375424690617) (3158143698616516948232547214033361248174523329360741054225319413030719423060471798153487496680589009301523053876342169695435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3158143698616516948232547214033361248174523329360741054225319413030719423060471798153487496680589009301523053876342169695435 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3158143698616516948232547214033361248174523329360741054225319413030719423060471798153487496680589009301523053876342169695435 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3158143698616516948232547214033361248174523329360741054225319413030719423060471798153487496680589009301523053876342169695435 + (17105229795479938625811029698437310611680536245788202505143719323618965896668207406663110030793309315644560353375424690617 : Int) * 1) * (3158143698616516948232547214033361248174523329360741054225319413030719423060471798153487496680589009301523053876342169695435 : Int) = (3175248928411996886858358243731798558786203865606529256730463132354338388957140005560150606711382318617167614229717594386052 : Int) * 1 * 3158143698616516948232547214033361248174523329360741054225319413030719423060471798153487496680589009301523053876342169695435 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082P03LogY ^ 2) * q11EdgeS005G032082P03LogH1)) = N3.frac (3175248928411996886858358243731798558786203865606529256730463132354338388957140005560150606711382318617167614229717594386052) (3158143698616516948232547214033361248174523329360741054225319413030719423060471798153487496680589009301523053876342169695435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3158143698616516948232547214033361248174523329360741054225319413030719423060471798153487496680589009301523053876342169695435 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3158143698616516948232547214033361248174523329360741054225319413030719423060471798153487496680589009301523053876342169695435 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3175248928411996886858358243731798558786203865606529256730463132354338388957140005560150606711382318617167614229717594386052 : Int) * 3158143698616516948232547214033361248174523329360741054225319413030719423060471798153487496680589009301523053876342169695435 = (3175248928411996886858358243731798558786203865606529256730463132354338388957140005560150606711382318617167614229717594386052 : Int) * 3158143698616516948232547214033361248174523329360741054225319413030719423060471798153487496680589009301523053876342169695435 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082P03LogY ^ 2) * q11EdgeS005G032082P03LogH1)) = q11EdgeS005G032082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082P03LogY ^ 2) 0 5 q11EdgeS005G032082P03LogH1 q11EdgeS005G032082P03LogH0 q11EdgeS005G032082P03LogH1_exact hBridge32
theorem q11EdgeS005G032082P03LogP0_exact : (q11EdgeS005G032082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G032082P03LogP0 := by
  have hBridge1 : q11EdgeS005G032082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G032082P03LogP1_exact : (q11EdgeS005G032082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G032082P03LogP1 := by
  have hBridge1 : q11EdgeS005G032082P03LogP1 = N3.frac (25516508544400184006641) (1585711831564848412186609) := by simp only [q11EdgeS005G032082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P03LogY = N3.frac (159738876121) (1259250503897) := by simp only [q11EdgeS005G032082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (159738876121 : Int) * (159738876121 : Int) * (1585711831564848412186609 : Int) = (25516508544400184006641 : Int) * 1259250503897 * 1259250503897 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) = N3.frac (25516508544400184006641) (1585711831564848412186609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P03LogY ^ 2) = (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) := pow_two q11EdgeS005G032082P03LogY
  have hBridge10 : (q11EdgeS005G032082P03LogY ^ 2) = N3.frac (25516508544400184006641) (1585711831564848412186609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (25516508544400184006641 : Int) * (1585711831564848412186609 : Int) = (25516508544400184006641 : Int) * 1 * 1585711831564848412186609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P03LogP0 * (q11EdgeS005G032082P03LogY ^ 2)) = N3.frac (25516508544400184006641) (1585711831564848412186609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25516508544400184006641 : Int) * 1585711831564848412186609 = (25516508544400184006641 : Int) * 1585711831564848412186609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P03LogP0 * (q11EdgeS005G032082P03LogY ^ 2)) = q11EdgeS005G032082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P03LogY ^ 2) 0 q11EdgeS005G032082P03LogP0 q11EdgeS005G032082P03LogP1 q11EdgeS005G032082P03LogP0_exact hBridge19
theorem q11EdgeS005G032082P03LogP2_exact : (q11EdgeS005G032082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G032082P03LogP2 := by
  have hBridge1 : q11EdgeS005G032082P03LogP2 = N3.frac (651092208296447597185414605720579243932102881) (2514482012764746181170794670891891338664638918881) := by simp only [q11EdgeS005G032082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P03LogP1 = N3.frac (25516508544400184006641) (1585711831564848412186609) := by simp only [q11EdgeS005G032082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P03LogY = N3.frac (159738876121) (1259250503897) := by simp only [q11EdgeS005G032082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (159738876121 : Int) * (159738876121 : Int) * (1585711831564848412186609 : Int) = (25516508544400184006641 : Int) * 1259250503897 * 1259250503897 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) = N3.frac (25516508544400184006641) (1585711831564848412186609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P03LogY ^ 2) = (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) := pow_two q11EdgeS005G032082P03LogY
  have hBridge10 : (q11EdgeS005G032082P03LogY ^ 2) = N3.frac (25516508544400184006641) (1585711831564848412186609) := hBridge9.trans hBridge8
  have hInt11 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2514482012764746181170794670891891338664638918881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25516508544400184006641 : Int) * (25516508544400184006641 : Int) * (2514482012764746181170794670891891338664638918881 : Int) = (651092208296447597185414605720579243932102881 : Int) * 1585711831564848412186609 * 1585711831564848412186609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P03LogP1 * (q11EdgeS005G032082P03LogY ^ 2)) = N3.frac (651092208296447597185414605720579243932102881) (2514482012764746181170794670891891338664638918881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2514482012764746181170794670891891338664638918881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2514482012764746181170794670891891338664638918881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (651092208296447597185414605720579243932102881 : Int) * 2514482012764746181170794670891891338664638918881 = (651092208296447597185414605720579243932102881 : Int) * 2514482012764746181170794670891891338664638918881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P03LogP1 * (q11EdgeS005G032082P03LogY ^ 2)) = q11EdgeS005G032082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P03LogY ^ 2) 1 q11EdgeS005G032082P03LogP1 q11EdgeS005G032082P03LogP2 q11EdgeS005G032082P03LogP1_exact hBridge19
theorem q11EdgeS005G032082P03LogP3_exact : (q11EdgeS005G032082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G032082P03LogP3 := by
  have hBridge1 : q11EdgeS005G032082P03LogP3 = N3.frac (16613599896188689487038711079580308005906585999667606682283199232721) (3987243877898052211576554125242427608440393944074391425811199270985464529) := by simp only [q11EdgeS005G032082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P03LogP2 = N3.frac (651092208296447597185414605720579243932102881) (2514482012764746181170794670891891338664638918881) := by simp only [q11EdgeS005G032082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P03LogY = N3.frac (159738876121) (1259250503897) := by simp only [q11EdgeS005G032082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (159738876121 : Int) * (159738876121 : Int) * (1585711831564848412186609 : Int) = (25516508544400184006641 : Int) * 1259250503897 * 1259250503897 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) = N3.frac (25516508544400184006641) (1585711831564848412186609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P03LogY ^ 2) = (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) := pow_two q11EdgeS005G032082P03LogY
  have hBridge10 : (q11EdgeS005G032082P03LogY ^ 2) = N3.frac (25516508544400184006641) (1585711831564848412186609) := hBridge9.trans hBridge8
  have hInt11 : (2514482012764746181170794670891891338664638918881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3987243877898052211576554125242427608440393944074391425811199270985464529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (651092208296447597185414605720579243932102881 : Int) * (25516508544400184006641 : Int) * (3987243877898052211576554125242427608440393944074391425811199270985464529 : Int) = (16613599896188689487038711079580308005906585999667606682283199232721 : Int) * 2514482012764746181170794670891891338664638918881 * 1585711831564848412186609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P03LogP2 * (q11EdgeS005G032082P03LogY ^ 2)) = N3.frac (16613599896188689487038711079580308005906585999667606682283199232721) (3987243877898052211576554125242427608440393944074391425811199270985464529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3987243877898052211576554125242427608440393944074391425811199270985464529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3987243877898052211576554125242427608440393944074391425811199270985464529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16613599896188689487038711079580308005906585999667606682283199232721 : Int) * 3987243877898052211576554125242427608440393944074391425811199270985464529 = (16613599896188689487038711079580308005906585999667606682283199232721 : Int) * 3987243877898052211576554125242427608440393944074391425811199270985464529 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P03LogP2 * (q11EdgeS005G032082P03LogY ^ 2)) = q11EdgeS005G032082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P03LogY ^ 2) 2 q11EdgeS005G032082P03LogP2 q11EdgeS005G032082P03LogP3 q11EdgeS005G032082P03LogP2_exact hBridge19
theorem q11EdgeS005G032082P03LogP4_exact : (q11EdgeS005G032082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G032082P03LogP4 := by
  have hBridge1 : q11EdgeS005G032082P03LogP4 = N3.frac (423921063704344705303373539945128579604961850384917813747427365785715036647013946768500161) (6322619792517449177184149321021555441090291673829393317582067736545875962277041998047304498292161) := by simp only [q11EdgeS005G032082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P03LogP3 = N3.frac (16613599896188689487038711079580308005906585999667606682283199232721) (3987243877898052211576554125242427608440393944074391425811199270985464529) := by simp only [q11EdgeS005G032082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P03LogY = N3.frac (159738876121) (1259250503897) := by simp only [q11EdgeS005G032082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (159738876121 : Int) * (159738876121 : Int) * (1585711831564848412186609 : Int) = (25516508544400184006641 : Int) * 1259250503897 * 1259250503897 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) = N3.frac (25516508544400184006641) (1585711831564848412186609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P03LogY ^ 2) = (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) := pow_two q11EdgeS005G032082P03LogY
  have hBridge10 : (q11EdgeS005G032082P03LogY ^ 2) = N3.frac (25516508544400184006641) (1585711831564848412186609) := hBridge9.trans hBridge8
  have hInt11 : (3987243877898052211576554125242427608440393944074391425811199270985464529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6322619792517449177184149321021555441090291673829393317582067736545875962277041998047304498292161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16613599896188689487038711079580308005906585999667606682283199232721 : Int) * (25516508544400184006641 : Int) * (6322619792517449177184149321021555441090291673829393317582067736545875962277041998047304498292161 : Int) = (423921063704344705303373539945128579604961850384917813747427365785715036647013946768500161 : Int) * 3987243877898052211576554125242427608440393944074391425811199270985464529 * 1585711831564848412186609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P03LogP3 * (q11EdgeS005G032082P03LogY ^ 2)) = N3.frac (423921063704344705303373539945128579604961850384917813747427365785715036647013946768500161) (6322619792517449177184149321021555441090291673829393317582067736545875962277041998047304498292161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6322619792517449177184149321021555441090291673829393317582067736545875962277041998047304498292161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6322619792517449177184149321021555441090291673829393317582067736545875962277041998047304498292161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (423921063704344705303373539945128579604961850384917813747427365785715036647013946768500161 : Int) * 6322619792517449177184149321021555441090291673829393317582067736545875962277041998047304498292161 = (423921063704344705303373539945128579604961850384917813747427365785715036647013946768500161 : Int) * 6322619792517449177184149321021555441090291673829393317582067736545875962277041998047304498292161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P03LogP3 * (q11EdgeS005G032082P03LogY ^ 2)) = q11EdgeS005G032082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P03LogY ^ 2) 3 q11EdgeS005G032082P03LogP3 q11EdgeS005G032082P03LogP4 q11EdgeS005G032082P03LogP3_exact hBridge19
theorem q11EdgeS005G032082P03LogP5_exact : (q11EdgeS005G032082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G032082P03LogP5 := by
  have hBridge1 : q11EdgeS005G032082P03LogP5 = N3.frac (10816985444163126392567412309641077117297698214417036033515020635873550679799060207214077735868300672919233569201) (10025853011481006184865229250899559518014359775748384299127998136605458485906259676677738084700282569211184298020133872049) := by simp only [q11EdgeS005G032082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P03LogP4 = N3.frac (423921063704344705303373539945128579604961850384917813747427365785715036647013946768500161) (6322619792517449177184149321021555441090291673829393317582067736545875962277041998047304498292161) := by simp only [q11EdgeS005G032082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P03LogY = N3.frac (159738876121) (1259250503897) := by simp only [q11EdgeS005G032082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (159738876121 : Int) * (159738876121 : Int) * (1585711831564848412186609 : Int) = (25516508544400184006641 : Int) * 1259250503897 * 1259250503897 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) = N3.frac (25516508544400184006641) (1585711831564848412186609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P03LogY ^ 2) = (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) := pow_two q11EdgeS005G032082P03LogY
  have hBridge10 : (q11EdgeS005G032082P03LogY ^ 2) = N3.frac (25516508544400184006641) (1585711831564848412186609) := hBridge9.trans hBridge8
  have hInt11 : (6322619792517449177184149321021555441090291673829393317582067736545875962277041998047304498292161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10025853011481006184865229250899559518014359775748384299127998136605458485906259676677738084700282569211184298020133872049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (423921063704344705303373539945128579604961850384917813747427365785715036647013946768500161 : Int) * (25516508544400184006641 : Int) * (10025853011481006184865229250899559518014359775748384299127998136605458485906259676677738084700282569211184298020133872049 : Int) = (10816985444163126392567412309641077117297698214417036033515020635873550679799060207214077735868300672919233569201 : Int) * 6322619792517449177184149321021555441090291673829393317582067736545875962277041998047304498292161 * 1585711831564848412186609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P03LogP4 * (q11EdgeS005G032082P03LogY ^ 2)) = N3.frac (10816985444163126392567412309641077117297698214417036033515020635873550679799060207214077735868300672919233569201) (10025853011481006184865229250899559518014359775748384299127998136605458485906259676677738084700282569211184298020133872049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10025853011481006184865229250899559518014359775748384299127998136605458485906259676677738084700282569211184298020133872049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10025853011481006184865229250899559518014359775748384299127998136605458485906259676677738084700282569211184298020133872049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10816985444163126392567412309641077117297698214417036033515020635873550679799060207214077735868300672919233569201 : Int) * 10025853011481006184865229250899559518014359775748384299127998136605458485906259676677738084700282569211184298020133872049 = (10816985444163126392567412309641077117297698214417036033515020635873550679799060207214077735868300672919233569201 : Int) * 10025853011481006184865229250899559518014359775748384299127998136605458485906259676677738084700282569211184298020133872049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P03LogP4 * (q11EdgeS005G032082P03LogY ^ 2)) = q11EdgeS005G032082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P03LogY ^ 2) 4 q11EdgeS005G032082P03LogP4 q11EdgeS005G032082P03LogP5 q11EdgeS005G032082P03LogP4_exact hBridge19
theorem q11EdgeS005G032082P03LogP6_exact : (q11EdgeS005G032082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G032082P03LogP6 := by
  have hBridge1 : q11EdgeS005G032082P03LogP6 = N3.frac (276011701510640834100520851201897837537651196633140899126554175397583480141429401028629382158872986700063983070841827088857763117063841) (15898113741835497493476345679981461179942109254825732276887202274882042678157431626836007217056053163941283410310008730445876764042527997917191841) := by simp only [q11EdgeS005G032082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082P03LogP5 = N3.frac (10816985444163126392567412309641077117297698214417036033515020635873550679799060207214077735868300672919233569201) (10025853011481006184865229250899559518014359775748384299127998136605458485906259676677738084700282569211184298020133872049) := by simp only [q11EdgeS005G032082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P03LogY = N3.frac (159738876121) (1259250503897) := by simp only [q11EdgeS005G032082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (159738876121 : Int) * (159738876121 : Int) * (1585711831564848412186609 : Int) = (25516508544400184006641 : Int) * 1259250503897 * 1259250503897 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) = N3.frac (25516508544400184006641) (1585711831564848412186609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P03LogY ^ 2) = (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) := pow_two q11EdgeS005G032082P03LogY
  have hBridge10 : (q11EdgeS005G032082P03LogY ^ 2) = N3.frac (25516508544400184006641) (1585711831564848412186609) := hBridge9.trans hBridge8
  have hInt11 : (10025853011481006184865229250899559518014359775748384299127998136605458485906259676677738084700282569211184298020133872049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15898113741835497493476345679981461179942109254825732276887202274882042678157431626836007217056053163941283410310008730445876764042527997917191841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10816985444163126392567412309641077117297698214417036033515020635873550679799060207214077735868300672919233569201 : Int) * (25516508544400184006641 : Int) * (15898113741835497493476345679981461179942109254825732276887202274882042678157431626836007217056053163941283410310008730445876764042527997917191841 : Int) = (276011701510640834100520851201897837537651196633140899126554175397583480141429401028629382158872986700063983070841827088857763117063841 : Int) * 10025853011481006184865229250899559518014359775748384299127998136605458485906259676677738084700282569211184298020133872049 * 1585711831564848412186609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082P03LogP5 * (q11EdgeS005G032082P03LogY ^ 2)) = N3.frac (276011701510640834100520851201897837537651196633140899126554175397583480141429401028629382158872986700063983070841827088857763117063841) (15898113741835497493476345679981461179942109254825732276887202274882042678157431626836007217056053163941283410310008730445876764042527997917191841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15898113741835497493476345679981461179942109254825732276887202274882042678157431626836007217056053163941283410310008730445876764042527997917191841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15898113741835497493476345679981461179942109254825732276887202274882042678157431626836007217056053163941283410310008730445876764042527997917191841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (276011701510640834100520851201897837537651196633140899126554175397583480141429401028629382158872986700063983070841827088857763117063841 : Int) * 15898113741835497493476345679981461179942109254825732276887202274882042678157431626836007217056053163941283410310008730445876764042527997917191841 = (276011701510640834100520851201897837537651196633140899126554175397583480141429401028629382158872986700063983070841827088857763117063841 : Int) * 15898113741835497493476345679981461179942109254825732276887202274882042678157431626836007217056053163941283410310008730445876764042527997917191841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082P03LogP5 * (q11EdgeS005G032082P03LogY ^ 2)) = q11EdgeS005G032082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P03LogY ^ 2) 5 q11EdgeS005G032082P03LogP5 q11EdgeS005G032082P03LogP6 q11EdgeS005G032082P03LogP5_exact hBridge19
def q11EdgeS005G032082P03LogPositive : QI := ⟨((-120415317473 : Rat) / 274877906944), ((-60207658735 : Rat) / 137438953472)⟩
theorem q11EdgeS005G032082P03LogPositive_exact : logPos q11EdgeS005G032082P03LogArgument q11EdgeS005G032082P03LogK = q11EdgeS005G032082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G032082P03LogArgument q11EdgeS005G032082P03LogK q11EdgeS005G032082P03LogDown q11EdgeS005G032082P03LogUp q11EdgeS005G032082P03LogY q11EdgeS005G032082P03LogH0 q11EdgeS005G032082P03LogP6 q11EdgeS005G032082P03LogPositive
    q11EdgeS005G032082P03LogDown_exact q11EdgeS005G032082P03LogUp_exact q11EdgeS005G032082P03LogY_exact q11EdgeS005G032082P03LogH0_exact q11EdgeS005G032082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P03LogDown = N3.frac (709494690009) (549755813888) := by simp only [q11EdgeS005G032082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082P03LogUp = N3.frac (1418989380019) (1099511627776) := by simp only [q11EdgeS005G032082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082P03LogY = N3.frac (159738876121) (1259250503897) := by simp only [q11EdgeS005G032082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G032082P03LogH0 = N3.frac (3175248928411996886858358243731798558786203865606529256730463132354338388957140005560150606711382318617167614229717594386052) (3158143698616516948232547214033361248174523329360741054225319413030719423060471798153487496680589009301523053876342169695435) := by simp only [q11EdgeS005G032082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082P03LogP6 = N3.frac (276011701510640834100520851201897837537651196633140899126554175397583480141429401028629382158872986700063983070841827088857763117063841) (15898113741835497493476345679981461179942109254825732276887202274882042678157431626836007217056053163941283410310008730445876764042527997917191841) := by simp only [q11EdgeS005G032082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (709494690009 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G032082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1259250503897 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1259250503897 ≤ (159738876121 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G032082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3158143698616516948232547214033361248174523329360741054225319413030719423060471798153487496680589009301523053876342169695435 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3976894043861984268828875742807353661532401373895295267422568471834709701429324233727336804342920824821702925603346156316166806770610195 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (159738876121 : Int) * (3175248928411996886858358243731798558786203865606529256730463132354338388957140005560150606711382318617167614229717594386052 : Int) * (3976894043861984268828875742807353661532401373895295267422568471834709701429324233727336804342920824821702925603346156316166806770610195 : Int) = (507210695228941967960104940368912894730475755411972709469629655786107286990539301726626148979572491394257489553333975646447685478264292 : Int) * 1259250503897 * 3158143698616516948232547214033361248174523329360741054225319413030719423060471798153487496680589009301523053876342169695435 := by decide +kernel
  have hBridge21 : (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogH0) = N3.frac (507210695228941967960104940368912894730475755411972709469629655786107286990539301726626148979572491394257489553333975646447685478264292) (3976894043861984268828875742807353661532401373895295267422568471834709701429324233727336804342920824821702925603346156316166806770610195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (3976894043861984268828875742807353661532401373895295267422568471834709701429324233727336804342920824821702925603346156316166806770610195 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3976894043861984268828875742807353661532401373895295267422568471834709701429324233727336804342920824821702925603346156316166806770610195 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (507210695228941967960104940368912894730475755411972709469629655786107286990539301726626148979572491394257489553333975646447685478264292 : Int) * (3976894043861984268828875742807353661532401373895295267422568471834709701429324233727336804342920824821702925603346156316166806770610195 : Int) = (1014421390457883935920209880737825789460951510823945418939259311572214573981078603453252297959144982788514979106667951292895370956528584 : Int) * 1 * 3976894043861984268828875742807353661532401373895295267422568471834709701429324233727336804342920824821702925603346156316166806770610195 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogH0)) = N3.frac (1014421390457883935920209880737825789460951510823945418939259311572214573981078603453252297959144982788514979106667951292895370956528584) (3976894043861984268828875742807353661532401373895295267422568471834709701429324233727336804342920824821702925603346156316166806770610195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (15898113741835497493476345679981461179942109254825732276887202274882042678157431626836007217056053163941283410310008730445876764042527997917191841 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (20019707740418170388341768767766814096460445268428330548592226591275776948706405171588566555861363599587082284953765098796439560606517152114954392258467104377 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (159738876121 : Int) * (276011701510640834100520851201897837537651196633140899126554175397583480141429401028629382158872986700063983070841827088857763117063841 : Int) * (20019707740418170388341768767766814096460445268428330548592226591275776948706405171588566555861363599587082284953765098796439560606517152114954392258467104377 : Int) = (44089798995554684761707212711717432630524648172288706368715194525429893457067854650779458851096979563454801174527043784532352281945823718747440761 : Int) * 1259250503897 * 15898113741835497493476345679981461179942109254825732276887202274882042678157431626836007217056053163941283410310008730445876764042527997917191841 := by decide +kernel
  have hBridge31 : (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogP6) = N3.frac (44089798995554684761707212711717432630524648172288706368715194525429893457067854650779458851096979563454801174527043784532352281945823718747440761) (20019707740418170388341768767766814096460445268428330548592226591275776948706405171588566555861363599587082284953765098796439560606517152114954392258467104377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1259250503897 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (159738876121 : Int) * (159738876121 : Int) * (1585711831564848412186609 : Int) = (25516508544400184006641 : Int) * 1259250503897 * 1259250503897 := by decide +kernel
  have hBridge36 : (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) = N3.frac (25516508544400184006641) (1585711831564848412186609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G032082P03LogY ^ 2) = (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogY) := pow_two q11EdgeS005G032082P03LogY
  have hBridge38 : (q11EdgeS005G032082P03LogY ^ 2) = N3.frac (25516508544400184006641) (1585711831564848412186609) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1585711831564848412186609 - (25516508544400184006641 : Int) * 1) * (1585711831564848412186609 : Int) = (1560195323020448228179968 : Int) * 1 * 1585711831564848412186609 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G032082P03LogY ^ 2)) = N3.frac (1560195323020448228179968) (1585711831564848412186609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (20019707740418170388341768767766814096460445268428330548592226591275776948706405171588566555861363599587082284953765098796439560606517152114954392258467104377 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1585711831564848412186609 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (19697560277401095716135975058486869212047513885521959251988295398782658591676033681078531818240017954125587297262370292085799533630509143193343726499611541504 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1560195323020448228179968 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (44089798995554684761707212711717432630524648172288706368715194525429893457067854650779458851096979563454801174527043784532352281945823718747440761 : Int) * 1585711831564848412186609 * (19697560277401095716135975058486869212047513885521959251988295398782658591676033681078531818240017954125587297262370292085799533630509143193343726499611541504 : Int) = (44089798995554684761707212711717432630524648172288706368715194525429893457067854650779458851096979563454801174527043784532352281945823718747440761 : Int) * 20019707740418170388341768767766814096460445268428330548592226591275776948706405171588566555861363599587082284953765098796439560606517152114954392258467104377 * (1560195323020448228179968 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogP6) / ((1 : Rat) - (q11EdgeS005G032082P03LogY ^ 2))) = N3.frac (44089798995554684761707212711717432630524648172288706368715194525429893457067854650779458851096979563454801174527043784532352281945823718747440761) (19697560277401095716135975058486869212047513885521959251988295398782658591676033681078531818240017954125587297262370292085799533630509143193343726499611541504) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (19697560277401095716135975058486869212047513885521959251988295398782658591676033681078531818240017954125587297262370292085799533630509143193343726499611541504 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (9848780138700547858067987529243434606023756942760979625994147699391329295838016840539265909120008977062793648631185146042899766815254571596671863249805770752 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (44089798995554684761707212711717432630524648172288706368715194525429893457067854650779458851096979563454801174527043784532352281945823718747440761 : Int) * (9848780138700547858067987529243434606023756942760979625994147699391329295838016840539265909120008977062793648631185146042899766815254571596671863249805770752 : Int) = (44089798995554684761707212711717432630524648172288706368715194525429893457067854650779458851096979563454801174527043784532352281945823718747440761 : Int) * 1 * 19697560277401095716135975058486869212047513885521959251988295398782658591676033681078531818240017954125587297262370292085799533630509143193343726499611541504 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogP6) / ((1 : Rat) - (q11EdgeS005G032082P03LogY ^ 2)))) = N3.frac (44089798995554684761707212711717432630524648172288706368715194525429893457067854650779458851096979563454801174527043784532352281945823718747440761) (9848780138700547858067987529243434606023756942760979625994147699391329295838016840539265909120008977062793648631185146042899766815254571596671863249805770752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G032082P03LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G032082P03LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G032082P03LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G032082P03LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1418989380019 : Int) * 549755813888 - (709494690009 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G032082P03LogUp - q11EdgeS005G032082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1418989380018 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (709494690009 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1418989380018 : Int) = (1 : Int) * 1099511627776 * (709494690009 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G032082P03LogUp - q11EdgeS005G032082P03LogDown) / q11EdgeS005G032082P03LogDown) = N3.frac (1) (1418989380018) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3976894043861984268828875742807353661532401373895295267422568471834709701429324233727336804342920824821702925603346156316166806770610195 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (9848780138700547858067987529243434606023756942760979625994147699391329295838016840539265909120008977062793648631185146042899766815254571596671863249805770752 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (147731702080508217871019812938651519090356354141414694389912215490869939437570252608088988636800134655941904729467777190643496502228818573950077948747086561280 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1014421390457883935920209880737825789460951510823945418939259311572214573981078603453252297959144982788514979106667951292895370956528584 : Int) * 9848780138700547858067987529243434606023756942760979625994147699391329295838016840539265909120008977062793648631185146042899766815254571596671863249805770752 - (44089798995554684761707212711717432630524648172288706368715194525429893457067854650779458851096979563454801174527043784532352281945823718747440761 : Int) * 3976894043861984268828875742807353661532401373895295267422568471834709701429324233727336804342920824821702925603346156316166806770610195) * (147731702080508217871019812938651519090356354141414694389912215490869939437570252608088988636800134655941904729467777190643496502228818573950077948747086561280 : Int) = (37683226403250330761787307848162531893482034703425608475136836649353992481821614204378557414391186490138878862974203936140165944254033055207862660753400012521 : Int) * 3976894043861984268828875742807353661532401373895295267422568471834709701429324233727336804342920824821702925603346156316166806770610195 * 9848780138700547858067987529243434606023756942760979625994147699391329295838016840539265909120008977062793648631185146042899766815254571596671863249805770752 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogP6) / ((1 : Rat) - (q11EdgeS005G032082P03LogY ^ 2))))) = N3.frac (37683226403250330761787307848162531893482034703425608475136836649353992481821614204378557414391186490138878862974203936140165944254033055207862660753400012521) (147731702080508217871019812938651519090356354141414694389912215490869939437570252608088988636800134655941904729467777190643496502228818573950077948747086561280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G032082P03LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (147731702080508217871019812938651519090356354141414694389912215490869939437570252608088988636800134655941904729467777190643496502228818573950077948747086561280 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (14088792999316045558073025983681823643718371786252469481459828900420183128125214825447939742736829248041334603258874625267362261031038148303039355158528000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((37683226403250330761787307848162531893482034703425608475136836649353992481821614204378557414391186490138878862974203936140165944254033055207862660753400012521 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 147731702080508217871019812938651519090356354141414694389912215490869939437570252608088988636800134655941904729467777190643496502228818573950077948747086561280) * (14088792999316045558073025983681823643718371786252469481459828900420183128125214825447939742736829248041334603258874625267362261031038148303039355158528000000000000000000000 : Int) = (-6171854626958441453423847924887774270806917388296378209246585153971302607249646514432064651394622926917959219496775011100464641864899795296399295161045978750470668829151079 : Int) * 147731702080508217871019812938651519090356354141414694389912215490869939437570252608088988636800134655941904729467777190643496502228818573950077948747086561280 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogP6) / ((1 : Rat) - (q11EdgeS005G032082P03LogY ^ 2))))) + ((q11EdgeS005G032082P03LogK : Rat) * L2.hi)) = N3.frac (-6171854626958441453423847924887774270806917388296378209246585153971302607249646514432064651394622926917959219496775011100464641864899795296399295161045978750470668829151079) (14088792999316045558073025983681823643718371786252469481459828900420183128125214825447939742736829248041334603258874625267362261031038148303039355158528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3976894043861984268828875742807353661532401373895295267422568471834709701429324233727336804342920824821702925603346156316166806770610195 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (9848780138700547858067987529243434606023756942760979625994147699391329295838016840539265909120008977062793648631185146042899766815254571596671863249805770752 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (147731702080508217871019812938651519090356354141414694389912215490869939437570252608088988636800134655941904729467777190643496502228818573950077948747086561280 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1014421390457883935920209880737825789460951510823945418939259311572214573981078603453252297959144982788514979106667951292895370956528584 : Int) * 9848780138700547858067987529243434606023756942760979625994147699391329295838016840539265909120008977062793648631185146042899766815254571596671863249805770752 + (44089798995554684761707212711717432630524648172288706368715194525429893457067854650779458851096979563454801174527043784532352281945823718747440761 : Int) * 3976894043861984268828875742807353661532401373895295267422568471834709701429324233727336804342920824821702925603346156316166806770610195) * (147731702080508217871019812938651519090356354141414694389912215490869939437570252608088988636800134655941904729467777190643496502228818573950077948747086561280 : Int) = (37683226404573024731653948391013748274833557682341347920305497840415448317584511008090593053914570255671788249877847971375977257790003623666237372315823235351 : Int) * 3976894043861984268828875742807353661532401373895295267422568471834709701429324233727336804342920824821702925603346156316166806770610195 * 9848780138700547858067987529243434606023756942760979625994147699391329295838016840539265909120008977062793648631185146042899766815254571596671863249805770752 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogP6) / ((1 : Rat) - (q11EdgeS005G032082P03LogY ^ 2))))) = N3.frac (37683226404573024731653948391013748274833557682341347920305497840415448317584511008090593053914570255671788249877847971375977257790003623666237372315823235351) (147731702080508217871019812938651519090356354141414694389912215490869939437570252608088988636800134655941904729467777190643496502228818573950077948747086561280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (147731702080508217871019812938651519090356354141414694389912215490869939437570252608088988636800134655941904729467777190643496502228818573950077948747086561280 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1418989380018 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (147731702080508217871019812938651519090356354141414694389912215490869939437570252608088988636800134655941904729467777190643496502228818573950077948747086561280 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((37683226404573024731653948391013748274833557682341347920305497840415448317584511008090593053914570255671788249877847971375977257790003623666237372315823235351 : Int) * 1418989380018 + (1 : Int) * 147731702080508217871019812938651519090356354141414694389912215490869939437570252608088988636800134655941904729467777190643496502228818573950077948747086561280) * (147731702080508217871019812938651519090356354141414694389912215490869939437570252608088988636800134655941904729467777190643496502228818573950077948747086561280 : Int) = (37683226404677135237455361949701970711623228028731214691476397718826684924358458590781901988248980445421609176120752712535559080629136516747596745490614444311 : Int) * 147731702080508217871019812938651519090356354141414694389912215490869939437570252608088988636800134655941904729467777190643496502228818573950077948747086561280 * 1418989380018 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogP6) / ((1 : Rat) - (q11EdgeS005G032082P03LogY ^ 2))))) + ((q11EdgeS005G032082P03LogUp - q11EdgeS005G032082P03LogDown) / q11EdgeS005G032082P03LogDown)) = N3.frac (37683226404677135237455361949701970711623228028731214691476397718826684924358458590781901988248980445421609176120752712535559080629136516747596745490614444311) (147731702080508217871019812938651519090356354141414694389912215490869939437570252608088988636800134655941904729467777190643496502228818573950077948747086561280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G032082P03LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (147731702080508217871019812938651519090356354141414694389912215490869939437570252608088988636800134655941904729467777190643496502228818573950077948747086561280 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (14088792999316045558073025983681823643718371786252469481459828900420183128125214825447939742736829248041334603258874625267362261031038148303039355158528000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((37683226404677135237455361949701970711623228028731214691476397718826684924358458590781901988248980445421609176120752712535559080629136516747596745490614444311 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 147731702080508217871019812938651519090356354141414694389912215490869939437570252608088988636800134655941904729467777190643496502228818573950077948747086561280) * (14088792999316045558073025983681823643718371786252469481459828900420183128125214825447939742736829248041334603258874625267362261031038148303039355158528000000000000000000000 : Int) = (-6171854626822370775111948186230781641182339566732251456829028636979295624739389117553420231410247525622219158520427191671893413732215923194579533766598342111452602618523801 : Int) * 147731702080508217871019812938651519090356354141414694389912215490869939437570252608088988636800134655941904729467777190643496502228818573950077948747086561280 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogP6) / ((1 : Rat) - (q11EdgeS005G032082P03LogY ^ 2))))) + ((q11EdgeS005G032082P03LogUp - q11EdgeS005G032082P03LogDown) / q11EdgeS005G032082P03LogDown)) + ((q11EdgeS005G032082P03LogK : Rat) * L2.lo)) = N3.frac (-6171854626822370775111948186230781641182339566732251456829028636979295624739389117553420231410247525622219158520427191671893413732215923194579533766598342111452602618523801) (14088792999316045558073025983681823643718371786252469481459828900420183128125214825447939742736829248041334603258874625267362261031038148303039355158528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (14088792999316045558073025983681823643718371786252469481459828900420183128125214825447939742736829248041334603258874625267362261031038148303039355158528000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-481661269892 : Int) * 14088792999316045558073025983681823643718371786252469481459828900420183128125214825447939742736829248041334603258874625267362261031038148303039355158528000000000000000000000 ≤ (-6171854626958441453423847924887774270806917388296378209246585153971302607249646514432064651394622926917959219496775011100464641864899795296399295161045978750470668829151079 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-6171854626958441453423847924887774270806917388296378209246585153971302607249646514432064651394622926917959219496775011100464641864899795296399295161045978750470668829151079 : Int) * 1099511627776 < ((-481661269892 : Int)+1) * 14088792999316045558073025983681823643718371786252469481459828900420183128125214825447939742736829248041334603258874625267362261031038148303039355158528000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogP6) / ((1 : Rat) - (q11EdgeS005G032082P03LogY ^ 2))))) + ((q11EdgeS005G032082P03LogK : Rat) * L2.hi))) = N3.frac (-481661269892) 1099511627776 := root129_rdn_cert (-481661269892 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (14088792999316045558073025983681823643718371786252469481459828900420183128125214825447939742736829248041334603258874625267362261031038148303039355158528000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-481661269880 : Int)-1) * 14088792999316045558073025983681823643718371786252469481459828900420183128125214825447939742736829248041334603258874625267362261031038148303039355158528000000000000000000000 < (-6171854626822370775111948186230781641182339566732251456829028636979295624739389117553420231410247525622219158520427191671893413732215923194579533766598342111452602618523801 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-6171854626822370775111948186230781641182339566732251456829028636979295624739389117553420231410247525622219158520427191671893413732215923194579533766598342111452602618523801 : Int) * 1099511627776 ≤ (-481661269880 : Int) * 14088792999316045558073025983681823643718371786252469481459828900420183128125214825447939742736829248041334603258874625267362261031038148303039355158528000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogP6) / ((1 : Rat) - (q11EdgeS005G032082P03LogY ^ 2))))) + ((q11EdgeS005G032082P03LogUp - q11EdgeS005G032082P03LogDown) / q11EdgeS005G032082P03LogDown)) + ((q11EdgeS005G032082P03LogK : Rat) * L2.lo))) = N3.frac (-481661269880) 1099511627776 := root129_rup_cert (-481661269880 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G032082P03LogPositive.lo = N3.frac (-120415317473) (274877906944) := by simp only [q11EdgeS005G032082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G032082P03LogPositive.hi = N3.frac (-60207658735) (137438953472) := by simp only [q11EdgeS005G032082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-481661269892 : Int) * 274877906944 = (-120415317473 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogP6) / ((1 : Rat) - (q11EdgeS005G032082P03LogY ^ 2))))) + ((q11EdgeS005G032082P03LogK : Rat) * L2.hi))) = q11EdgeS005G032082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-481661269880 : Int) * 137438953472 = (-60207658735 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G032082P03LogY * q11EdgeS005G032082P03LogP6) / ((1 : Rat) - (q11EdgeS005G032082P03LogY ^ 2))))) + ((q11EdgeS005G032082P03LogUp - q11EdgeS005G032082P03LogDown) / q11EdgeS005G032082P03LogDown)) + ((q11EdgeS005G032082P03LogK : Rat) * L2.lo))) = q11EdgeS005G032082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G032082P03LogValue : QI := ⟨((-120415317473 : Rat) / 274877906944), ((-60207658735 : Rat) / 137438953472)⟩
theorem q11EdgeS005G032082P03LogValue_exact : logI q11EdgeS005G032082P03LogArgument = q11EdgeS005G032082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G032082P03LogArgument q11EdgeS005G032082P03LogK q11EdgeS005G032082P03LogPositive q11EdgeS005G032082P03LogValue q11EdgeS005G032082P03LogK_exact q11EdgeS005G032082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P03LogArgument = N3.frac (1437164121207154066934097027123405658614321) (2227188849390074701746222082711977751562500) := by simp only [q11EdgeS005G032082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2227188849390074701746222082711977751562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2227188849390074701746222082711977751562500 < (1437164121207154066934097027123405658614321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G032082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P03LogPositive.lo = N3.frac (-120415317473) (274877906944) := by simp only [q11EdgeS005G032082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G032082P03LogPositive.hi = N3.frac (-60207658735) (137438953472) := by simp only [q11EdgeS005G032082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G032082P03LogValue.lo = N3.frac (-120415317473) (274877906944) := by simp only [q11EdgeS005G032082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G032082P03LogValue.hi = N3.frac (-60207658735) (137438953472) := by simp only [q11EdgeS005G032082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-120415317473 : Int) * 274877906944 = (-120415317473 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082P03LogPositive.lo = q11EdgeS005G032082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-60207658735 : Int) * 137438953472 = (-60207658735 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G032082P03LogPositive.hi = q11EdgeS005G032082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G032082P03AtanMagnitude : Rat := ((343020194226970440787 : Rat) / 204992801602500000000)
def q11EdgeS005G032082P03AtanReduced : Rat := ((204992801602500000000 : Rat) / 343020194226970440787)
def q11EdgeS005G032082P03AtanRatio : Rat := ((66965408978029559213 : Rat) / 891033190056440881574)
def q11EdgeS005G032082P03AtanDown : Rat := ((82633561411 : Rat) / 1099511627776)
def q11EdgeS005G032082P03AtanUp : Rat := ((20658390353 : Rat) / 274877906944)
def q11EdgeS005G032082P03AtanIndex : Nat := 2
theorem q11EdgeS005G032082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G032082P03AtanArgument = q11EdgeS005G032082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G032082P03AtanArgument = N3.frac (-343020194226970440787) (204992801602500000000) := by simp only [q11EdgeS005G032082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (204992801602500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-343020194226970440787 : Int) * 1 < (0 : Int) * 204992801602500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G032082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G032082P03AtanArgument) = N3.frac (343020194226970440787) (204992801602500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-343020194226970440787) (204992801602500000000))
  have hBridge8 : q11EdgeS005G032082P03AtanMagnitude = N3.frac (343020194226970440787) (204992801602500000000) := by simp only [q11EdgeS005G032082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (204992801602500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (204992801602500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (343020194226970440787 : Int) * 204992801602500000000 = (343020194226970440787 : Int) * 204992801602500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G032082P03AtanArgument) = q11EdgeS005G032082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G032082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G032082P03AtanMagnitude = q11EdgeS005G032082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G032082P03AtanMagnitude = N3.frac (343020194226970440787) (204992801602500000000) := by simp only [q11EdgeS005G032082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (204992801602500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 204992801602500000000 < (343020194226970440787 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G032082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (204992801602500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (343020194226970440787 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (343020194226970440787 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 204992801602500000000 * (343020194226970440787 : Int) = (204992801602500000000 : Int) * 1 * (343020194226970440787 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G032082P03AtanMagnitude) = N3.frac (204992801602500000000) (343020194226970440787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G032082P03AtanReduced = N3.frac (204992801602500000000) (343020194226970440787) := by simp only [q11EdgeS005G032082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (343020194226970440787 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (343020194226970440787 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (204992801602500000000 : Int) * 343020194226970440787 = (204992801602500000000 : Int) * 343020194226970440787 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G032082P03AtanMagnitude) = q11EdgeS005G032082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G032082P03AtanIndex_exact : atIdx q11EdgeS005G032082P03AtanReduced = q11EdgeS005G032082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G032082P03AtanReduced = N3.frac (204992801602500000000) (343020194226970440787) := by simp only [q11EdgeS005G032082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (343020194226970440787 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 343020194226970440787 ≤ (204992801602500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (343020194226970440787 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 343020194226970440787 ≤ (204992801602500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G032082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (343020194226970440787 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (204992801602500000000 : Int) * 8 < (5 : Int) * 343020194226970440787 := by decide +kernel
  have hBridge37 : q11EdgeS005G032082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G032082P03AtanIndex]
theorem q11EdgeS005G032082P03AtanRatio_exact : (q11EdgeS005G032082P03AtanReduced - (q11EdgeS005G032082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G032082P03AtanReduced * ((q11EdgeS005G032082P03AtanIndex : Rat) / 4)) = q11EdgeS005G032082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G032082P03AtanReduced = N3.frac (204992801602500000000) (343020194226970440787) := by simp only [q11EdgeS005G032082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G032082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G032082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G032082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G032082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (343020194226970440787 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (686040388453940881574 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((204992801602500000000 : Int) * 2 - (1 : Int) * 343020194226970440787) * (686040388453940881574 : Int) = (66965408978029559213 : Int) * 343020194226970440787 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082P03AtanReduced - ((q11EdgeS005G032082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (66965408978029559213) (686040388453940881574) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (343020194226970440787 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (343020194226970440787 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (204992801602500000000 : Int) * (1 : Int) * (343020194226970440787 : Int) = (102496400801250000000 : Int) * 343020194226970440787 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082P03AtanReduced * ((q11EdgeS005G032082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (102496400801250000000) (343020194226970440787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (343020194226970440787 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (343020194226970440787 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 343020194226970440787 + (102496400801250000000 : Int) * 1) * (343020194226970440787 : Int) = (445516595028220440787 : Int) * 1 * 343020194226970440787 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G032082P03AtanReduced * ((q11EdgeS005G032082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (445516595028220440787) (343020194226970440787) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (686040388453940881574 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (343020194226970440787 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (891033190056440881574 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (445516595028220440787 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (66965408978029559213 : Int) * 343020194226970440787 * (891033190056440881574 : Int) = (66965408978029559213 : Int) * 686040388453940881574 * (445516595028220440787 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G032082P03AtanReduced - ((q11EdgeS005G032082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082P03AtanReduced * ((q11EdgeS005G032082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (66965408978029559213) (891033190056440881574) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G032082P03AtanRatio = N3.frac (66965408978029559213) (891033190056440881574) := by simp only [q11EdgeS005G032082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (891033190056440881574 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (891033190056440881574 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (66965408978029559213 : Int) * 891033190056440881574 = (66965408978029559213 : Int) * 891033190056440881574 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G032082P03AtanReduced - ((q11EdgeS005G032082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082P03AtanReduced * ((q11EdgeS005G032082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G032082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G032082P03AtanDown_exact : rdn q11EdgeS005G032082P03AtanRatio = q11EdgeS005G032082P03AtanDown := by
  have hBridge1 : q11EdgeS005G032082P03AtanRatio = N3.frac (66965408978029559213) (891033190056440881574) := by simp only [q11EdgeS005G032082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (891033190056440881574 : Nat) := by decide +kernel
  have hInt3 : (82633561411 : Int) * 891033190056440881574 ≤ (66965408978029559213 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (66965408978029559213 : Int) * 1099511627776 < ((82633561411 : Int)+1) * 891033190056440881574 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G032082P03AtanRatio) = N3.frac (82633561411) 1099511627776 := root129_rdn_cert (82633561411 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082P03AtanDown = N3.frac (82633561411) (1099511627776) := by simp only [q11EdgeS005G032082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (82633561411 : Int) * 1099511627776 = (82633561411 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G032082P03AtanRatio) = q11EdgeS005G032082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G032082P03AtanUp_exact : rup q11EdgeS005G032082P03AtanRatio = q11EdgeS005G032082P03AtanUp := by
  have hBridge1 : q11EdgeS005G032082P03AtanRatio = N3.frac (66965408978029559213) (891033190056440881574) := by simp only [q11EdgeS005G032082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (891033190056440881574 : Nat) := by decide +kernel
  have hInt3 : ((82633561412 : Int)-1) * 891033190056440881574 < (66965408978029559213 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (66965408978029559213 : Int) * 1099511627776 ≤ (82633561412 : Int) * 891033190056440881574 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G032082P03AtanRatio) = N3.frac (82633561412) 1099511627776 := root129_rup_cert (82633561412 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082P03AtanUp = N3.frac (20658390353) (274877906944) := by simp only [q11EdgeS005G032082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (82633561412 : Int) * 274877906944 = (20658390353 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G032082P03AtanRatio) = q11EdgeS005G032082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G032082P03AtanH0 : Rat := ((8930706814374831860191105761240729758733718577920474385731584215856823763685792321185285778429000121086297949415801447448973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G032082P03AtanH1 : Rat := ((2458737862045750304643297029756705715338881604593113612590914511424733187628416031512274821318624027 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G032082P03AtanH2 : Rat := ((1219506725013818586856694794516611909608851409000276687932603458025558093693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G032082P03AtanH3 : Rat := ((144055971079635294355258824505232974924969542450415 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G032082P03AtanH4 : Rat := ((13236729266517731346969647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G032082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082P03AtanP1 : Rat := ((6828305471465508310921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G032082P03AtanP2 : Rat := ((46625755611645797733732364685118522407868241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G032082P03AtanP3 : Rat := ((318374902154214628719596679569119361630723516858224545708229359961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G032082P03AtanP4 : Rat := ((2173961086356919597935702828091820246913677695955531277277817085244105055676106016434081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G032082P03AtanP5 : Rat := ((14844470380724054502609471786665200144215262348660964060884186748122378260385893133432911978525905913848898601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G032082P03AtanP6 : Rat := ((101362578321705738634918108385810610988361586267526022806023922235659417231841636626434973312630244796159751669929711800767709921521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G032082P03AtanH6_exact : hsum (-q11EdgeS005G032082P03AtanDown ^ 2) 6 0 = q11EdgeS005G032082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G032082P03AtanDown = N3.frac (82633561411) (1099511627776) := by simp only [q11EdgeS005G032082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82633561411 : Int) * (82633561411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6828305471465508310921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P03AtanDown ^ 2) = (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) := pow_two q11EdgeS005G032082P03AtanDown
  have hBridge8 : (q11EdgeS005G032082P03AtanDown ^ 2) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P03AtanDown ^ 2)) = N3.frac (-6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G032082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G032082P03AtanH5_exact : hsum (-q11EdgeS005G032082P03AtanDown ^ 2) 5 1 = q11EdgeS005G032082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G032082P03AtanDown = N3.frac (82633561411) (1099511627776) := by simp only [q11EdgeS005G032082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82633561411 : Int) * (82633561411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6828305471465508310921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P03AtanDown ^ 2) = (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) := pow_two q11EdgeS005G032082P03AtanDown
  have hBridge8 : (q11EdgeS005G032082P03AtanDown ^ 2) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P03AtanDown ^ 2)) = N3.frac (-6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6828305471465508310921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P03AtanDown ^ 2)) * q11EdgeS005G032082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082P03AtanDown ^ 2)) * q11EdgeS005G032082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082P03AtanDown ^ 2)) * q11EdgeS005G032082P03AtanH6)) = q11EdgeS005G032082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P03AtanDown ^ 2) 5 0 q11EdgeS005G032082P03AtanH6 q11EdgeS005G032082P03AtanH5 q11EdgeS005G032082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e460db2190ab48d4 : q11EdgeS005G032082P03AtanH4 = N3.frac (13236729266517731346969647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G032082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P03AtanH4_exact : hsum (-q11EdgeS005G032082P03AtanDown ^ 2) 4 2 = q11EdgeS005G032082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G032082P03AtanDown = N3.frac (82633561411) (1099511627776) := by simp only [q11EdgeS005G032082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82633561411 : Int) * (82633561411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6828305471465508310921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P03AtanDown ^ 2) = (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) := pow_two q11EdgeS005G032082P03AtanDown
  have hBridge8 : (q11EdgeS005G032082P03AtanDown ^ 2) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P03AtanDown ^ 2)) = N3.frac (-6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P03AtanH4 = N3.frac (13236729266517731346969647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e460db2190ab48d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6828305471465508310921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6828305471465508310921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P03AtanDown ^ 2)) * q11EdgeS005G032082P03AtanH5) = N3.frac (-6828305471465508310921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6828305471465508310921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13236729266517731346969647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082P03AtanDown ^ 2)) * q11EdgeS005G032082P03AtanH5)) = N3.frac (13236729266517731346969647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13236729266517731346969647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13236729266517731346969647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082P03AtanDown ^ 2)) * q11EdgeS005G032082P03AtanH5)) = q11EdgeS005G032082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P03AtanDown ^ 2) 4 1 q11EdgeS005G032082P03AtanH5 q11EdgeS005G032082P03AtanH4 q11EdgeS005G032082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5668a067d2e89a8c : q11EdgeS005G032082P03AtanH3 = N3.frac (144055971079635294355258824505232974924969542450415) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G032082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P03AtanH3_exact : hsum (-q11EdgeS005G032082P03AtanDown ^ 2) 3 3 = q11EdgeS005G032082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G032082P03AtanDown = N3.frac (82633561411) (1099511627776) := by simp only [q11EdgeS005G032082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82633561411 : Int) * (82633561411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6828305471465508310921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P03AtanDown ^ 2) = (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) := pow_two q11EdgeS005G032082P03AtanDown
  have hBridge8 : (q11EdgeS005G032082P03AtanDown ^ 2) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P03AtanDown ^ 2)) = N3.frac (-6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P03AtanH3 = N3.frac (144055971079635294355258824505232974924969542450415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5668a067d2e89a8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P03AtanH4 = N3.frac (13236729266517731346969647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e460db2190ab48d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6828305471465508310921 : Int) * (13236729266517731346969647 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-90384430874870649557996276239863431566825614887 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P03AtanDown ^ 2)) * q11EdgeS005G032082P03AtanH4) = N3.frac (-90384430874870649557996276239863431566825614887) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-90384430874870649557996276239863431566825614887 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144055971079635294355258824505232974924969542450415 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082P03AtanDown ^ 2)) * q11EdgeS005G032082P03AtanH4)) = N3.frac (144055971079635294355258824505232974924969542450415) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144055971079635294355258824505232974924969542450415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144055971079635294355258824505232974924969542450415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082P03AtanDown ^ 2)) * q11EdgeS005G032082P03AtanH4)) = q11EdgeS005G032082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P03AtanDown ^ 2) 3 2 q11EdgeS005G032082P03AtanH4 q11EdgeS005G032082P03AtanH3 q11EdgeS005G032082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2451fa191c74fe65 : q11EdgeS005G032082P03AtanH2 = N3.frac (1219506725013818586856694794516611909608851409000276687932603458025558093693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G032082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P03AtanH2_exact : hsum (-q11EdgeS005G032082P03AtanDown ^ 2) 2 4 = q11EdgeS005G032082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G032082P03AtanDown = N3.frac (82633561411) (1099511627776) := by simp only [q11EdgeS005G032082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82633561411 : Int) * (82633561411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6828305471465508310921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P03AtanDown ^ 2) = (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) := pow_two q11EdgeS005G032082P03AtanDown
  have hBridge8 : (q11EdgeS005G032082P03AtanDown ^ 2) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P03AtanDown ^ 2)) = N3.frac (-6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P03AtanH2 = N3.frac (1219506725013818586856694794516611909608851409000276687932603458025558093693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2451fa191c74fe65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P03AtanH3 = N3.frac (144055971079635294355258824505232974924969542450415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5668a067d2e89a8c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6828305471465508310921 : Int) * (144055971079635294355258824505232974924969542450415 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-983658175520350708906074699646124371918986306905450009133927894045482215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P03AtanDown ^ 2)) * q11EdgeS005G032082P03AtanH3) = N3.frac (-983658175520350708906074699646124371918986306905450009133927894045482215) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-983658175520350708906074699646124371918986306905450009133927894045482215 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219506725013818586856694794516611909608851409000276687932603458025558093693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082P03AtanDown ^ 2)) * q11EdgeS005G032082P03AtanH3)) = N3.frac (1219506725013818586856694794516611909608851409000276687932603458025558093693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219506725013818586856694794516611909608851409000276687932603458025558093693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219506725013818586856694794516611909608851409000276687932603458025558093693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082P03AtanDown ^ 2)) * q11EdgeS005G032082P03AtanH3)) = q11EdgeS005G032082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P03AtanDown ^ 2) 2 3 q11EdgeS005G032082P03AtanH3 q11EdgeS005G032082P03AtanH2 q11EdgeS005G032082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_19698658272c7ecc : q11EdgeS005G032082P03AtanH1 = N3.frac (2458737862045750304643297029756705715338881604593113612590914511424733187628416031512274821318624027) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G032082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P03AtanH1_exact : hsum (-q11EdgeS005G032082P03AtanDown ^ 2) 1 5 = q11EdgeS005G032082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G032082P03AtanDown = N3.frac (82633561411) (1099511627776) := by simp only [q11EdgeS005G032082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82633561411 : Int) * (82633561411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6828305471465508310921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P03AtanDown ^ 2) = (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) := pow_two q11EdgeS005G032082P03AtanDown
  have hBridge8 : (q11EdgeS005G032082P03AtanDown ^ 2) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P03AtanDown ^ 2)) = N3.frac (-6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P03AtanH1 = N3.frac (2458737862045750304643297029756705715338881604593113612590914511424733187628416031512274821318624027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_19698658272c7ecc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P03AtanH2 = N3.frac (1219506725013818586856694794516611909608851409000276687932603458025558093693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2451fa191c74fe65
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6828305471465508310921 : Int) * (1219506725013818586856694794516611909608851409000276687932603458025558093693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8327164442900840522953040869126977027242118728820336697918545609930595648223803764246389093121253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P03AtanDown ^ 2)) * q11EdgeS005G032082P03AtanH2) = N3.frac (-8327164442900840522953040869126977027242118728820336697918545609930595648223803764246389093121253) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8327164442900840522953040869126977027242118728820336697918545609930595648223803764246389093121253 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2458737862045750304643297029756705715338881604593113612590914511424733187628416031512274821318624027 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082P03AtanDown ^ 2)) * q11EdgeS005G032082P03AtanH2)) = N3.frac (2458737862045750304643297029756705715338881604593113612590914511424733187628416031512274821318624027) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2458737862045750304643297029756705715338881604593113612590914511424733187628416031512274821318624027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2458737862045750304643297029756705715338881604593113612590914511424733187628416031512274821318624027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082P03AtanDown ^ 2)) * q11EdgeS005G032082P03AtanH2)) = q11EdgeS005G032082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P03AtanDown ^ 2) 1 4 q11EdgeS005G032082P03AtanH2 q11EdgeS005G032082P03AtanH1 q11EdgeS005G032082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_49c554feb52e170b : q11EdgeS005G032082P03AtanH0 = N3.frac (8930706814374831860191105761240729758733718577920474385731584215856823763685792321185285778429000121086297949415801447448973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G032082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P03AtanH0_exact : hsum (-q11EdgeS005G032082P03AtanDown ^ 2) 0 6 = q11EdgeS005G032082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G032082P03AtanDown = N3.frac (82633561411) (1099511627776) := by simp only [q11EdgeS005G032082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82633561411 : Int) * (82633561411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6828305471465508310921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082P03AtanDown ^ 2) = (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) := pow_two q11EdgeS005G032082P03AtanDown
  have hBridge8 : (q11EdgeS005G032082P03AtanDown ^ 2) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082P03AtanDown ^ 2)) = N3.frac (-6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082P03AtanH0 = N3.frac (8930706814374831860191105761240729758733718577920474385731584215856823763685792321185285778429000121086297949415801447448973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_49c554feb52e170b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082P03AtanH1 = N3.frac (2458737862045750304643297029756705715338881604593113612590914511424733187628416031512274821318624027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_19698658272c7ecc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6828305471465508310921 : Int) * (2458737862045750304643297029756705715338881604593113612590914511424733187628416031512274821318624027 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-16789013196306402966654169749706385818711994232785086226650454556520246602562418206435370686677464839106541469768617098867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082P03AtanDown ^ 2)) * q11EdgeS005G032082P03AtanH1) = N3.frac (-16789013196306402966654169749706385818711994232785086226650454556520246602562418206435370686677464839106541469768617098867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-16789013196306402966654169749706385818711994232785086226650454556520246602562418206435370686677464839106541469768617098867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8930706814374831860191105761240729758733718577920474385731584215856823763685792321185285778429000121086297949415801447448973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082P03AtanDown ^ 2)) * q11EdgeS005G032082P03AtanH1)) = N3.frac (8930706814374831860191105761240729758733718577920474385731584215856823763685792321185285778429000121086297949415801447448973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8930706814374831860191105761240729758733718577920474385731584215856823763685792321185285778429000121086297949415801447448973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8930706814374831860191105761240729758733718577920474385731584215856823763685792321185285778429000121086297949415801447448973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082P03AtanDown ^ 2)) * q11EdgeS005G032082P03AtanH1)) = q11EdgeS005G032082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082P03AtanDown ^ 2) 0 5 q11EdgeS005G032082P03AtanH1 q11EdgeS005G032082P03AtanH0 q11EdgeS005G032082P03AtanH1_exact hBridge33
theorem q11EdgeS005G032082P03AtanP0_exact : (q11EdgeS005G032082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G032082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G032082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5515cea8c88239b7 : q11EdgeS005G032082P03AtanP1 = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G032082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P03AtanP1_exact : (q11EdgeS005G032082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G032082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G032082P03AtanP1 = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5515cea8c88239b7
  have hBridge2 : q11EdgeS005G032082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082P03AtanDown = N3.frac (82633561411) (1099511627776) := by simp only [q11EdgeS005G032082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82633561411 : Int) * (82633561411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6828305471465508310921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P03AtanDown ^ 2) = (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) := pow_two q11EdgeS005G032082P03AtanDown
  have hBridge10 : (q11EdgeS005G032082P03AtanDown ^ 2) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6828305471465508310921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6828305471465508310921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P03AtanP0 * (q11EdgeS005G032082P03AtanDown ^ 2)) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6828305471465508310921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6828305471465508310921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P03AtanP0 * (q11EdgeS005G032082P03AtanDown ^ 2)) = q11EdgeS005G032082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P03AtanDown ^ 2) 0 q11EdgeS005G032082P03AtanP0 q11EdgeS005G032082P03AtanP1 q11EdgeS005G032082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cec10ca8349a15a1 : q11EdgeS005G032082P03AtanP2 = N3.frac (46625755611645797733732364685118522407868241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G032082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P03AtanP2_exact : (q11EdgeS005G032082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G032082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G032082P03AtanP2 = N3.frac (46625755611645797733732364685118522407868241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cec10ca8349a15a1
  have hBridge2 : q11EdgeS005G032082P03AtanP1 = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5515cea8c88239b7
  have hBridge3 : q11EdgeS005G032082P03AtanDown = N3.frac (82633561411) (1099511627776) := by simp only [q11EdgeS005G032082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82633561411 : Int) * (82633561411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6828305471465508310921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P03AtanDown ^ 2) = (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) := pow_two q11EdgeS005G032082P03AtanDown
  have hBridge10 : (q11EdgeS005G032082P03AtanDown ^ 2) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6828305471465508310921 : Int) * (6828305471465508310921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (46625755611645797733732364685118522407868241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P03AtanP1 * (q11EdgeS005G032082P03AtanDown ^ 2)) = N3.frac (46625755611645797733732364685118522407868241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46625755611645797733732364685118522407868241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (46625755611645797733732364685118522407868241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P03AtanP1 * (q11EdgeS005G032082P03AtanDown ^ 2)) = q11EdgeS005G032082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P03AtanDown ^ 2) 1 q11EdgeS005G032082P03AtanP1 q11EdgeS005G032082P03AtanP2 q11EdgeS005G032082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7783d5ddadc9babb : q11EdgeS005G032082P03AtanP3 = N3.frac (318374902154214628719596679569119361630723516858224545708229359961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G032082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P03AtanP3_exact : (q11EdgeS005G032082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G032082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G032082P03AtanP3 = N3.frac (318374902154214628719596679569119361630723516858224545708229359961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7783d5ddadc9babb
  have hBridge2 : q11EdgeS005G032082P03AtanP2 = N3.frac (46625755611645797733732364685118522407868241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cec10ca8349a15a1
  have hBridge3 : q11EdgeS005G032082P03AtanDown = N3.frac (82633561411) (1099511627776) := by simp only [q11EdgeS005G032082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82633561411 : Int) * (82633561411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6828305471465508310921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P03AtanDown ^ 2) = (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) := pow_two q11EdgeS005G032082P03AtanDown
  have hBridge10 : (q11EdgeS005G032082P03AtanDown ^ 2) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46625755611645797733732364685118522407868241 : Int) * (6828305471465508310921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (318374902154214628719596679569119361630723516858224545708229359961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P03AtanP2 * (q11EdgeS005G032082P03AtanDown ^ 2)) = N3.frac (318374902154214628719596679569119361630723516858224545708229359961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (318374902154214628719596679569119361630723516858224545708229359961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (318374902154214628719596679569119361630723516858224545708229359961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P03AtanP2 * (q11EdgeS005G032082P03AtanDown ^ 2)) = q11EdgeS005G032082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P03AtanDown ^ 2) 2 q11EdgeS005G032082P03AtanP2 q11EdgeS005G032082P03AtanP3 q11EdgeS005G032082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_19b393a7c9a9210f : q11EdgeS005G032082P03AtanP4 = N3.frac (2173961086356919597935702828091820246913677695955531277277817085244105055676106016434081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G032082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P03AtanP4_exact : (q11EdgeS005G032082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G032082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G032082P03AtanP4 = N3.frac (2173961086356919597935702828091820246913677695955531277277817085244105055676106016434081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_19b393a7c9a9210f
  have hBridge2 : q11EdgeS005G032082P03AtanP3 = N3.frac (318374902154214628719596679569119361630723516858224545708229359961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7783d5ddadc9babb
  have hBridge3 : q11EdgeS005G032082P03AtanDown = N3.frac (82633561411) (1099511627776) := by simp only [q11EdgeS005G032082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82633561411 : Int) * (82633561411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6828305471465508310921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P03AtanDown ^ 2) = (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) := pow_two q11EdgeS005G032082P03AtanDown
  have hBridge10 : (q11EdgeS005G032082P03AtanDown ^ 2) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (318374902154214628719596679569119361630723516858224545708229359961 : Int) * (6828305471465508310921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2173961086356919597935702828091820246913677695955531277277817085244105055676106016434081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P03AtanP3 * (q11EdgeS005G032082P03AtanDown ^ 2)) = N3.frac (2173961086356919597935702828091820246913677695955531277277817085244105055676106016434081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2173961086356919597935702828091820246913677695955531277277817085244105055676106016434081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2173961086356919597935702828091820246913677695955531277277817085244105055676106016434081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P03AtanP3 * (q11EdgeS005G032082P03AtanDown ^ 2)) = q11EdgeS005G032082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P03AtanDown ^ 2) 3 q11EdgeS005G032082P03AtanP3 q11EdgeS005G032082P03AtanP4 q11EdgeS005G032082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7cc5e1e19e40c315 : q11EdgeS005G032082P03AtanP5 = N3.frac (14844470380724054502609471786665200144215262348660964060884186748122378260385893133432911978525905913848898601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G032082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P03AtanP5_exact : (q11EdgeS005G032082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G032082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G032082P03AtanP5 = N3.frac (14844470380724054502609471786665200144215262348660964060884186748122378260385893133432911978525905913848898601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7cc5e1e19e40c315
  have hBridge2 : q11EdgeS005G032082P03AtanP4 = N3.frac (2173961086356919597935702828091820246913677695955531277277817085244105055676106016434081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_19b393a7c9a9210f
  have hBridge3 : q11EdgeS005G032082P03AtanDown = N3.frac (82633561411) (1099511627776) := by simp only [q11EdgeS005G032082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82633561411 : Int) * (82633561411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6828305471465508310921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P03AtanDown ^ 2) = (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) := pow_two q11EdgeS005G032082P03AtanDown
  have hBridge10 : (q11EdgeS005G032082P03AtanDown ^ 2) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2173961086356919597935702828091820246913677695955531277277817085244105055676106016434081 : Int) * (6828305471465508310921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (14844470380724054502609471786665200144215262348660964060884186748122378260385893133432911978525905913848898601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P03AtanP4 * (q11EdgeS005G032082P03AtanDown ^ 2)) = N3.frac (14844470380724054502609471786665200144215262348660964060884186748122378260385893133432911978525905913848898601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14844470380724054502609471786665200144215262348660964060884186748122378260385893133432911978525905913848898601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (14844470380724054502609471786665200144215262348660964060884186748122378260385893133432911978525905913848898601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P03AtanP4 * (q11EdgeS005G032082P03AtanDown ^ 2)) = q11EdgeS005G032082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P03AtanDown ^ 2) 4 q11EdgeS005G032082P03AtanP4 q11EdgeS005G032082P03AtanP5 q11EdgeS005G032082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_57007253ebb5e2e9 : q11EdgeS005G032082P03AtanP6 = N3.frac (101362578321705738634918108385810610988361586267526022806023922235659417231841636626434973312630244796159751669929711800767709921521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G032082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P03AtanP6_exact : (q11EdgeS005G032082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G032082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G032082P03AtanP6 = N3.frac (101362578321705738634918108385810610988361586267526022806023922235659417231841636626434973312630244796159751669929711800767709921521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_57007253ebb5e2e9
  have hBridge2 : q11EdgeS005G032082P03AtanP5 = N3.frac (14844470380724054502609471786665200144215262348660964060884186748122378260385893133432911978525905913848898601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7cc5e1e19e40c315
  have hBridge3 : q11EdgeS005G032082P03AtanDown = N3.frac (82633561411) (1099511627776) := by simp only [q11EdgeS005G032082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82633561411 : Int) * (82633561411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6828305471465508310921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082P03AtanDown ^ 2) = (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanDown) := pow_two q11EdgeS005G032082P03AtanDown
  have hBridge10 : (q11EdgeS005G032082P03AtanDown ^ 2) = N3.frac (6828305471465508310921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14844470380724054502609471786665200144215262348660964060884186748122378260385893133432911978525905913848898601 : Int) * (6828305471465508310921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (101362578321705738634918108385810610988361586267526022806023922235659417231841636626434973312630244796159751669929711800767709921521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082P03AtanP5 * (q11EdgeS005G032082P03AtanDown ^ 2)) = N3.frac (101362578321705738634918108385810610988361586267526022806023922235659417231841636626434973312630244796159751669929711800767709921521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101362578321705738634918108385810610988361586267526022806023922235659417231841636626434973312630244796159751669929711800767709921521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (101362578321705738634918108385810610988361586267526022806023922235659417231841636626434973312630244796159751669929711800767709921521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082P03AtanP5 * (q11EdgeS005G032082P03AtanDown ^ 2)) = q11EdgeS005G032082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082P03AtanDown ^ 2) 5 q11EdgeS005G032082P03AtanP5 q11EdgeS005G032082P03AtanP6 q11EdgeS005G032082P03AtanP5_exact hBridge19
def q11EdgeS005G032082P03AtanSeries : QI := ⟨((11598058857122431526996282079958315477771177291893762658589133125544003882373820140973746726240164162845009603535720466224401901738449174422277300759139326696149 : Rat) / (45045 * 2 ^ 520)), ((11598058857263108735784590781122381099159480974144172828830694370166607042018874263423397670050991596277850865102241495386780587738004674417537230238801268761899 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G032082P03AtanShifted : QI := ⟨((7942555513044950581190131786230555052175865513482870108962078528144061110748428627763898883022013205355164819489858476291095450892337196892028155398337154436072860803255382213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1588511102611673321059477946953759426547958128159634798483423550576056499259368589278616670452037932015452283262010518183345258280214382425364573673325602735054284275980564031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G032082P03AtanPositive : QI := ⟨((3043763493080426064935115778619320264837928434626750513094132914758466931577571741243104519087939538281883081937560100698700584811732036656056180722397386093642699670448638401 : Rat) / (859165191650390625 * 2 ^ 520)), ((15218817465415546348856561781601184260020939365395856050831503119010560970157410454682652238107398428793870457162404794498564609910657870214380712240832493472455650691522350907 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G032082P03AtanValue : QI := ⟨((-283711095117 : Rat) / 274877906944), ((-567422190233 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_951770ee7e2d57e0 : q11EdgeS005G032082P03AtanSeries.lo = N3.frac (11598058857122431526996282079958315477771177291893762658589133125544003882373820140973746726240164162845009603535720466224401901738449174422277300759139326696149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6aacd948f5b38a46 : q11EdgeS005G032082P03AtanSeries.hi = N3.frac (11598058857263108735784590781122381099159480974144172828830694370166607042018874263423397670050991596277850865102241495386780587738004674417537230238801268761899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P03AtanSeries_exact : atser q11EdgeS005G032082P03AtanRatio = q11EdgeS005G032082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G032082P03AtanRatio q11EdgeS005G032082P03AtanDown q11EdgeS005G032082P03AtanUp q11EdgeS005G032082P03AtanH0 q11EdgeS005G032082P03AtanP6 q11EdgeS005G032082P03AtanSeries
    q11EdgeS005G032082P03AtanDown_exact q11EdgeS005G032082P03AtanUp_exact q11EdgeS005G032082P03AtanH0_exact q11EdgeS005G032082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P03AtanDown = N3.frac (82633561411) (1099511627776) := by simp only [q11EdgeS005G032082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082P03AtanUp = N3.frac (20658390353) (274877906944) := by simp only [q11EdgeS005G032082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082P03AtanH0 = N3.frac (8930706814374831860191105761240729758733718577920474385731584215856823763685792321185285778429000121086297949415801447448973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_49c554feb52e170b
  have hBridge7 : q11EdgeS005G032082P03AtanP6 = N3.frac (101362578321705738634918108385810610988361586267526022806023922235659417231841636626434973312630244796159751669929711800767709921521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_57007253ebb5e2e9
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (82633561411 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G032082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (82633561411 : Int) * (8930706814374831860191105761240729758733718577920474385731584215856823763685792321185285778429000121086297949415801447448973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (737976109989278846091901104117481746072777947704983108827603366463323126459934071480856548681397720609111037633694000481557399684380903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanH0) = N3.frac (737976109989278846091901104117481746072777947704983108827603366463323126459934071480856548681397720609111037633694000481557399684380903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (82633561411 : Int) * (101362578321705738634918108385810610988361586267526022806023922235659417231841636626434973312630244796159751669929711800767709921521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8375950840523968467759620818254835204122208545110985880582164318795450867907857504797261233227377435299430016583646642142269954745839544026131 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanP6) = N3.frac (8375950840523968467759620818254835204122208545110985880582164318795450867907857504797261233227377435299430016583646642142269954745839544026131) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (8375950840523968467759620818254835204122208545110985880582164318795450867907857504797261233227377435299430016583646642142269954745839544026131 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8375950840523968467759620818254835204122208545110985880582164318795450867907857504797261233227377435299430016583646642142269954745839544026131 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanP6) / (13 : Rat)) = N3.frac (8375950840523968467759620818254835204122208545110985880582164318795450867907857504797261233227377435299430016583646642142269954745839544026131) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((737976109989278846091901104117481746072777947704983108827603366463323126459934071480856548681397720609111037633694000481557399684380903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8375950840523968467759620818254835204122208545110985880582164318795450867907857504797261233227377435299430016583646642142269954745839544026131 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11598058857122431526996282079958315477771177291893762658589133125544003882373820140973746726240164162845009603535720466224401901738449174422277300759139326696149 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanH0) - ((q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanP6) / (13 : Rat))) = N3.frac (11598058857122431526996282079958315477771177291893762658589133125544003882373820140973746726240164162845009603535720466224401901738449174422277300759139326696149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((737976109989278846091901104117481746072777947704983108827603366463323126459934071480856548681397720609111037633694000481557399684380903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8375950840523968467759620818254835204122208545110985880582164318795450867907857504797261233227377435299430016583646642142269954745839544026131 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11598058857122489572335606911059797051943447797901727225494350744676156316772549393448261327692672407865355869261347091274416826409679220353063689427179427783979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanH0) + ((q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanP6) / (13 : Rat))) = N3.frac (11598058857122489572335606911059797051943447797901727225494350744676156316772549393448261327692672407865355869261347091274416826409679220353063689427179427783979) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((20658390353 : Int) * 1099511627776 - (82633561411 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G032082P03AtanUp - q11EdgeS005G032082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11598058857122489572335606911059797051943447797901727225494350744676156316772549393448261327692672407865355869261347091274416826409679220353063689427179427783979 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11598058857263108735784590781122381099159480974144172828830694370166607042018874263423397670050991596277850865102241495386780587738004674417537230238801268761899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanH0) + ((q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G032082P03AtanUp - q11EdgeS005G032082P03AtanDown)) = N3.frac (11598058857263108735784590781122381099159480974144172828830694370166607042018874263423397670050991596277850865102241495386780587738004674417537230238801268761899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G032082P03AtanSeries.lo = N3.frac (11598058857122431526996282079958315477771177291893762658589133125544003882373820140973746726240164162845009603535720466224401901738449174422277300759139326696149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_951770ee7e2d57e0
  have hBridge52 : q11EdgeS005G032082P03AtanSeries.hi = N3.frac (11598058857263108735784590781122381099159480974144172828830694370166607042018874263423397670050991596277850865102241495386780587738004674417537230238801268761899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6aacd948f5b38a46
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11598058857122431526996282079958315477771177291893762658589133125544003882373820140973746726240164162845009603535720466224401901738449174422277300759139326696149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11598058857122431526996282079958315477771177291893762658589133125544003882373820140973746726240164162845009603535720466224401901738449174422277300759139326696149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanH0) - ((q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanP6) / (13 : Rat))) = q11EdgeS005G032082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11598058857263108735784590781122381099159480974144172828830694370166607042018874263423397670050991596277850865102241495386780587738004674417537230238801268761899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11598058857263108735784590781122381099159480974144172828830694370166607042018874263423397670050991596277850865102241495386780587738004674417537230238801268761899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanH0) + ((q11EdgeS005G032082P03AtanDown * q11EdgeS005G032082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G032082P03AtanUp - q11EdgeS005G032082P03AtanDown)) = q11EdgeS005G032082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_75ebff1e2febf8b4 : q11EdgeS005G032082P03AtanShifted.lo = N3.frac (7942555513044950581190131786230555052175865513482870108962078528144061110748428627763898883022013205355164819489858476291095450892337196892028155398337154436072860803255382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1bca44b4e77a92f2 : q11EdgeS005G032082P03AtanShifted.hi = N3.frac (1588511102611673321059477946953759426547958128159634798483423550576056499259368589278616670452037932015452283262010518183345258280214382425364573673325602735054284275980564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P03AtanShifted_exact : atanS q11EdgeS005G032082P03AtanReduced = q11EdgeS005G032082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G032082P03AtanReduced q11EdgeS005G032082P03AtanRatio q11EdgeS005G032082P03AtanIndex q11EdgeS005G032082P03AtanSeries q11EdgeS005G032082P03AtanShifted
    q11EdgeS005G032082P03AtanIndex_exact q11EdgeS005G032082P03AtanRatio_exact q11EdgeS005G032082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082P03AtanSeries.lo = N3.frac (11598058857122431526996282079958315477771177291893762658589133125544003882373820140973746726240164162845009603535720466224401901738449174422277300759139326696149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_951770ee7e2d57e0
  have hBridge9 : q11EdgeS005G032082P03AtanSeries.hi = N3.frac (11598058857263108735784590781122381099159480974144172828830694370166607042018874263423397670050991596277850865102241495386780587738004674417537230238801268761899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6aacd948f5b38a46
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11598058857122431526996282079958315477771177291893762658589133125544003882373820140973746726240164162845009603535720466224401901738449174422277300759139326696149 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7942555513044950581190131786230555052175865513482870108962078528144061110748428627763898883022013205355164819489858476291095450892337196892028155398337154436072860803255382213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G032082P03AtanSeries.lo) = N3.frac (7942555513044950581190131786230555052175865513482870108962078528144061110748428627763898883022013205355164819489858476291095450892337196892028155398337154436072860803255382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11598058857263108735784590781122381099159480974144172828830694370166607042018874263423397670050991596277850865102241495386780587738004674417537230238801268761899 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1588511102611673321059477946953759426547958128159634798483423550576056499259368589278616670452037932015452283262010518183345258280214382425364573673325602735054284275980564031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G032082P03AtanSeries.hi) = N3.frac (1588511102611673321059477946953759426547958128159634798483423550576056499259368589278616670452037932015452283262010518183345258280214382425364573673325602735054284275980564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G032082P03AtanShifted.lo = N3.frac (7942555513044950581190131786230555052175865513482870108962078528144061110748428627763898883022013205355164819489858476291095450892337196892028155398337154436072860803255382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75ebff1e2febf8b4
  have hBridge21 : q11EdgeS005G032082P03AtanShifted.hi = N3.frac (1588511102611673321059477946953759426547958128159634798483423550576056499259368589278616670452037932015452283262010518183345258280214382425364573673325602735054284275980564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bca44b4e77a92f2
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7942555513044950581190131786230555052175865513482870108962078528144061110748428627763898883022013205355164819489858476291095450892337196892028155398337154436072860803255382213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7942555513044950581190131786230555052175865513482870108962078528144061110748428627763898883022013205355164819489858476291095450892337196892028155398337154436072860803255382213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G032082P03AtanSeries.lo) = q11EdgeS005G032082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1588511102611673321059477946953759426547958128159634798483423550576056499259368589278616670452037932015452283262010518183345258280214382425364573673325602735054284275980564031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1588511102611673321059477946953759426547958128159634798483423550576056499259368589278616670452037932015452283262010518183345258280214382425364573673325602735054284275980564031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G032082P03AtanSeries.hi) = q11EdgeS005G032082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G032082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2896e7210b64a0d7 : q11EdgeS005G032082P03AtanPositive.lo = N3.frac (3043763493080426064935115778619320264837928434626750513094132914758466931577571741243104519087939538281883081937560100698700584811732036656056180722397386093642699670448638401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5b9e19279245824 : q11EdgeS005G032082P03AtanPositive.hi = N3.frac (15218817465415546348856561781601184260020939365395856050831503119010560970157410454682652238107398428793870457162404794498564609910657870214380712240832493472455650691522350907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G032082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082P03AtanPositive_exact : atanP q11EdgeS005G032082P03AtanMagnitude = q11EdgeS005G032082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G032082P03AtanMagnitude q11EdgeS005G032082P03AtanReduced q11EdgeS005G032082P03AtanShifted q11EdgeS005G032082P03AtanPositive
    q11EdgeS005G032082P03AtanReduced_exact q11EdgeS005G032082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P03AtanMagnitude = N3.frac (343020194226970440787) (204992801602500000000) := by simp only [q11EdgeS005G032082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (204992801602500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 204992801602500000000 < (343020194226970440787 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G032082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G032082P03AtanShifted.lo = N3.frac (7942555513044950581190131786230555052175865513482870108962078528144061110748428627763898883022013205355164819489858476291095450892337196892028155398337154436072860803255382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75ebff1e2febf8b4
  have hBridge24 : q11EdgeS005G032082P03AtanShifted.hi = N3.frac (1588511102611673321059477946953759426547958128159634798483423550576056499259368589278616670452037932015452283262010518183345258280214382425364573673325602735054284275980564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bca44b4e77a92f2
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1588511102611673321059477946953759426547958128159634798483423550576056499259368589278616670452037932015452283262010518183345258280214382425364573673325602735054284275980564031 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3043763493080426064935115778619320264837928434626750513094132914758466931577571741243104519087939538281883081937560100698700584811732036656056180722397386093642699670448638401 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082P03AtanShifted.hi) = N3.frac (3043763493080426064935115778619320264837928434626750513094132914758466931577571741243104519087939538281883081937560100698700584811732036656056180722397386093642699670448638401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (7942555513044950581190131786230555052175865513482870108962078528144061110748428627763898883022013205355164819489858476291095450892337196892028155398337154436072860803255382213 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (15218817465415546348856561781601184260020939365395856050831503119010560970157410454682652238107398428793870457162404794498564609910657870214380712240832493472455650691522350907 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082P03AtanShifted.lo) = N3.frac (15218817465415546348856561781601184260020939365395856050831503119010560970157410454682652238107398428793870457162404794498564609910657870214380712240832493472455650691522350907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G032082P03AtanPositive.lo = N3.frac (3043763493080426064935115778619320264837928434626750513094132914758466931577571741243104519087939538281883081937560100698700584811732036656056180722397386093642699670448638401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2896e7210b64a0d7
  have hBridge46 : q11EdgeS005G032082P03AtanPositive.hi = N3.frac (15218817465415546348856561781601184260020939365395856050831503119010560970157410454682652238107398428793870457162404794498564609910657870214380712240832493472455650691522350907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5b9e19279245824
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3043763493080426064935115778619320264837928434626750513094132914758466931577571741243104519087939538281883081937560100698700584811732036656056180722397386093642699670448638401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3043763493080426064935115778619320264837928434626750513094132914758466931577571741243104519087939538281883081937560100698700584811732036656056180722397386093642699670448638401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082P03AtanShifted.hi) = q11EdgeS005G032082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (15218817465415546348856561781601184260020939365395856050831503119010560970157410454682652238107398428793870457162404794498564609910657870214380712240832493472455650691522350907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (15218817465415546348856561781601184260020939365395856050831503119010560970157410454682652238107398428793870457162404794498564609910657870214380712240832493472455650691522350907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082P03AtanShifted.lo) = q11EdgeS005G032082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G032082P03AtanValue_exact : atanI q11EdgeS005G032082P03AtanArgument = q11EdgeS005G032082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G032082P03AtanArgument q11EdgeS005G032082P03AtanMagnitude q11EdgeS005G032082P03AtanPositive q11EdgeS005G032082P03AtanValue
    q11EdgeS005G032082P03AtanMagnitude_exact q11EdgeS005G032082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P03AtanArgument = N3.frac (-343020194226970440787) (204992801602500000000) := by simp only [q11EdgeS005G032082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (204992801602500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-343020194226970440787 : Int) * 1 < (0 : Int) * 204992801602500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G032082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082P03AtanPositive.lo = N3.frac (3043763493080426064935115778619320264837928434626750513094132914758466931577571741243104519087939538281883081937560100698700584811732036656056180722397386093642699670448638401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2896e7210b64a0d7
  have hBridge10 : q11EdgeS005G032082P03AtanPositive.hi = N3.frac (15218817465415546348856561781601184260020939365395856050831503119010560970157410454682652238107398428793870457162404794498564609910657870214380712240832493472455650691522350907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5b9e19279245824
  have hBridge11 : (-q11EdgeS005G032082P03AtanPositive.hi) = N3.frac (-15218817465415546348856561781601184260020939365395856050831503119010560970157410454682652238107398428793870457162404794498564609910657870214380712240832493472455650691522350907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (15218817465415546348856561781601184260020939365395856050831503119010560970157410454682652238107398428793870457162404794498564609910657870214380712240832493472455650691522350907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1134844380468 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-15218817465415546348856561781601184260020939365395856050831503119010560970157410454682652238107398428793870457162404794498564609910657870214380712240832493472455650691522350907 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3650183475969306973102007442239308256258708419864040261618652923191755608174667499297973102227661679045009550758150265161707082393302775764713787917434744194999910758160007168 rfl
  have hInt14 : (-15218817465415546348856561781601184260020939365395856050831503119010560970157410454682652238107398428793870457162404794498564609910657870214380712240832493472455650691522350907 : Int) * 1099511627776 < ((-1134844380468 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11094804517298864080372405547120612124901155676536945082608833044397279077730189033173717028654373596841159517894444074699312049717637977244004564608909447805000089241839992831 rfl
  have hBridge15 : (rdn (-q11EdgeS005G032082P03AtanPositive.hi)) = N3.frac (-1134844380468) 1099511627776 := root129_rdn_cert (-1134844380468 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G032082P03AtanPositive.lo) = N3.frac (-3043763493080426064935115778619320264837928434626750513094132914758466931577571741243104519087939538281883081937560100698700584811732036656056180722397386093642699670448638401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (3043763493080426064935115778619320264837928434626750513094132914758466931577571741243104519087939538281883081937560100698700584811732036656056180722397386093642699670448638401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1134844380466 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (-3043763493080426064935115778619320264837928434626750513094132914758466931577571741243104519087939538281883081937560100698700584811732036656056180722397386093642699670448638401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 731254013643161776580779332948383892964535830064326098921392140530248952246087441362228758432658474132072501311065038344282826516257889901614208380108852805918827513668173823 rfl
  have hInt19 : (-3043763493080426064935115778619320264837928434626750513094132914758466931577571741243104519087939538281883081937560100698700584811732036656056180722397386093642699670448638401 : Int) * 1099511627776 ≤ (-1134844380466 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2217743585010472434114103264923600183267436989215870969924105052987557984934883865132109267743748581045161312419453829627920999905930260700129462125159985594081172486331826176 rfl
  have hBridge20 : (rup (-q11EdgeS005G032082P03AtanPositive.lo)) = N3.frac (-1134844380466) 1099511627776 := root129_rup_cert (-1134844380466 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G032082P03AtanValue.lo = N3.frac (-283711095117) (274877906944) := by simp only [q11EdgeS005G032082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G032082P03AtanValue.hi = N3.frac (-567422190233) (549755813888) := by simp only [q11EdgeS005G032082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1134844380468 : Int) * 274877906944 = (-283711095117 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G032082P03AtanPositive.hi)) = q11EdgeS005G032082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1134844380466 : Int) * 549755813888 = (-567422190233 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G032082P03AtanPositive.lo)) = q11EdgeS005G032082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G032082P03 : EV := ⟨⟨((14268107249 : Rat) / 34359738368), ((228289715987 : Rat) / 549755813888)⟩, ⟨((-120415317473 : Rat) / 549755813888), ((-60207658735 : Rat) / 274877906944)⟩, ⟨((-283711095117 : Rat) / 274877906944), ((-567422190233 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G032082P03AtU_exact : edge q11EdgeS005G032082P03U q11EdgeS005G032082Y = q11EdgeS005G032082P03 := by
  refine q11Edge082_exact q11EdgeS005G032082P03U q11EdgeS005G032082Y q11EdgeS005G032082P03LogArgument q11EdgeS005G032082P03AtanArgument q11EdgeS005G032082P03LogValue q11EdgeS005G032082P03AtanValue q11EdgeS005G032082P03
    q11EdgeS005G032082P03LogArgument_exact q11EdgeS005G032082P03AtanArgument_exact q11EdgeS005G032082P03LogValue_exact q11EdgeS005G032082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082P03U = N3.frac (-1029060582680911322361) (1492376912643074461250) := by simp only [q11EdgeS005G032082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1492376912643074461250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-1029060582680911322361 : Int) * 1 < (0 : Int) * 1492376912643074461250 := by decide +kernel
  have hBridge19 : q11EdgeS005G032082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5213543799626461 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5213543799626461 ≤ (2148396174000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G032082P03LogValue.lo = N3.frac (-120415317473) (274877906944) := by simp only [q11EdgeS005G032082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G032082P03LogValue.hi = N3.frac (-60207658735) (137438953472) := by simp only [q11EdgeS005G032082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-120415317473 : Int) * (549755813888 : Int) = (-120415317473 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P03LogValue.lo) = N3.frac (-120415317473) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-60207658735 : Int) * (274877906944 : Int) = (-60207658735 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P03LogValue.hi) = N3.frac (-60207658735) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G032082P03AtanValue.lo = N3.frac (-283711095117) (274877906944) := by simp only [q11EdgeS005G032082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G032082P03AtanValue.hi = N3.frac (-567422190233) (549755813888) := by simp only [q11EdgeS005G032082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-60207658735 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-335085565679 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P03LogValue.hi) - (1 : Rat)) = N3.frac (-335085565679) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1492376912643074461250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (410221442118877038845540433920000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1029060582680911322361 : Int) * (-335085565679 : Int) * (410221442118877038845540433920000 : Int) = (344823347465594520808571606848119 : Int) * 1492376912643074461250 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P03LogValue.hi) - (1 : Rat))) = N3.frac (344823347465594520808571606848119) (410221442118877038845540433920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (11196000057829613505609728 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2148396174000000 : Int) * (-283711095117 : Int) * (11196000057829613505609728 : Int) = (-4761904931802444393421875 : Int) * 5213543799626461 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G032082Y * q11EdgeS005G032082P03AtanValue.lo) = N3.frac (-4761904931802444393421875) (11196000057829613505609728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (410221442118877038845540433920000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (11196000057829613505609728 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (410221442118877038845540433920000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((344823347465594520808571606848119 : Int) * 11196000057829613505609728 + (-4761904931802444393421875 : Int) * 410221442118877038845540433920000) * (410221442118877038845540433920000 : Int) = (170347150764352958233594106848119 : Int) * 410221442118877038845540433920000 * 11196000057829613505609728 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P03AtanValue.lo)) = N3.frac (170347150764352958233594106848119) (410221442118877038845540433920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-120415317473 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-670171131361 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P03LogValue.lo) - (1 : Rat)) = N3.frac (-670171131361) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1492376912643074461250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (820442884237754077691080867840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1029060582680911322361 : Int) * (-670171131361 : Int) * (820442884237754077691080867840000 : Int) = (689646694934276223365185947663321 : Int) * 1492376912643074461250 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P03LogValue.lo) - (1 : Rat))) = N3.frac (689646694934276223365185947663321) (820442884237754077691080867840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (22392000115659227011219456 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2148396174000000 : Int) * (-567422190233 : Int) * (22392000115659227011219456 : Int) = (-9523809863588104441734375 : Int) * 5213543799626461 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G032082Y * q11EdgeS005G032082P03AtanValue.hi) = N3.frac (-9523809863588104441734375) (22392000115659227011219456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (820442884237754077691080867840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (22392000115659227011219456 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (820442884237754077691080867840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((689646694934276223365185947663321 : Int) * 22392000115659227011219456 + (-9523809863588104441734375 : Int) * 820442884237754077691080867840000) * (820442884237754077691080867840000 : Int) = (340694301532408076620038447663321 : Int) * 820442884237754077691080867840000 * 22392000115659227011219456 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P03AtanValue.hi)) = N3.frac (340694301532408076620038447663321) (820442884237754077691080867840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (410221442118877038845540433920000 : Nat) := by decide +kernel
  have hInt79 : (456579431968 : Int) * 410221442118877038845540433920000 ≤ (170347150764352958233594106848119 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (170347150764352958233594106848119 : Int) * 1099511627776 < ((456579431968 : Int)+1) * 410221442118877038845540433920000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P03AtanValue.lo))) = N3.frac (456579431968) 1099511627776 := root129_rdn_cert (456579431968 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (820442884237754077691080867840000 : Nat) := by decide +kernel
  have hInt83 : ((456579431974 : Int)-1) * 820442884237754077691080867840000 < (340694301532408076620038447663321 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (340694301532408076620038447663321 : Int) * 1099511627776 ≤ (456579431974 : Int) * 820442884237754077691080867840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P03AtanValue.hi))) = N3.frac (456579431974) 1099511627776 := root129_rup_cert (456579431974 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G032082P03.g.lo = N3.frac (14268107249) (34359738368) := by simp only [q11EdgeS005G032082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (456579431968 : Int) * 34359738368 = (14268107249 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P03AtanValue.lo))) = q11EdgeS005G032082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G032082P03.g.hi = N3.frac (228289715987) (549755813888) := by simp only [q11EdgeS005G032082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (456579431974 : Int) * 549755813888 = (228289715987 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082P03AtanValue.hi))) = q11EdgeS005G032082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G032082P03.l.lo = N3.frac (-120415317473) (549755813888) := by simp only [q11EdgeS005G032082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-120415317473 : Int) * 549755813888 = (-120415317473 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P03LogValue.lo) = q11EdgeS005G032082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G032082P03.l.hi = N3.frac (-60207658735) (274877906944) := by simp only [q11EdgeS005G032082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-60207658735 : Int) * 274877906944 = (-60207658735 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082P03LogValue.hi) = q11EdgeS005G032082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G032082P03.a.lo = N3.frac (-283711095117) (274877906944) := by simp only [q11EdgeS005G032082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-283711095117 : Int) * 274877906944 = (-283711095117 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G032082P03AtanValue.lo = q11EdgeS005G032082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G032082P03.a.hi = N3.frac (-567422190233) (549755813888) := by simp only [q11EdgeS005G032082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-567422190233 : Int) * 549755813888 = (-567422190233 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G032082P03AtanValue.hi = q11EdgeS005G032082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G032082P03_exact : edge (q11EdgeS005G032082X - pinnedEdge 3) q11EdgeS005G032082Y = q11EdgeS005G032082P03 := by
  rw [q11EdgeS005G032082P03U_exact]
  exact q11EdgeS005G032082P03AtU_exact

end Li2Lean.P0.Q11Data
end
