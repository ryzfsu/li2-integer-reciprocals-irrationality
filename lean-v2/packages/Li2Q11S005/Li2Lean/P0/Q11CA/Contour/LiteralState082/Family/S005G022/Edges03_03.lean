/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G022.Coordinates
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

def q11EdgeS005G022082P03U : Rat := ((-149502983003318992161 : Rat) / 450512587723579711250)
def q11EdgeS005G022082P03LogArgument : Rat := ((174916591050423840876485763859964779449921 : Rat) / 202961591697396104755468606032633376562500)
def q11EdgeS005G022082P03AtanArgument : Rat := ((-49834327667772997387 : Rat) / 130198757940625000000)
theorem q11EdgeS005G022082P03U_exact : q11EdgeS005G022082X - pinnedEdge 3 = q11EdgeS005G022082P03U := by
  have hBridge1 : q11EdgeS005G022082X = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (450512587723579711250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((528269537295673309481 : Int) * 32 - (20 : Int) * 1802050350894318845000) * (450512587723579711250 : Int) = (-149502983003318992161 : Int) * 1802050350894318845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082X - pinnedEdge 3) = N3.frac (-149502983003318992161) (450512587723579711250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G022082P03U = N3.frac (-149502983003318992161) (450512587723579711250) := by simp only [q11EdgeS005G022082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (450512587723579711250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (450512587723579711250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-149502983003318992161 : Int) * 450512587723579711250 = (-149502983003318992161 : Int) * 450512587723579711250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G022082X - pinnedEdge 3) = q11EdgeS005G022082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G022082P03LogArgument_exact : q11EdgeS005G022082P03U ^ 2 + q11EdgeS005G022082Y ^ 2 = q11EdgeS005G022082P03LogArgument := by
  have hBridge1 : q11EdgeS005G022082P03U = N3.frac (-149502983003318992161) (450512587723579711250) := by simp only [q11EdgeS005G022082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (450512587723579711250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (450512587723579711250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (202961591697396104755468606032633376562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-149502983003318992161 : Int) * (-149502983003318992161 : Int) * (202961591697396104755468606032633376562500 : Int) = (22351141926890687457257248234964779449921 : Int) * 450512587723579711250 * 450512587723579711250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P03U * q11EdgeS005G022082P03U) = N3.frac (22351141926890687457257248234964779449921) (202961591697396104755468606032633376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P03U ^ 2) = (q11EdgeS005G022082P03U * q11EdgeS005G022082P03U) := pow_two q11EdgeS005G022082P03U
  have hBridge8 : (q11EdgeS005G022082P03U ^ 2) = N3.frac (22351141926890687457257248234964779449921) (202961591697396104755468606032633376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (312477019057500000 : Int) * (312477019057500000 : Int) * (129895418686333507043499907860885361 : Int) = (97641887439061218188306250000000000 : Int) * 360410070178863769 * 360410070178863769 := by decide +kernel
  have hBridge14 : (q11EdgeS005G022082Y * q11EdgeS005G022082Y) = N3.frac (97641887439061218188306250000000000) (129895418686333507043499907860885361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G022082Y ^ 2) = (q11EdgeS005G022082Y * q11EdgeS005G022082Y) := pow_two q11EdgeS005G022082Y
  have hBridge16 : (q11EdgeS005G022082Y ^ 2) = N3.frac (97641887439061218188306250000000000) (129895418686333507043499907860885361) := hBridge15.trans hBridge14
  have hInt17 : (202961591697396104755468606032633376562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (202961591697396104755468606032633376562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((22351141926890687457257248234964779449921 : Int) * 129895418686333507043499907860885361 + (97641887439061218188306250000000000 : Int) * 202961591697396104755468606032633376562500) * (202961591697396104755468606032633376562500 : Int) = (174916591050423840876485763859964779449921 : Int) * 202961591697396104755468606032633376562500 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G022082P03U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = N3.frac (174916591050423840876485763859964779449921) (202961591697396104755468606032633376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082P03LogArgument = N3.frac (174916591050423840876485763859964779449921) (202961591697396104755468606032633376562500) := by simp only [q11EdgeS005G022082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (202961591697396104755468606032633376562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (202961591697396104755468606032633376562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (174916591050423840876485763859964779449921 : Int) * 202961591697396104755468606032633376562500 = (174916591050423840876485763859964779449921 : Int) * 202961591697396104755468606032633376562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G022082P03U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = q11EdgeS005G022082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G022082P03AtanArgument_exact : q11EdgeS005G022082P03U / q11EdgeS005G022082Y = q11EdgeS005G022082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G022082P03U = N3.frac (-149502983003318992161) (450512587723579711250) := by simp only [q11EdgeS005G022082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (450512587723579711250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (130198757940625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (312477019057500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-149502983003318992161 : Int) * 360410070178863769 * (130198757940625000000 : Int) = (-49834327667772997387 : Int) * 450512587723579711250 * (312477019057500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P03U / q11EdgeS005G022082Y) = N3.frac (-49834327667772997387) (130198757940625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G022082P03AtanArgument = N3.frac (-49834327667772997387) (130198757940625000000) := by simp only [q11EdgeS005G022082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (130198757940625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (130198757940625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-49834327667772997387 : Int) * 130198757940625000000 = (-49834327667772997387 : Int) * 130198757940625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082P03U / q11EdgeS005G022082Y) = q11EdgeS005G022082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G022082P03LogK : Int := 0
def q11EdgeS005G022082P03LogDown : Rat := ((236895592095 : Rat) / 274877906944)
def q11EdgeS005G022082P03LogUp : Rat := ((947582368381 : Rat) / 1099511627776)
def q11EdgeS005G022082P03LogY : Rat := ((-37982314849 : Rat) / 511773499039)
theorem q11EdgeS005G022082P03LogK_exact : logRed q11EdgeS005G022082P03LogArgument = q11EdgeS005G022082P03LogK := by
  have hBridge1 : q11EdgeS005G022082P03LogArgument = N3.frac (174916591050423840876485763859964779449921) (202961591697396104755468606032633376562500) := by simp only [q11EdgeS005G022082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (202961591697396104755468606032633376562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-41615008770137359911431419508843680421519 : Int) * 174916591050423840876485763859964779449921 + (35864694446517321459607323048451721163988 : Int) * 202961591697396104755468606032633376562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G022082P03LogArgument.num = (174916591050423840876485763859964779449921 : Int) ∧ q11EdgeS005G022082P03LogArgument.den = (202961591697396104755468606032633376562500 : Nat) := N3.canonical hInt2 (-41615008770137359911431419508843680421519) (35864694446517321459607323048451721163988) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 174916591050423840876485763859964779449921 := by decide +kernel
  have hInt6 : (174916591050423840876485763859964779449921 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 174916591050423840876485763859964779449921 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 202961591697396104755468606032633376562500 := by decide +kernel
  have hInt9 : (202961591697396104755468606032633376562500 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 202961591697396104755468606032633376562500 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (202961591697396104755468606032633376562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (202961591697396104755468606032633376562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (174916591050423840876485763859964779449921 : Int) * 1 * (202961591697396104755468606032633376562500 : Int) = (174916591050423840876485763859964779449921 : Int) * 202961591697396104755468606032633376562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P03LogArgument / pow2z (0 : Int)) = N3.frac (174916591050423840876485763859964779449921) (202961591697396104755468606032633376562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (202961591697396104755468606032633376562500 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (174916591050423840876485763859964779449921 : Int) * 3 ≤ (4 : Int) * 202961591697396104755468606032633376562500 := by decide +kernel
  have hBridge42 : (q11EdgeS005G022082P03LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (202961591697396104755468606032633376562500 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 202961591697396104755468606032633376562500 ≤ (174916591050423840876485763859964779449921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G022082P03LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 137 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G022082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G022082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 174916591050423840876485763859964779449921 : Int) - (Nat.log2 202961591697396104755468606032633376562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G022082P03LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G022082P03LogDown_exact : rdn (q11EdgeS005G022082P03LogArgument / pow2z q11EdgeS005G022082P03LogK) = q11EdgeS005G022082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G022082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G022082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P03LogArgument = N3.frac (174916591050423840876485763859964779449921) (202961591697396104755468606032633376562500) := by simp only [q11EdgeS005G022082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (202961591697396104755468606032633376562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (202961591697396104755468606032633376562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (174916591050423840876485763859964779449921 : Int) * 1 * (202961591697396104755468606032633376562500 : Int) = (174916591050423840876485763859964779449921 : Int) * 202961591697396104755468606032633376562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P03LogArgument / pow2z q11EdgeS005G022082P03LogK) = N3.frac (174916591050423840876485763859964779449921) (202961591697396104755468606032633376562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202961591697396104755468606032633376562500 : Nat) := by decide +kernel
  have hInt17 : (947582368380 : Int) * 202961591697396104755468606032633376562500 ≤ (174916591050423840876485763859964779449921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (174916591050423840876485763859964779449921 : Int) * 1099511627776 < ((947582368380 : Int)+1) * 202961591697396104755468606032633376562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G022082P03LogArgument / pow2z q11EdgeS005G022082P03LogK)) = N3.frac (947582368380) 1099511627776 := root129_rdn_cert (947582368380 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082P03LogDown = N3.frac (236895592095) (274877906944) := by simp only [q11EdgeS005G022082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (947582368380 : Int) * 274877906944 = (236895592095 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G022082P03LogArgument / pow2z q11EdgeS005G022082P03LogK)) = q11EdgeS005G022082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082P03LogUp_exact : rup (q11EdgeS005G022082P03LogArgument / pow2z q11EdgeS005G022082P03LogK) = q11EdgeS005G022082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G022082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G022082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P03LogArgument = N3.frac (174916591050423840876485763859964779449921) (202961591697396104755468606032633376562500) := by simp only [q11EdgeS005G022082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (202961591697396104755468606032633376562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (202961591697396104755468606032633376562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (174916591050423840876485763859964779449921 : Int) * 1 * (202961591697396104755468606032633376562500 : Int) = (174916591050423840876485763859964779449921 : Int) * 202961591697396104755468606032633376562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P03LogArgument / pow2z q11EdgeS005G022082P03LogK) = N3.frac (174916591050423840876485763859964779449921) (202961591697396104755468606032633376562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202961591697396104755468606032633376562500 : Nat) := by decide +kernel
  have hInt17 : ((947582368381 : Int)-1) * 202961591697396104755468606032633376562500 < (174916591050423840876485763859964779449921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (174916591050423840876485763859964779449921 : Int) * 1099511627776 ≤ (947582368381 : Int) * 202961591697396104755468606032633376562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G022082P03LogArgument / pow2z q11EdgeS005G022082P03LogK)) = N3.frac (947582368381) 1099511627776 := root129_rup_cert (947582368381 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082P03LogUp = N3.frac (947582368381) (1099511627776) := by simp only [q11EdgeS005G022082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (947582368381 : Int) * 1099511627776 = (947582368381 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G022082P03LogArgument / pow2z q11EdgeS005G022082P03LogK)) = q11EdgeS005G022082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082P03LogY_exact : logCoordinate q11EdgeS005G022082P03LogDown = q11EdgeS005G022082P03LogY := by
  have hBridge1 : q11EdgeS005G022082P03LogDown = N3.frac (236895592095) (274877906944) := by simp only [q11EdgeS005G022082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((236895592095 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-37982314849 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082P03LogDown - (1 : Rat)) = N3.frac (-37982314849) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((236895592095 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (511773499039 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082P03LogDown + (1 : Rat)) = N3.frac (511773499039) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-37982314849 : Int) * 274877906944 * (511773499039 : Int) = (-37982314849 : Int) * 274877906944 * (511773499039 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G022082P03LogDown - (1 : Rat)) / (q11EdgeS005G022082P03LogDown + (1 : Rat))) = N3.frac (-37982314849) (511773499039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G022082P03LogDown = ((q11EdgeS005G022082P03LogDown - (1 : Rat)) / (q11EdgeS005G022082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G022082P03LogDown = N3.frac (-37982314849) (511773499039) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G022082P03LogY = N3.frac (-37982314849) (511773499039) := by simp only [q11EdgeS005G022082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-37982314849 : Int) * 511773499039 = (-37982314849 : Int) * 511773499039 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G022082P03LogDown = q11EdgeS005G022082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G022082P03LogH0 : Rat := ((4278390982237241900094531696873769241657716995977038727624228273761235026948171257885440815606598481977290329792898209388 : Rat) / 4270524043364308660412703679500008412301836704396759163106804956529514830258830056888768316422018703459902418356339547465)
def q11EdgeS005G022082P03LogH1 : Rat := ((5453093153991119764836305811534713073588063629495128024529343949541816819214702396558107411127523 : Rat) / 16305179523575341806254321052400064478584478449556032139363636368045942623209510617695523345686665)
def q11EdgeS005G022082P03LogH2 : Rat := ((12500076097984361842328057186695118160742090833594904150167590076213321568 : Rat) / 62254392340706181601284347773152094600967767058855412663567299254259921865)
def q11EdgeS005G022082P03LogH3 : Rat := ((6820423110523224728536573509963508287088537488239 : Rat) / 47538383249407445265258340235508368681914786946613)
def q11EdgeS005G022082P03LogH4 : Rat := ((2894017163676431766193940 : Rat) / 25929299317543512058428579)
def q11EdgeS005G022082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082P03LogP1 : Rat := ((1442656241288565892801 : Rat) / 261912114318621333923521)
def q11EdgeS005G022082P03LogP2 : Rat := ((2081257030528852853461469516570038223625601 : Rat) / 68597955626850570368338153297991873999877037441)
def q11EdgeS005G022082P03LogP3 : Rat := ((3002538444818156892779763987960483931224505873273058643725198401 : Rat) / 17966635596163400173530836298167992669831967405153077247782770347549761)
def q11EdgeS005G022082P03LogP4 : Rat := ((4331630827125778338484171871598525630613133430940346968020261293752462694085422611201 : Rat) / 4705679516183359828644825700548359156878637359179230054650400106218165259223523987790915828481)
def q11EdgeS005G022082P03LogP5 : Rat := ((6249054247710957128910685345244975080537457284344994437655298869682204710430991437982844873401609267864001 : Rat) / 1232474471389410868805975087878790306580616653505558200030823941278359258371956726374824910944305542124069962007601601)
def q11EdgeS005G022082P03LogP6 : Rat := ((9015237112611036184259035499399250539066243539705506062773116561464658563561199151231082329348792963142462978091572406812956801 : Rat) / 322799994645325777964330100493337760794532648186349311745685712687035315520762492550045831432075619464716811204365440635779107626776371157121)
theorem q11EdgeS005G022082P03LogH6_exact : hsum (q11EdgeS005G022082P03LogY ^ 2) 6 0 = q11EdgeS005G022082P03LogH6 := by
  have hBridge1 : q11EdgeS005G022082P03LogY = N3.frac (-37982314849) (511773499039) := by simp only [q11EdgeS005G022082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37982314849 : Int) * (-37982314849 : Int) * (261912114318621333923521 : Int) = (1442656241288565892801 : Int) * 511773499039 * 511773499039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) = N3.frac (1442656241288565892801) (261912114318621333923521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P03LogY ^ 2) = (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) := pow_two q11EdgeS005G022082P03LogY
  have hBridge8 : (q11EdgeS005G022082P03LogY ^ 2) = N3.frac (1442656241288565892801) (261912114318621333923521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G022082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G022082P03LogH5_exact : hsum (q11EdgeS005G022082P03LogY ^ 2) 5 1 = q11EdgeS005G022082P03LogH5 := by
  have hBridge1 : q11EdgeS005G022082P03LogY = N3.frac (-37982314849) (511773499039) := by simp only [q11EdgeS005G022082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37982314849 : Int) * (-37982314849 : Int) * (261912114318621333923521 : Int) = (1442656241288565892801 : Int) * 511773499039 * 511773499039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) = N3.frac (1442656241288565892801) (261912114318621333923521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P03LogY ^ 2) = (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) := pow_two q11EdgeS005G022082P03LogY
  have hBridge8 : (q11EdgeS005G022082P03LogY ^ 2) = N3.frac (1442656241288565892801) (261912114318621333923521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1442656241288565892801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 261912114318621333923521 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P03LogY ^ 2) * q11EdgeS005G022082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082P03LogY ^ 2) * q11EdgeS005G022082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082P03LogY ^ 2) * q11EdgeS005G022082P03LogH6)) = q11EdgeS005G022082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P03LogY ^ 2) 5 0 q11EdgeS005G022082P03LogH6 q11EdgeS005G022082P03LogH5 q11EdgeS005G022082P03LogH6_exact hBridge32
theorem q11EdgeS005G022082P03LogH4_exact : hsum (q11EdgeS005G022082P03LogY ^ 2) 4 2 = q11EdgeS005G022082P03LogH4 := by
  have hBridge1 : q11EdgeS005G022082P03LogY = N3.frac (-37982314849) (511773499039) := by simp only [q11EdgeS005G022082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37982314849 : Int) * (-37982314849 : Int) * (261912114318621333923521 : Int) = (1442656241288565892801 : Int) * 511773499039 * 511773499039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) = N3.frac (1442656241288565892801) (261912114318621333923521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P03LogY ^ 2) = (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) := pow_two q11EdgeS005G022082P03LogY
  have hBridge8 : (q11EdgeS005G022082P03LogY ^ 2) = N3.frac (1442656241288565892801) (261912114318621333923521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P03LogH4 = N3.frac (2894017163676431766193940) (25929299317543512058428579) := by simp only [q11EdgeS005G022082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2881033257504834673158731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1442656241288565892801 : Int) * (1 : Int) * (2881033257504834673158731 : Int) = (1442656241288565892801 : Int) * 261912114318621333923521 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P03LogY ^ 2) * q11EdgeS005G022082P03LogH5) = N3.frac (1442656241288565892801) (2881033257504834673158731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2881033257504834673158731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (25929299317543512058428579 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2881033257504834673158731 + (1442656241288565892801 : Int) * 9) * (25929299317543512058428579 : Int) = (2894017163676431766193940 : Int) * 9 * 2881033257504834673158731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082P03LogY ^ 2) * q11EdgeS005G022082P03LogH5)) = N3.frac (2894017163676431766193940) (25929299317543512058428579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25929299317543512058428579 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25929299317543512058428579 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2894017163676431766193940 : Int) * 25929299317543512058428579 = (2894017163676431766193940 : Int) * 25929299317543512058428579 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082P03LogY ^ 2) * q11EdgeS005G022082P03LogH5)) = q11EdgeS005G022082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P03LogY ^ 2) 4 1 q11EdgeS005G022082P03LogH5 q11EdgeS005G022082P03LogH4 q11EdgeS005G022082P03LogH5_exact hBridge32
theorem q11EdgeS005G022082P03LogH3_exact : hsum (q11EdgeS005G022082P03LogY ^ 2) 3 3 = q11EdgeS005G022082P03LogH3 := by
  have hBridge1 : q11EdgeS005G022082P03LogY = N3.frac (-37982314849) (511773499039) := by simp only [q11EdgeS005G022082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37982314849 : Int) * (-37982314849 : Int) * (261912114318621333923521 : Int) = (1442656241288565892801 : Int) * 511773499039 * 511773499039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) = N3.frac (1442656241288565892801) (261912114318621333923521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P03LogY ^ 2) = (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) := pow_two q11EdgeS005G022082P03LogY
  have hBridge8 : (q11EdgeS005G022082P03LogY ^ 2) = N3.frac (1442656241288565892801) (261912114318621333923521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P03LogH3 = N3.frac (6820423110523224728536573509963508287088537488239) (47538383249407445265258340235508368681914786946613) := by simp only [q11EdgeS005G022082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P03LogH4 = N3.frac (2894017163676431766193940) (25929299317543512058428579) := by simp only [q11EdgeS005G022082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25929299317543512058428579 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6791197607058206466465477176501195525987826706659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1442656241288565892801 : Int) * (2894017163676431766193940 : Int) * (6791197607058206466465477176501195525987826706659 : Int) = (4175071923574037438728047637473251585815825940 : Int) * 261912114318621333923521 * 25929299317543512058428579 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P03LogY ^ 2) * q11EdgeS005G022082P03LogH4) = N3.frac (4175071923574037438728047637473251585815825940) (6791197607058206466465477176501195525987826706659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6791197607058206466465477176501195525987826706659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (47538383249407445265258340235508368681914786946613 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6791197607058206466465477176501195525987826706659 + (4175071923574037438728047637473251585815825940 : Int) * 7) * (47538383249407445265258340235508368681914786946613 : Int) = (6820423110523224728536573509963508287088537488239 : Int) * 7 * 6791197607058206466465477176501195525987826706659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082P03LogY ^ 2) * q11EdgeS005G022082P03LogH4)) = N3.frac (6820423110523224728536573509963508287088537488239) (47538383249407445265258340235508368681914786946613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47538383249407445265258340235508368681914786946613 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (47538383249407445265258340235508368681914786946613 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6820423110523224728536573509963508287088537488239 : Int) * 47538383249407445265258340235508368681914786946613 = (6820423110523224728536573509963508287088537488239 : Int) * 47538383249407445265258340235508368681914786946613 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082P03LogY ^ 2) * q11EdgeS005G022082P03LogH4)) = q11EdgeS005G022082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P03LogY ^ 2) 3 2 q11EdgeS005G022082P03LogH4 q11EdgeS005G022082P03LogH3 q11EdgeS005G022082P03LogH4_exact hBridge32
theorem q11EdgeS005G022082P03LogH2_exact : hsum (q11EdgeS005G022082P03LogY ^ 2) 2 4 = q11EdgeS005G022082P03LogH2 := by
  have hBridge1 : q11EdgeS005G022082P03LogY = N3.frac (-37982314849) (511773499039) := by simp only [q11EdgeS005G022082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37982314849 : Int) * (-37982314849 : Int) * (261912114318621333923521 : Int) = (1442656241288565892801 : Int) * 511773499039 * 511773499039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) = N3.frac (1442656241288565892801) (261912114318621333923521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P03LogY ^ 2) = (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) := pow_two q11EdgeS005G022082P03LogY
  have hBridge8 : (q11EdgeS005G022082P03LogY ^ 2) = N3.frac (1442656241288565892801) (261912114318621333923521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P03LogH2 = N3.frac (12500076097984361842328057186695118160742090833594904150167590076213321568) (62254392340706181601284347773152094600967767058855412663567299254259921865) := by simp only [q11EdgeS005G022082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P03LogH3 = N3.frac (6820423110523224728536573509963508287088537488239) (47538383249407445265258340235508368681914786946613) := by simp only [q11EdgeS005G022082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (47538383249407445265258340235508368681914786946613 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12450878468141236320256869554630418920193553411771082532713459850851984373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1442656241288565892801 : Int) * (6820423110523224728536573509963508287088537488239 : Int) * (12450878468141236320256869554630418920193553411771082532713459850851984373 : Int) = (9839525968625104414237526412939848109707484364764323490826045072267439 : Int) * 261912114318621333923521 * 47538383249407445265258340235508368681914786946613 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P03LogY ^ 2) * q11EdgeS005G022082P03LogH3) = N3.frac (9839525968625104414237526412939848109707484364764323490826045072267439) (12450878468141236320256869554630418920193553411771082532713459850851984373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12450878468141236320256869554630418920193553411771082532713459850851984373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (62254392340706181601284347773152094600967767058855412663567299254259921865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12450878468141236320256869554630418920193553411771082532713459850851984373 + (9839525968625104414237526412939848109707484364764323490826045072267439 : Int) * 5) * (62254392340706181601284347773152094600967767058855412663567299254259921865 : Int) = (12500076097984361842328057186695118160742090833594904150167590076213321568 : Int) * 5 * 12450878468141236320256869554630418920193553411771082532713459850851984373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082P03LogY ^ 2) * q11EdgeS005G022082P03LogH3)) = N3.frac (12500076097984361842328057186695118160742090833594904150167590076213321568) (62254392340706181601284347773152094600967767058855412663567299254259921865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62254392340706181601284347773152094600967767058855412663567299254259921865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (62254392340706181601284347773152094600967767058855412663567299254259921865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12500076097984361842328057186695118160742090833594904150167590076213321568 : Int) * 62254392340706181601284347773152094600967767058855412663567299254259921865 = (12500076097984361842328057186695118160742090833594904150167590076213321568 : Int) * 62254392340706181601284347773152094600967767058855412663567299254259921865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082P03LogY ^ 2) * q11EdgeS005G022082P03LogH3)) = q11EdgeS005G022082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P03LogY ^ 2) 2 3 q11EdgeS005G022082P03LogH3 q11EdgeS005G022082P03LogH2 q11EdgeS005G022082P03LogH3_exact hBridge32
theorem q11EdgeS005G022082P03LogH1_exact : hsum (q11EdgeS005G022082P03LogY ^ 2) 1 5 = q11EdgeS005G022082P03LogH1 := by
  have hBridge1 : q11EdgeS005G022082P03LogY = N3.frac (-37982314849) (511773499039) := by simp only [q11EdgeS005G022082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37982314849 : Int) * (-37982314849 : Int) * (261912114318621333923521 : Int) = (1442656241288565892801 : Int) * 511773499039 * 511773499039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) = N3.frac (1442656241288565892801) (261912114318621333923521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P03LogY ^ 2) = (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) := pow_two q11EdgeS005G022082P03LogY
  have hBridge8 : (q11EdgeS005G022082P03LogY ^ 2) = N3.frac (1442656241288565892801) (261912114318621333923521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P03LogH1 = N3.frac (5453093153991119764836305811534713073588063629495128024529343949541816819214702396558107411127523) (16305179523575341806254321052400064478584478449556032139363636368045942623209510617695523345686665) := by simp only [q11EdgeS005G022082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P03LogH2 = N3.frac (12500076097984361842328057186695118160742090833594904150167590076213321568) (62254392340706181601284347773152094600967767058855412663567299254259921865) := by simp only [q11EdgeS005G022082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (62254392340706181601284347773152094600967767058855412663567299254259921865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16305179523575341806254321052400064478584478449556032139363636368045942623209510617695523345686665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1442656241288565892801 : Int) * (12500076097984361842328057186695118160742090833594904150167590076213321568 : Int) * (16305179523575341806254321052400064478584478449556032139363636368045942623209510617695523345686665 : Int) = (18033312799339162751532127401358247393237479643117311408131826859835944811532190659599629231968 : Int) * 261912114318621333923521 * 62254392340706181601284347773152094600967767058855412663567299254259921865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P03LogY ^ 2) * q11EdgeS005G022082P03LogH2) = N3.frac (18033312799339162751532127401358247393237479643117311408131826859835944811532190659599629231968) (16305179523575341806254321052400064478584478449556032139363636368045942623209510617695523345686665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16305179523575341806254321052400064478584478449556032139363636368045942623209510617695523345686665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16305179523575341806254321052400064478584478449556032139363636368045942623209510617695523345686665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16305179523575341806254321052400064478584478449556032139363636368045942623209510617695523345686665 + (18033312799339162751532127401358247393237479643117311408131826859835944811532190659599629231968 : Int) * 3) * (16305179523575341806254321052400064478584478449556032139363636368045942623209510617695523345686665 : Int) = (5453093153991119764836305811534713073588063629495128024529343949541816819214702396558107411127523 : Int) * 3 * 16305179523575341806254321052400064478584478449556032139363636368045942623209510617695523345686665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082P03LogY ^ 2) * q11EdgeS005G022082P03LogH2)) = N3.frac (5453093153991119764836305811534713073588063629495128024529343949541816819214702396558107411127523) (16305179523575341806254321052400064478584478449556032139363636368045942623209510617695523345686665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16305179523575341806254321052400064478584478449556032139363636368045942623209510617695523345686665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16305179523575341806254321052400064478584478449556032139363636368045942623209510617695523345686665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5453093153991119764836305811534713073588063629495128024529343949541816819214702396558107411127523 : Int) * 16305179523575341806254321052400064478584478449556032139363636368045942623209510617695523345686665 = (5453093153991119764836305811534713073588063629495128024529343949541816819214702396558107411127523 : Int) * 16305179523575341806254321052400064478584478449556032139363636368045942623209510617695523345686665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082P03LogY ^ 2) * q11EdgeS005G022082P03LogH2)) = q11EdgeS005G022082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P03LogY ^ 2) 1 4 q11EdgeS005G022082P03LogH2 q11EdgeS005G022082P03LogH1 q11EdgeS005G022082P03LogH2_exact hBridge32
theorem q11EdgeS005G022082P03LogH0_exact : hsum (q11EdgeS005G022082P03LogY ^ 2) 0 6 = q11EdgeS005G022082P03LogH0 := by
  have hBridge1 : q11EdgeS005G022082P03LogY = N3.frac (-37982314849) (511773499039) := by simp only [q11EdgeS005G022082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37982314849 : Int) * (-37982314849 : Int) * (261912114318621333923521 : Int) = (1442656241288565892801 : Int) * 511773499039 * 511773499039 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) = N3.frac (1442656241288565892801) (261912114318621333923521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P03LogY ^ 2) = (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) := pow_two q11EdgeS005G022082P03LogY
  have hBridge8 : (q11EdgeS005G022082P03LogY ^ 2) = N3.frac (1442656241288565892801) (261912114318621333923521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P03LogH0 = N3.frac (4278390982237241900094531696873769241657716995977038727624228273761235026948171257885440815606598481977290329792898209388) (4270524043364308660412703679500008412301836704396759163106804956529514830258830056888768316422018703459902418356339547465) := by simp only [q11EdgeS005G022082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P03LogH1 = N3.frac (5453093153991119764836305811534713073588063629495128024529343949541816819214702396558107411127523) (16305179523575341806254321052400064478584478449556032139363636368045942623209510617695523345686665) := by simp only [q11EdgeS005G022082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16305179523575341806254321052400064478584478449556032139363636368045942623209510617695523345686665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4270524043364308660412703679500008412301836704396759163106804956529514830258830056888768316422018703459902418356339547465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1442656241288565892801 : Int) * (5453093153991119764836305811534713073588063629495128024529343949541816819214702396558107411127523 : Int) * (4270524043364308660412703679500008412301836704396759163106804956529514830258830056888768316422018703459902418356339547465 : Int) = (7866938872933239681828017373760829355880291580279564517423317231720196689341200996672499184579778517387911436558661923 : Int) * 261912114318621333923521 * 16305179523575341806254321052400064478584478449556032139363636368045942623209510617695523345686665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P03LogY ^ 2) * q11EdgeS005G022082P03LogH1) = N3.frac (7866938872933239681828017373760829355880291580279564517423317231720196689341200996672499184579778517387911436558661923) (4270524043364308660412703679500008412301836704396759163106804956529514830258830056888768316422018703459902418356339547465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4270524043364308660412703679500008412301836704396759163106804956529514830258830056888768316422018703459902418356339547465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4270524043364308660412703679500008412301836704396759163106804956529514830258830056888768316422018703459902418356339547465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4270524043364308660412703679500008412301836704396759163106804956529514830258830056888768316422018703459902418356339547465 + (7866938872933239681828017373760829355880291580279564517423317231720196689341200996672499184579778517387911436558661923 : Int) * 1) * (4270524043364308660412703679500008412301836704396759163106804956529514830258830056888768316422018703459902418356339547465 : Int) = (4278390982237241900094531696873769241657716995977038727624228273761235026948171257885440815606598481977290329792898209388 : Int) * 1 * 4270524043364308660412703679500008412301836704396759163106804956529514830258830056888768316422018703459902418356339547465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082P03LogY ^ 2) * q11EdgeS005G022082P03LogH1)) = N3.frac (4278390982237241900094531696873769241657716995977038727624228273761235026948171257885440815606598481977290329792898209388) (4270524043364308660412703679500008412301836704396759163106804956529514830258830056888768316422018703459902418356339547465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4270524043364308660412703679500008412301836704396759163106804956529514830258830056888768316422018703459902418356339547465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4270524043364308660412703679500008412301836704396759163106804956529514830258830056888768316422018703459902418356339547465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4278390982237241900094531696873769241657716995977038727624228273761235026948171257885440815606598481977290329792898209388 : Int) * 4270524043364308660412703679500008412301836704396759163106804956529514830258830056888768316422018703459902418356339547465 = (4278390982237241900094531696873769241657716995977038727624228273761235026948171257885440815606598481977290329792898209388 : Int) * 4270524043364308660412703679500008412301836704396759163106804956529514830258830056888768316422018703459902418356339547465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082P03LogY ^ 2) * q11EdgeS005G022082P03LogH1)) = q11EdgeS005G022082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P03LogY ^ 2) 0 5 q11EdgeS005G022082P03LogH1 q11EdgeS005G022082P03LogH0 q11EdgeS005G022082P03LogH1_exact hBridge32
theorem q11EdgeS005G022082P03LogP0_exact : (q11EdgeS005G022082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G022082P03LogP0 := by
  have hBridge1 : q11EdgeS005G022082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G022082P03LogP1_exact : (q11EdgeS005G022082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G022082P03LogP1 := by
  have hBridge1 : q11EdgeS005G022082P03LogP1 = N3.frac (1442656241288565892801) (261912114318621333923521) := by simp only [q11EdgeS005G022082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P03LogY = N3.frac (-37982314849) (511773499039) := by simp only [q11EdgeS005G022082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37982314849 : Int) * (-37982314849 : Int) * (261912114318621333923521 : Int) = (1442656241288565892801 : Int) * 511773499039 * 511773499039 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) = N3.frac (1442656241288565892801) (261912114318621333923521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P03LogY ^ 2) = (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) := pow_two q11EdgeS005G022082P03LogY
  have hBridge10 : (q11EdgeS005G022082P03LogY ^ 2) = N3.frac (1442656241288565892801) (261912114318621333923521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1442656241288565892801 : Int) * (261912114318621333923521 : Int) = (1442656241288565892801 : Int) * 1 * 261912114318621333923521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P03LogP0 * (q11EdgeS005G022082P03LogY ^ 2)) = N3.frac (1442656241288565892801) (261912114318621333923521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1442656241288565892801 : Int) * 261912114318621333923521 = (1442656241288565892801 : Int) * 261912114318621333923521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P03LogP0 * (q11EdgeS005G022082P03LogY ^ 2)) = q11EdgeS005G022082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P03LogY ^ 2) 0 q11EdgeS005G022082P03LogP0 q11EdgeS005G022082P03LogP1 q11EdgeS005G022082P03LogP0_exact hBridge19
theorem q11EdgeS005G022082P03LogP2_exact : (q11EdgeS005G022082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G022082P03LogP2 := by
  have hBridge1 : q11EdgeS005G022082P03LogP2 = N3.frac (2081257030528852853461469516570038223625601) (68597955626850570368338153297991873999877037441) := by simp only [q11EdgeS005G022082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P03LogP1 = N3.frac (1442656241288565892801) (261912114318621333923521) := by simp only [q11EdgeS005G022082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P03LogY = N3.frac (-37982314849) (511773499039) := by simp only [q11EdgeS005G022082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37982314849 : Int) * (-37982314849 : Int) * (261912114318621333923521 : Int) = (1442656241288565892801 : Int) * 511773499039 * 511773499039 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) = N3.frac (1442656241288565892801) (261912114318621333923521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P03LogY ^ 2) = (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) := pow_two q11EdgeS005G022082P03LogY
  have hBridge10 : (q11EdgeS005G022082P03LogY ^ 2) = N3.frac (1442656241288565892801) (261912114318621333923521) := hBridge9.trans hBridge8
  have hInt11 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (68597955626850570368338153297991873999877037441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1442656241288565892801 : Int) * (1442656241288565892801 : Int) * (68597955626850570368338153297991873999877037441 : Int) = (2081257030528852853461469516570038223625601 : Int) * 261912114318621333923521 * 261912114318621333923521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P03LogP1 * (q11EdgeS005G022082P03LogY ^ 2)) = N3.frac (2081257030528852853461469516570038223625601) (68597955626850570368338153297991873999877037441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68597955626850570368338153297991873999877037441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (68597955626850570368338153297991873999877037441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2081257030528852853461469516570038223625601 : Int) * 68597955626850570368338153297991873999877037441 = (2081257030528852853461469516570038223625601 : Int) * 68597955626850570368338153297991873999877037441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P03LogP1 * (q11EdgeS005G022082P03LogY ^ 2)) = q11EdgeS005G022082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P03LogY ^ 2) 1 q11EdgeS005G022082P03LogP1 q11EdgeS005G022082P03LogP2 q11EdgeS005G022082P03LogP1_exact hBridge19
theorem q11EdgeS005G022082P03LogP3_exact : (q11EdgeS005G022082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G022082P03LogP3 := by
  have hBridge1 : q11EdgeS005G022082P03LogP3 = N3.frac (3002538444818156892779763987960483931224505873273058643725198401) (17966635596163400173530836298167992669831967405153077247782770347549761) := by simp only [q11EdgeS005G022082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P03LogP2 = N3.frac (2081257030528852853461469516570038223625601) (68597955626850570368338153297991873999877037441) := by simp only [q11EdgeS005G022082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P03LogY = N3.frac (-37982314849) (511773499039) := by simp only [q11EdgeS005G022082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37982314849 : Int) * (-37982314849 : Int) * (261912114318621333923521 : Int) = (1442656241288565892801 : Int) * 511773499039 * 511773499039 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) = N3.frac (1442656241288565892801) (261912114318621333923521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P03LogY ^ 2) = (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) := pow_two q11EdgeS005G022082P03LogY
  have hBridge10 : (q11EdgeS005G022082P03LogY ^ 2) = N3.frac (1442656241288565892801) (261912114318621333923521) := hBridge9.trans hBridge8
  have hInt11 : (68597955626850570368338153297991873999877037441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17966635596163400173530836298167992669831967405153077247782770347549761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2081257030528852853461469516570038223625601 : Int) * (1442656241288565892801 : Int) * (17966635596163400173530836298167992669831967405153077247782770347549761 : Int) = (3002538444818156892779763987960483931224505873273058643725198401 : Int) * 68597955626850570368338153297991873999877037441 * 261912114318621333923521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P03LogP2 * (q11EdgeS005G022082P03LogY ^ 2)) = N3.frac (3002538444818156892779763987960483931224505873273058643725198401) (17966635596163400173530836298167992669831967405153077247782770347549761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17966635596163400173530836298167992669831967405153077247782770347549761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17966635596163400173530836298167992669831967405153077247782770347549761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3002538444818156892779763987960483931224505873273058643725198401 : Int) * 17966635596163400173530836298167992669831967405153077247782770347549761 = (3002538444818156892779763987960483931224505873273058643725198401 : Int) * 17966635596163400173530836298167992669831967405153077247782770347549761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P03LogP2 * (q11EdgeS005G022082P03LogY ^ 2)) = q11EdgeS005G022082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P03LogY ^ 2) 2 q11EdgeS005G022082P03LogP2 q11EdgeS005G022082P03LogP3 q11EdgeS005G022082P03LogP2_exact hBridge19
theorem q11EdgeS005G022082P03LogP4_exact : (q11EdgeS005G022082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G022082P03LogP4 := by
  have hBridge1 : q11EdgeS005G022082P03LogP4 = N3.frac (4331630827125778338484171871598525630613133430940346968020261293752462694085422611201) (4705679516183359828644825700548359156878637359179230054650400106218165259223523987790915828481) := by simp only [q11EdgeS005G022082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P03LogP3 = N3.frac (3002538444818156892779763987960483931224505873273058643725198401) (17966635596163400173530836298167992669831967405153077247782770347549761) := by simp only [q11EdgeS005G022082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P03LogY = N3.frac (-37982314849) (511773499039) := by simp only [q11EdgeS005G022082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37982314849 : Int) * (-37982314849 : Int) * (261912114318621333923521 : Int) = (1442656241288565892801 : Int) * 511773499039 * 511773499039 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) = N3.frac (1442656241288565892801) (261912114318621333923521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P03LogY ^ 2) = (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) := pow_two q11EdgeS005G022082P03LogY
  have hBridge10 : (q11EdgeS005G022082P03LogY ^ 2) = N3.frac (1442656241288565892801) (261912114318621333923521) := hBridge9.trans hBridge8
  have hInt11 : (17966635596163400173530836298167992669831967405153077247782770347549761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4705679516183359828644825700548359156878637359179230054650400106218165259223523987790915828481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3002538444818156892779763987960483931224505873273058643725198401 : Int) * (1442656241288565892801 : Int) * (4705679516183359828644825700548359156878637359179230054650400106218165259223523987790915828481 : Int) = (4331630827125778338484171871598525630613133430940346968020261293752462694085422611201 : Int) * 17966635596163400173530836298167992669831967405153077247782770347549761 * 261912114318621333923521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P03LogP3 * (q11EdgeS005G022082P03LogY ^ 2)) = N3.frac (4331630827125778338484171871598525630613133430940346968020261293752462694085422611201) (4705679516183359828644825700548359156878637359179230054650400106218165259223523987790915828481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4705679516183359828644825700548359156878637359179230054650400106218165259223523987790915828481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4705679516183359828644825700548359156878637359179230054650400106218165259223523987790915828481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4331630827125778338484171871598525630613133430940346968020261293752462694085422611201 : Int) * 4705679516183359828644825700548359156878637359179230054650400106218165259223523987790915828481 = (4331630827125778338484171871598525630613133430940346968020261293752462694085422611201 : Int) * 4705679516183359828644825700548359156878637359179230054650400106218165259223523987790915828481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P03LogP3 * (q11EdgeS005G022082P03LogY ^ 2)) = q11EdgeS005G022082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P03LogY ^ 2) 3 q11EdgeS005G022082P03LogP3 q11EdgeS005G022082P03LogP4 q11EdgeS005G022082P03LogP3_exact hBridge19
theorem q11EdgeS005G022082P03LogP5_exact : (q11EdgeS005G022082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G022082P03LogP5 := by
  have hBridge1 : q11EdgeS005G022082P03LogP5 = N3.frac (6249054247710957128910685345244975080537457284344994437655298869682204710430991437982844873401609267864001) (1232474471389410868805975087878790306580616653505558200030823941278359258371956726374824910944305542124069962007601601) := by simp only [q11EdgeS005G022082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P03LogP4 = N3.frac (4331630827125778338484171871598525630613133430940346968020261293752462694085422611201) (4705679516183359828644825700548359156878637359179230054650400106218165259223523987790915828481) := by simp only [q11EdgeS005G022082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P03LogY = N3.frac (-37982314849) (511773499039) := by simp only [q11EdgeS005G022082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37982314849 : Int) * (-37982314849 : Int) * (261912114318621333923521 : Int) = (1442656241288565892801 : Int) * 511773499039 * 511773499039 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) = N3.frac (1442656241288565892801) (261912114318621333923521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P03LogY ^ 2) = (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) := pow_two q11EdgeS005G022082P03LogY
  have hBridge10 : (q11EdgeS005G022082P03LogY ^ 2) = N3.frac (1442656241288565892801) (261912114318621333923521) := hBridge9.trans hBridge8
  have hInt11 : (4705679516183359828644825700548359156878637359179230054650400106218165259223523987790915828481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1232474471389410868805975087878790306580616653505558200030823941278359258371956726374824910944305542124069962007601601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4331630827125778338484171871598525630613133430940346968020261293752462694085422611201 : Int) * (1442656241288565892801 : Int) * (1232474471389410868805975087878790306580616653505558200030823941278359258371956726374824910944305542124069962007601601 : Int) = (6249054247710957128910685345244975080537457284344994437655298869682204710430991437982844873401609267864001 : Int) * 4705679516183359828644825700548359156878637359179230054650400106218165259223523987790915828481 * 261912114318621333923521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P03LogP4 * (q11EdgeS005G022082P03LogY ^ 2)) = N3.frac (6249054247710957128910685345244975080537457284344994437655298869682204710430991437982844873401609267864001) (1232474471389410868805975087878790306580616653505558200030823941278359258371956726374824910944305542124069962007601601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1232474471389410868805975087878790306580616653505558200030823941278359258371956726374824910944305542124069962007601601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1232474471389410868805975087878790306580616653505558200030823941278359258371956726374824910944305542124069962007601601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6249054247710957128910685345244975080537457284344994437655298869682204710430991437982844873401609267864001 : Int) * 1232474471389410868805975087878790306580616653505558200030823941278359258371956726374824910944305542124069962007601601 = (6249054247710957128910685345244975080537457284344994437655298869682204710430991437982844873401609267864001 : Int) * 1232474471389410868805975087878790306580616653505558200030823941278359258371956726374824910944305542124069962007601601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P03LogP4 * (q11EdgeS005G022082P03LogY ^ 2)) = q11EdgeS005G022082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P03LogY ^ 2) 4 q11EdgeS005G022082P03LogP4 q11EdgeS005G022082P03LogP5 q11EdgeS005G022082P03LogP4_exact hBridge19
theorem q11EdgeS005G022082P03LogP6_exact : (q11EdgeS005G022082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G022082P03LogP6 := by
  have hBridge1 : q11EdgeS005G022082P03LogP6 = N3.frac (9015237112611036184259035499399250539066243539705506062773116561464658563561199151231082329348792963142462978091572406812956801) (322799994645325777964330100493337760794532648186349311745685712687035315520762492550045831432075619464716811204365440635779107626776371157121) := by simp only [q11EdgeS005G022082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P03LogP5 = N3.frac (6249054247710957128910685345244975080537457284344994437655298869682204710430991437982844873401609267864001) (1232474471389410868805975087878790306580616653505558200030823941278359258371956726374824910944305542124069962007601601) := by simp only [q11EdgeS005G022082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P03LogY = N3.frac (-37982314849) (511773499039) := by simp only [q11EdgeS005G022082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37982314849 : Int) * (-37982314849 : Int) * (261912114318621333923521 : Int) = (1442656241288565892801 : Int) * 511773499039 * 511773499039 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) = N3.frac (1442656241288565892801) (261912114318621333923521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P03LogY ^ 2) = (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) := pow_two q11EdgeS005G022082P03LogY
  have hBridge10 : (q11EdgeS005G022082P03LogY ^ 2) = N3.frac (1442656241288565892801) (261912114318621333923521) := hBridge9.trans hBridge8
  have hInt11 : (1232474471389410868805975087878790306580616653505558200030823941278359258371956726374824910944305542124069962007601601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (322799994645325777964330100493337760794532648186349311745685712687035315520762492550045831432075619464716811204365440635779107626776371157121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6249054247710957128910685345244975080537457284344994437655298869682204710430991437982844873401609267864001 : Int) * (1442656241288565892801 : Int) * (322799994645325777964330100493337760794532648186349311745685712687035315520762492550045831432075619464716811204365440635779107626776371157121 : Int) = (9015237112611036184259035499399250539066243539705506062773116561464658563561199151231082329348792963142462978091572406812956801 : Int) * 1232474471389410868805975087878790306580616653505558200030823941278359258371956726374824910944305542124069962007601601 * 261912114318621333923521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P03LogP5 * (q11EdgeS005G022082P03LogY ^ 2)) = N3.frac (9015237112611036184259035499399250539066243539705506062773116561464658563561199151231082329348792963142462978091572406812956801) (322799994645325777964330100493337760794532648186349311745685712687035315520762492550045831432075619464716811204365440635779107626776371157121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (322799994645325777964330100493337760794532648186349311745685712687035315520762492550045831432075619464716811204365440635779107626776371157121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (322799994645325777964330100493337760794532648186349311745685712687035315520762492550045831432075619464716811204365440635779107626776371157121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9015237112611036184259035499399250539066243539705506062773116561464658563561199151231082329348792963142462978091572406812956801 : Int) * 322799994645325777964330100493337760794532648186349311745685712687035315520762492550045831432075619464716811204365440635779107626776371157121 = (9015237112611036184259035499399250539066243539705506062773116561464658563561199151231082329348792963142462978091572406812956801 : Int) * 322799994645325777964330100493337760794532648186349311745685712687035315520762492550045831432075619464716811204365440635779107626776371157121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P03LogP5 * (q11EdgeS005G022082P03LogY ^ 2)) = q11EdgeS005G022082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P03LogY ^ 2) 5 q11EdgeS005G022082P03LogP5 q11EdgeS005G022082P03LogP6 q11EdgeS005G022082P03LogP5_exact hBridge19
def q11EdgeS005G022082P03LogPositive : QI := ⟨((-163505647319 : Rat) / 1099511627776), ((-163505647317 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G022082P03LogPositive_exact : logPos q11EdgeS005G022082P03LogArgument q11EdgeS005G022082P03LogK = q11EdgeS005G022082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G022082P03LogArgument q11EdgeS005G022082P03LogK q11EdgeS005G022082P03LogDown q11EdgeS005G022082P03LogUp q11EdgeS005G022082P03LogY q11EdgeS005G022082P03LogH0 q11EdgeS005G022082P03LogP6 q11EdgeS005G022082P03LogPositive
    q11EdgeS005G022082P03LogDown_exact q11EdgeS005G022082P03LogUp_exact q11EdgeS005G022082P03LogY_exact q11EdgeS005G022082P03LogH0_exact q11EdgeS005G022082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P03LogDown = N3.frac (236895592095) (274877906944) := by simp only [q11EdgeS005G022082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082P03LogUp = N3.frac (947582368381) (1099511627776) := by simp only [q11EdgeS005G022082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082P03LogY = N3.frac (-37982314849) (511773499039) := by simp only [q11EdgeS005G022082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G022082P03LogH0 = N3.frac (4278390982237241900094531696873769241657716995977038727624228273761235026948171257885440815606598481977290329792898209388) (4270524043364308660412703679500008412301836704396759163106804956529514830258830056888768316422018703459902418356339547465) := by simp only [q11EdgeS005G022082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082P03LogP6 = N3.frac (9015237112611036184259035499399250539066243539705506062773116561464658563561199151231082329348792963142462978091572406812956801) (322799994645325777964330100493337760794532648186349311745685712687035315520762492550045831432075619464716811204365440635779107626776371157121) := by simp only [q11EdgeS005G022082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (236895592095 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G022082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (511773499039 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-37982314849 : Int) * 1 < (0 : Int) * 511773499039 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G022082P03LogY) = N3.frac (37982314849) (511773499039) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-37982314849) (511773499039))
  have hInt18 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4270524043364308660412703679500008412301836704396759163106804956529514830258830056888768316422018703459902418356339547465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2185541032402730412546620183863989319193645942415529752634954890674818094758603612240428387314297636853576396275721913354136872386135 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-37982314849 : Int) * (4278390982237241900094531696873769241657716995977038727624228273761235026948171257885440815606598481977290329792898209388 : Int) * (2185541032402730412546620183863989319193645942415529752634954890674818094758603612240428387314297636853576396275721913354136872386135 : Int) = (-162503193334457288262765505773869732346015373631738351327289792054646994244632440321777187031525176464386893374076904753183343602412 : Int) * 511773499039 * 4270524043364308660412703679500008412301836704396759163106804956529514830258830056888768316422018703459902418356339547465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogH0) = N3.frac (-162503193334457288262765505773869732346015373631738351327289792054646994244632440321777187031525176464386893374076904753183343602412) (2185541032402730412546620183863989319193645942415529752634954890674818094758603612240428387314297636853576396275721913354136872386135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2185541032402730412546620183863989319193645942415529752634954890674818094758603612240428387314297636853576396275721913354136872386135 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2185541032402730412546620183863989319193645942415529752634954890674818094758603612240428387314297636853576396275721913354136872386135 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-162503193334457288262765505773869732346015373631738351327289792054646994244632440321777187031525176464386893374076904753183343602412 : Int) * (2185541032402730412546620183863989319193645942415529752634954890674818094758603612240428387314297636853576396275721913354136872386135 : Int) = (-325006386668914576525531011547739464692030747263476702654579584109293988489264880643554374063050352928773786748153809506366687204824 : Int) * 1 * 2185541032402730412546620183863989319193645942415529752634954890674818094758603612240428387314297636853576396275721913354136872386135 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogH0)) = N3.frac (-325006386668914576525531011547739464692030747263476702654579584109293988489264880643554374063050352928773786748153809506366687204824) (2185541032402730412546620183863989319193645942415529752634954890674818094758603612240428387314297636853576396275721913354136872386135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (322799994645325777964330100493337760794532648186349311745685712687035315520762492550045831432075619464716811204365440635779107626776371157121 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (165200482749408837174870018061105965949883166103050764587598998494234498155424005265608124971809308031901578673304461265819710686048314755046771411506719 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37982314849 : Int) * (9015237112611036184259035499399250539066243539705506062773116561464658563561199151231082329348792963142462978091572406812956801 : Int) * (165200482749408837174870018061105965949883166103050764587598998494234498155424005265608124971809308031901578673304461265819710686048314755046771411506719 : Int) = (342419574449582044822658264111250284329447036592806764015126871290526922147465544842050534988366167464192681275200292309050437868217838049 : Int) * 511773499039 * 322799994645325777964330100493337760794532648186349311745685712687035315520762492550045831432075619464716811204365440635779107626776371157121 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G022082P03LogY) * q11EdgeS005G022082P03LogP6) = N3.frac (342419574449582044822658264111250284329447036592806764015126871290526922147465544842050534988366167464192681275200292309050437868217838049) (165200482749408837174870018061105965949883166103050764587598998494234498155424005265608124971809308031901578673304461265819710686048314755046771411506719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (511773499039 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-37982314849 : Int) * (-37982314849 : Int) * (261912114318621333923521 : Int) = (1442656241288565892801 : Int) * 511773499039 * 511773499039 := by decide +kernel
  have hBridge37 : (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) = N3.frac (1442656241288565892801) (261912114318621333923521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G022082P03LogY ^ 2) = (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogY) := pow_two q11EdgeS005G022082P03LogY
  have hBridge39 : (q11EdgeS005G022082P03LogY ^ 2) = N3.frac (1442656241288565892801) (261912114318621333923521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 261912114318621333923521 - (1442656241288565892801 : Int) * 1) * (261912114318621333923521 : Int) = (260469458077332768030720 : Int) * 1 * 261912114318621333923521 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G022082P03LogY ^ 2)) = N3.frac (260469458077332768030720) (261912114318621333923521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (165200482749408837174870018061105965949883166103050764587598998494234498155424005265608124971809308031901578673304461265819710686048314755046771411506719 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (261912114318621333923521 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (164290530538445473580535415035595264018603566317129629459247069996288759781337087769929601371401008019263651252978817361524769656494515421515633215406080 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (260469458077332768030720 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (342419574449582044822658264111250284329447036592806764015126871290526922147465544842050534988366167464192681275200292309050437868217838049 : Int) * 261912114318621333923521 * (164290530538445473580535415035595264018603566317129629459247069996288759781337087769929601371401008019263651252978817361524769656494515421515633215406080 : Int) = (342419574449582044822658264111250284329447036592806764015126871290526922147465544842050534988366167464192681275200292309050437868217838049 : Int) * 165200482749408837174870018061105965949883166103050764587598998494234498155424005265608124971809308031901578673304461265819710686048314755046771411506719 * (260469458077332768030720 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G022082P03LogY) * q11EdgeS005G022082P03LogP6) / ((1 : Rat) - (q11EdgeS005G022082P03LogY ^ 2))) = N3.frac (342419574449582044822658264111250284329447036592806764015126871290526922147465544842050534988366167464192681275200292309050437868217838049) (164290530538445473580535415035595264018603566317129629459247069996288759781337087769929601371401008019263651252978817361524769656494515421515633215406080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (164290530538445473580535415035595264018603566317129629459247069996288759781337087769929601371401008019263651252978817361524769656494515421515633215406080 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (82145265269222736790267707517797632009301783158564814729623534998144379890668543884964800685700504009631825626489408680762384828247257710757816607703040 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (342419574449582044822658264111250284329447036592806764015126871290526922147465544842050534988366167464192681275200292309050437868217838049 : Int) * (82145265269222736790267707517797632009301783158564814729623534998144379890668543884964800685700504009631825626489408680762384828247257710757816607703040 : Int) = (342419574449582044822658264111250284329447036592806764015126871290526922147465544842050534988366167464192681275200292309050437868217838049 : Int) * 1 * 164290530538445473580535415035595264018603566317129629459247069996288759781337087769929601371401008019263651252978817361524769656494515421515633215406080 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G022082P03LogY) * q11EdgeS005G022082P03LogP6) / ((1 : Rat) - (q11EdgeS005G022082P03LogY ^ 2)))) = N3.frac (342419574449582044822658264111250284329447036592806764015126871290526922147465544842050534988366167464192681275200292309050437868217838049) (82145265269222736790267707517797632009301783158564814729623534998144379890668543884964800685700504009631825626489408680762384828247257710757816607703040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G022082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G022082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G022082P03LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G022082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((947582368381 : Int) * 274877906944 - (236895592095 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G022082P03LogUp - q11EdgeS005G022082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (947582368380 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (236895592095 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (947582368380 : Int) = (1 : Int) * 1099511627776 * (236895592095 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082P03LogUp - q11EdgeS005G022082P03LogDown) / q11EdgeS005G022082P03LogDown) = N3.frac (1) (947582368380) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2185541032402730412546620183863989319193645942415529752634954890674818094758603612240428387314297636853576396275721913354136872386135 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (82145265269222736790267707517797632009301783158564814729623534998144379890668543884964800685700504009631825626489408680762384828247257710757816607703040 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1265037085146030146570122695774083532943247460641898146836202438971423450316295575828457930559787761748330114647936893683740726355007768745670375758626816 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-325006386668914576525531011547739464692030747263476702654579584109293988489264880643554374063050352928773786748153809506366687204824 : Int) * 82145265269222736790267707517797632009301783158564814729623534998144379890668543884964800685700504009631825626489408680762384828247257710757816607703040 - (342419574449582044822658264111250284329447036592806764015126871290526922147465544842050534988366167464192681275200292309050437868217838049 : Int) * 2185541032402730412546620183863989319193645942415529752634954890674818094758603612240428387314297636853576396275721913354136872386135) * (1265037085146030146570122695774083532943247460641898146836202438971423450316295575828457930559787761748330114647936893683740726355007768745670375758626816 : Int) = (-188120527571836937049611514000751671331121436101650499080803015372029853765965131357120630608230304227659935340034717189084887580660174572224965007515273 : Int) * 2185541032402730412546620183863989319193645942415529752634954890674818094758603612240428387314297636853576396275721913354136872386135 * 82145265269222736790267707517797632009301783158564814729623534998144379890668543884964800685700504009631825626489408680762384828247257710757816607703040 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P03LogY) * q11EdgeS005G022082P03LogP6) / ((1 : Rat) - (q11EdgeS005G022082P03LogY ^ 2))))) = N3.frac (-188120527571836937049611514000751671331121436101650499080803015372029853765965131357120630608230304227659935340034717189084887580660174572224965007515273) (1265037085146030146570122695774083532943247460641898146836202438971423450316295575828457930559787761748330114647936893683740726355007768745670375758626816) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G022082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1265037085146030146570122695774083532943247460641898146836202438971423450316295575828457930559787761748330114647936893683740726355007768745670375758626816 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1265037085146030146570122695774083532943247460641898146836202438971423450316295575828457930559787761748330114647936893683740726355007768745670375758626816 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-188120527571836937049611514000751671331121436101650499080803015372029853765965131357120630608230304227659935340034717189084887580660174572224965007515273 : Int) * 1 + (0 : Int) * 1265037085146030146570122695774083532943247460641898146836202438971423450316295575828457930559787761748330114647936893683740726355007768745670375758626816) * (1265037085146030146570122695774083532943247460641898146836202438971423450316295575828457930559787761748330114647936893683740726355007768745670375758626816 : Int) = (-188120527571836937049611514000751671331121436101650499080803015372029853765965131357120630608230304227659935340034717189084887580660174572224965007515273 : Int) * 1265037085146030146570122695774083532943247460641898146836202438971423450316295575828457930559787761748330114647936893683740726355007768745670375758626816 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P03LogY) * q11EdgeS005G022082P03LogP6) / ((1 : Rat) - (q11EdgeS005G022082P03LogY ^ 2))))) + ((q11EdgeS005G022082P03LogK : Rat) * L2.lo)) = N3.frac (-188120527571836937049611514000751671331121436101650499080803015372029853765965131357120630608230304227659935340034717189084887580660174572224965007515273) (1265037085146030146570122695774083532943247460641898146836202438971423450316295575828457930559787761748330114647936893683740726355007768745670375758626816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2185541032402730412546620183863989319193645942415529752634954890674818094758603612240428387314297636853576396275721913354136872386135 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (82145265269222736790267707517797632009301783158564814729623534998144379890668543884964800685700504009631825626489408680762384828247257710757816607703040 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2108395141910050244283537826290139221572079101069830244727004064952372417193825959714096550932979602913883524413228156139567877258346281242783959597711360 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-325006386668914576525531011547739464692030747263476702654579584109293988489264880643554374063050352928773786748153809506366687204824 : Int) * 82145265269222736790267707517797632009301783158564814729623534998144379890668543884964800685700504009631825626489408680762384828247257710757816607703040 + (342419574449582044822658264111250284329447036592806764015126871290526922147465544842050534988366167464192681275200292309050437868217838049 : Int) * 2185541032402730412546620183863989319193645942415529752634954890674818094758603612240428387314297636853576396275721913354136872386135) * (2108395141910050244283537826290139221572079101069830244727004064952372417193825959714096550932979602913883524413228156139567877258346281242783959597711360 : Int) = (-313534212619710650877864111456285222427644682654821920186793261539496979763882305213197481115748615118637156103461366757502685686095093031231039830172273 : Int) * 2185541032402730412546620183863989319193645942415529752634954890674818094758603612240428387314297636853576396275721913354136872386135 * 82145265269222736790267707517797632009301783158564814729623534998144379890668543884964800685700504009631825626489408680762384828247257710757816607703040 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P03LogY) * q11EdgeS005G022082P03LogP6) / ((1 : Rat) - (q11EdgeS005G022082P03LogY ^ 2))))) = N3.frac (-313534212619710650877864111456285222427644682654821920186793261539496979763882305213197481115748615118637156103461366757502685686095093031231039830172273) (2108395141910050244283537826290139221572079101069830244727004064952372417193825959714096550932979602913883524413228156139567877258346281242783959597711360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2108395141910050244283537826290139221572079101069830244727004064952372417193825959714096550932979602913883524413228156139567877258346281242783959597711360 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (947582368380 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (6325185425730150732850613478870417664716237303209490734181012194857117251581477879142289652798938808741650573239684468418703631775038843728351878793134080 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-313534212619710650877864111456285222427644682654821920186793261539496979763882305213197481115748615118637156103461366757502685686095093031231039830172273 : Int) * 947582368380 + (1 : Int) * 2108395141910050244283537826290139221572079101069830244727004064952372417193825959714096550932979602913883524413228156139567877258346281242783959597711360) * (6325185425730150732850613478870417664716237303209490734181012194857117251581477879142289652798938808741650573239684468418703631775038843728351878793134080 : Int) = (-940602637852456875472180207490283349583357627670755528088431127174877000744529689621645967593147992760323962800342361632407248655336611692302061493118803 : Int) * 2108395141910050244283537826290139221572079101069830244727004064952372417193825959714096550932979602913883524413228156139567877258346281242783959597711360 * 947582368380 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P03LogY) * q11EdgeS005G022082P03LogP6) / ((1 : Rat) - (q11EdgeS005G022082P03LogY ^ 2))))) + ((q11EdgeS005G022082P03LogUp - q11EdgeS005G022082P03LogDown) / q11EdgeS005G022082P03LogDown)) = N3.frac (-940602637852456875472180207490283349583357627670755528088431127174877000744529689621645967593147992760323962800342361632407248655336611692302061493118803) (6325185425730150732850613478870417664716237303209490734181012194857117251581477879142289652798938808741650573239684468418703631775038843728351878793134080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G022082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6325185425730150732850613478870417664716237303209490734181012194857117251581477879142289652798938808741650573239684468418703631775038843728351878793134080 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (6325185425730150732850613478870417664716237303209490734181012194857117251581477879142289652798938808741650573239684468418703631775038843728351878793134080 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-940602637852456875472180207490283349583357627670755528088431127174877000744529689621645967593147992760323962800342361632407248655336611692302061493118803 : Int) * 1 + (0 : Int) * 6325185425730150732850613478870417664716237303209490734181012194857117251581477879142289652798938808741650573239684468418703631775038843728351878793134080) * (6325185425730150732850613478870417664716237303209490734181012194857117251581477879142289652798938808741650573239684468418703631775038843728351878793134080 : Int) = (-940602637852456875472180207490283349583357627670755528088431127174877000744529689621645967593147992760323962800342361632407248655336611692302061493118803 : Int) * 6325185425730150732850613478870417664716237303209490734181012194857117251581477879142289652798938808741650573239684468418703631775038843728351878793134080 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P03LogY) * q11EdgeS005G022082P03LogP6) / ((1 : Rat) - (q11EdgeS005G022082P03LogY ^ 2))))) + ((q11EdgeS005G022082P03LogUp - q11EdgeS005G022082P03LogDown) / q11EdgeS005G022082P03LogDown)) + ((q11EdgeS005G022082P03LogK : Rat) * L2.hi)) = N3.frac (-940602637852456875472180207490283349583357627670755528088431127174877000744529689621645967593147992760323962800342361632407248655336611692302061493118803) (6325185425730150732850613478870417664716237303209490734181012194857117251581477879142289652798938808741650573239684468418703631775038843728351878793134080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1265037085146030146570122695774083532943247460641898146836202438971423450316295575828457930559787761748330114647936893683740726355007768745670375758626816 : Nat) := by decide +kernel
  have hInt114 : (-163505647319 : Int) * 1265037085146030146570122695774083532943247460641898146836202438971423450316295575828457930559787761748330114647936893683740726355007768745670375758626816 ≤ (-188120527571836937049611514000751671331121436101650499080803015372029853765965131357120630608230304227659935340034717189084887580660174572224965007515273 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-188120527571836937049611514000751671331121436101650499080803015372029853765965131357120630608230304227659935340034717189084887580660174572224965007515273 : Int) * 1099511627776 < ((-163505647319 : Int)+1) * 1265037085146030146570122695774083532943247460641898146836202438971423450316295575828457930559787761748330114647936893683740726355007768745670375758626816 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P03LogY) * q11EdgeS005G022082P03LogP6) / ((1 : Rat) - (q11EdgeS005G022082P03LogY ^ 2))))) + ((q11EdgeS005G022082P03LogK : Rat) * L2.lo))) = N3.frac (-163505647319) 1099511627776 := root129_rdn_cert (-163505647319 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6325185425730150732850613478870417664716237303209490734181012194857117251581477879142289652798938808741650573239684468418703631775038843728351878793134080 : Nat) := by decide +kernel
  have hInt118 : ((-163505647317 : Int)-1) * 6325185425730150732850613478870417664716237303209490734181012194857117251581477879142289652798938808741650573239684468418703631775038843728351878793134080 < (-940602637852456875472180207490283349583357627670755528088431127174877000744529689621645967593147992760323962800342361632407248655336611692302061493118803 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-940602637852456875472180207490283349583357627670755528088431127174877000744529689621645967593147992760323962800342361632407248655336611692302061493118803 : Int) * 1099511627776 ≤ (-163505647317 : Int) * 6325185425730150732850613478870417664716237303209490734181012194857117251581477879142289652798938808741650573239684468418703631775038843728351878793134080 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P03LogY) * q11EdgeS005G022082P03LogP6) / ((1 : Rat) - (q11EdgeS005G022082P03LogY ^ 2))))) + ((q11EdgeS005G022082P03LogUp - q11EdgeS005G022082P03LogDown) / q11EdgeS005G022082P03LogDown)) + ((q11EdgeS005G022082P03LogK : Rat) * L2.hi))) = N3.frac (-163505647317) 1099511627776 := root129_rup_cert (-163505647317 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G022082P03LogPositive.lo = N3.frac (-163505647319) (1099511627776) := by simp only [q11EdgeS005G022082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G022082P03LogPositive.hi = N3.frac (-163505647317) (1099511627776) := by simp only [q11EdgeS005G022082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-163505647319 : Int) * 1099511627776 = (-163505647319 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P03LogY) * q11EdgeS005G022082P03LogP6) / ((1 : Rat) - (q11EdgeS005G022082P03LogY ^ 2))))) + ((q11EdgeS005G022082P03LogK : Rat) * L2.lo))) = q11EdgeS005G022082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-163505647317 : Int) * 1099511627776 = (-163505647317 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G022082P03LogY * q11EdgeS005G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P03LogY) * q11EdgeS005G022082P03LogP6) / ((1 : Rat) - (q11EdgeS005G022082P03LogY ^ 2))))) + ((q11EdgeS005G022082P03LogUp - q11EdgeS005G022082P03LogDown) / q11EdgeS005G022082P03LogDown)) + ((q11EdgeS005G022082P03LogK : Rat) * L2.hi))) = q11EdgeS005G022082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G022082P03LogValue : QI := ⟨((-163505647319 : Rat) / 1099511627776), ((-163505647317 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G022082P03LogValue_exact : logI q11EdgeS005G022082P03LogArgument = q11EdgeS005G022082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G022082P03LogArgument q11EdgeS005G022082P03LogK q11EdgeS005G022082P03LogPositive q11EdgeS005G022082P03LogValue q11EdgeS005G022082P03LogK_exact q11EdgeS005G022082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P03LogArgument = N3.frac (174916591050423840876485763859964779449921) (202961591697396104755468606032633376562500) := by simp only [q11EdgeS005G022082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (202961591697396104755468606032633376562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 202961591697396104755468606032633376562500 < (174916591050423840876485763859964779449921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G022082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P03LogPositive.lo = N3.frac (-163505647319) (1099511627776) := by simp only [q11EdgeS005G022082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G022082P03LogPositive.hi = N3.frac (-163505647317) (1099511627776) := by simp only [q11EdgeS005G022082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G022082P03LogValue.lo = N3.frac (-163505647319) (1099511627776) := by simp only [q11EdgeS005G022082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G022082P03LogValue.hi = N3.frac (-163505647317) (1099511627776) := by simp only [q11EdgeS005G022082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-163505647319 : Int) * 1099511627776 = (-163505647319 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082P03LogPositive.lo = q11EdgeS005G022082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-163505647317 : Int) * 1099511627776 = (-163505647317 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G022082P03LogPositive.hi = q11EdgeS005G022082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G022082P03AtanMagnitude : Rat := ((49834327667772997387 : Rat) / 130198757940625000000)
def q11EdgeS005G022082P03AtanReduced : Rat := ((49834327667772997387 : Rat) / 130198757940625000000)
def q11EdgeS005G022082P03AtanRatio : Rat := ((-30530102605079005226 : Rat) / 310231843549022997387)
def q11EdgeS005G022082P03AtanDown : Rat := ((-27050900407 : Rat) / 274877906944)
def q11EdgeS005G022082P03AtanUp : Rat := ((-108203601627 : Rat) / 1099511627776)
def q11EdgeS005G022082P03AtanIndex : Nat := 2
theorem q11EdgeS005G022082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G022082P03AtanArgument = q11EdgeS005G022082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G022082P03AtanArgument = N3.frac (-49834327667772997387) (130198757940625000000) := by simp only [q11EdgeS005G022082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (130198757940625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-49834327667772997387 : Int) * 1 < (0 : Int) * 130198757940625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G022082P03AtanArgument) = N3.frac (49834327667772997387) (130198757940625000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-49834327667772997387) (130198757940625000000))
  have hBridge8 : q11EdgeS005G022082P03AtanMagnitude = N3.frac (49834327667772997387) (130198757940625000000) := by simp only [q11EdgeS005G022082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (130198757940625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (130198757940625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (49834327667772997387 : Int) * 130198757940625000000 = (49834327667772997387 : Int) * 130198757940625000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G022082P03AtanArgument) = q11EdgeS005G022082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G022082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G022082P03AtanMagnitude = q11EdgeS005G022082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G022082P03AtanMagnitude = N3.frac (49834327667772997387) (130198757940625000000) := by simp only [q11EdgeS005G022082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (130198757940625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (49834327667772997387 : Int) * 1 ≤ (1 : Int) * 130198757940625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G022082P03AtanReduced = N3.frac (49834327667772997387) (130198757940625000000) := by simp only [q11EdgeS005G022082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (130198757940625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (130198757940625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (49834327667772997387 : Int) * 130198757940625000000 = (49834327667772997387 : Int) * 130198757940625000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082P03AtanMagnitude = q11EdgeS005G022082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G022082P03AtanIndex_exact : atIdx q11EdgeS005G022082P03AtanReduced = q11EdgeS005G022082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G022082P03AtanReduced = N3.frac (49834327667772997387) (130198757940625000000) := by simp only [q11EdgeS005G022082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (130198757940625000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 130198757940625000000 ≤ (49834327667772997387 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (130198757940625000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 130198757940625000000 ≤ (49834327667772997387 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (130198757940625000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (49834327667772997387 : Int) * 8 < (5 : Int) * 130198757940625000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G022082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G022082P03AtanIndex]
theorem q11EdgeS005G022082P03AtanRatio_exact : (q11EdgeS005G022082P03AtanReduced - (q11EdgeS005G022082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G022082P03AtanReduced * ((q11EdgeS005G022082P03AtanIndex : Rat) / 4)) = q11EdgeS005G022082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G022082P03AtanReduced = N3.frac (49834327667772997387) (130198757940625000000) := by simp only [q11EdgeS005G022082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G022082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G022082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G022082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G022082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (130198757940625000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (130198757940625000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((49834327667772997387 : Int) * 2 - (1 : Int) * 130198757940625000000) * (130198757940625000000 : Int) = (-15265051302539502613 : Int) * 130198757940625000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G022082P03AtanReduced - ((q11EdgeS005G022082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-15265051302539502613) (130198757940625000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (130198757940625000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (260397515881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49834327667772997387 : Int) * (1 : Int) * (260397515881250000000 : Int) = (49834327667772997387 : Int) * 130198757940625000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P03AtanReduced * ((q11EdgeS005G022082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (49834327667772997387) (260397515881250000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (260397515881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (260397515881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 260397515881250000000 + (49834327667772997387 : Int) * 1) * (260397515881250000000 : Int) = (310231843549022997387 : Int) * 1 * 260397515881250000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G022082P03AtanReduced * ((q11EdgeS005G022082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (310231843549022997387) (260397515881250000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (130198757940625000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (260397515881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (310231843549022997387 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (310231843549022997387 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-15265051302539502613 : Int) * 260397515881250000000 * (310231843549022997387 : Int) = (-30530102605079005226 : Int) * 130198757940625000000 * (310231843549022997387 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G022082P03AtanReduced - ((q11EdgeS005G022082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082P03AtanReduced * ((q11EdgeS005G022082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-30530102605079005226) (310231843549022997387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G022082P03AtanRatio = N3.frac (-30530102605079005226) (310231843549022997387) := by simp only [q11EdgeS005G022082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (310231843549022997387 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (310231843549022997387 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-30530102605079005226 : Int) * 310231843549022997387 = (-30530102605079005226 : Int) * 310231843549022997387 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G022082P03AtanReduced - ((q11EdgeS005G022082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082P03AtanReduced * ((q11EdgeS005G022082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G022082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G022082P03AtanDown_exact : rdn q11EdgeS005G022082P03AtanRatio = q11EdgeS005G022082P03AtanDown := by
  have hBridge1 : q11EdgeS005G022082P03AtanRatio = N3.frac (-30530102605079005226) (310231843549022997387) := by simp only [q11EdgeS005G022082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (310231843549022997387 : Nat) := by decide +kernel
  have hInt3 : (-108203601628 : Int) * 310231843549022997387 ≤ (-30530102605079005226 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-30530102605079005226 : Int) * 1099511627776 < ((-108203601628 : Int)+1) * 310231843549022997387 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G022082P03AtanRatio) = N3.frac (-108203601628) 1099511627776 := root129_rdn_cert (-108203601628 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082P03AtanDown = N3.frac (-27050900407) (274877906944) := by simp only [q11EdgeS005G022082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-108203601628 : Int) * 274877906944 = (-27050900407 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G022082P03AtanRatio) = q11EdgeS005G022082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G022082P03AtanUp_exact : rup q11EdgeS005G022082P03AtanRatio = q11EdgeS005G022082P03AtanUp := by
  have hBridge1 : q11EdgeS005G022082P03AtanRatio = N3.frac (-30530102605079005226) (310231843549022997387) := by simp only [q11EdgeS005G022082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (310231843549022997387 : Nat) := by decide +kernel
  have hInt3 : ((-108203601627 : Int)-1) * 310231843549022997387 < (-30530102605079005226 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-30530102605079005226 : Int) * 1099511627776 ≤ (-108203601627 : Int) * 310231843549022997387 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G022082P03AtanRatio) = N3.frac (-108203601627) 1099511627776 := root129_rup_cert (-108203601627 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082P03AtanUp = N3.frac (-108203601627) (1099511627776) := by simp only [q11EdgeS005G022082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-108203601627 : Int) * 1099511627776 = (-108203601627 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G022082P03AtanRatio) = q11EdgeS005G022082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G022082P03AtanH0 : Rat := ((8505609580393292940220437920470589662172122182767778099574959110401380085549989240525618809892627346091189320769412373 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G022082P03AtanH1 : Rat := ((37427182945811277081350931561100237118039733830013543937243549061027509713920594155565067551483 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G022082P03AtanH2 : Rat := ((296879448972862446675431388572835675887190215145734002053513458525182453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G022082P03AtanH3 : Rat := ((560966524282962797326764376809917963475359745439 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G022082P03AtanH4 : Rat := ((824550740069592662719655 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G022082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082P03AtanP1 : Rat := ((731751212829432765649 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G022082P03AtanP2 : Rat := ((535459837477345807760294145908148954391201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G022082P03AtanP3 : Rat := ((391823385495498751264513239459369497942634377852553408500654449 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G022082P03AtanP4 : Rat := ((286717237551265586059779897066391007029915252710823761536152842998121674060546222401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G022082P03AtanP5 : Rat := ((209805686317243176034521775597246924528030241156476382356506121649077769984779804652201897133660867103249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G022082P03AtanP6 : Rat := ((153525565421154221212988228229263413919397332300547571383473400587839357236813251016133370705213441596870323701279261303493601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G022082P03AtanH6_exact : hsum (-q11EdgeS005G022082P03AtanDown ^ 2) 6 0 = q11EdgeS005G022082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G022082P03AtanDown = N3.frac (-27050900407) (274877906944) := by simp only [q11EdgeS005G022082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27050900407 : Int) * (-27050900407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (731751212829432765649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P03AtanDown ^ 2) = (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) := pow_two q11EdgeS005G022082P03AtanDown
  have hBridge8 : (q11EdgeS005G022082P03AtanDown ^ 2) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P03AtanDown ^ 2)) = N3.frac (-731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G022082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G022082P03AtanH5_exact : hsum (-q11EdgeS005G022082P03AtanDown ^ 2) 5 1 = q11EdgeS005G022082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G022082P03AtanDown = N3.frac (-27050900407) (274877906944) := by simp only [q11EdgeS005G022082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27050900407 : Int) * (-27050900407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (731751212829432765649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P03AtanDown ^ 2) = (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) := pow_two q11EdgeS005G022082P03AtanDown
  have hBridge8 : (q11EdgeS005G022082P03AtanDown ^ 2) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P03AtanDown ^ 2)) = N3.frac (-731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-731751212829432765649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P03AtanDown ^ 2)) * q11EdgeS005G022082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082P03AtanDown ^ 2)) * q11EdgeS005G022082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082P03AtanDown ^ 2)) * q11EdgeS005G022082P03AtanH6)) = q11EdgeS005G022082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P03AtanDown ^ 2) 5 0 q11EdgeS005G022082P03AtanH6 q11EdgeS005G022082P03AtanH5 q11EdgeS005G022082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_35ed54e0534f16ff : q11EdgeS005G022082P03AtanH4 = N3.frac (824550740069592662719655) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G022082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P03AtanH4_exact : hsum (-q11EdgeS005G022082P03AtanDown ^ 2) 4 2 = q11EdgeS005G022082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G022082P03AtanDown = N3.frac (-27050900407) (274877906944) := by simp only [q11EdgeS005G022082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27050900407 : Int) * (-27050900407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (731751212829432765649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P03AtanDown ^ 2) = (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) := pow_two q11EdgeS005G022082P03AtanDown
  have hBridge8 : (q11EdgeS005G022082P03AtanDown ^ 2) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P03AtanDown ^ 2)) = N3.frac (-731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P03AtanH4 = N3.frac (824550740069592662719655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_35ed54e0534f16ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-731751212829432765649 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-731751212829432765649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P03AtanDown ^ 2)) * q11EdgeS005G022082P03AtanH5) = N3.frac (-731751212829432765649) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-731751212829432765649 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824550740069592662719655 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082P03AtanDown ^ 2)) * q11EdgeS005G022082P03AtanH5)) = N3.frac (824550740069592662719655) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824550740069592662719655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824550740069592662719655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082P03AtanDown ^ 2)) * q11EdgeS005G022082P03AtanH5)) = q11EdgeS005G022082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P03AtanDown ^ 2) 4 1 q11EdgeS005G022082P03AtanH5 q11EdgeS005G022082P03AtanH4 q11EdgeS005G022082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6b219850924b72b6 : q11EdgeS005G022082P03AtanH3 = N3.frac (560966524282962797326764376809917963475359745439) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G022082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P03AtanH3_exact : hsum (-q11EdgeS005G022082P03AtanDown ^ 2) 3 3 = q11EdgeS005G022082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G022082P03AtanDown = N3.frac (-27050900407) (274877906944) := by simp only [q11EdgeS005G022082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27050900407 : Int) * (-27050900407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (731751212829432765649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P03AtanDown ^ 2) = (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) := pow_two q11EdgeS005G022082P03AtanDown
  have hBridge8 : (q11EdgeS005G022082P03AtanDown ^ 2) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P03AtanDown ^ 2)) = N3.frac (-731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P03AtanH3 = N3.frac (560966524282962797326764376809917963475359745439) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6b219850924b72b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P03AtanH4 = N3.frac (824550740069592662719655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_35ed54e0534f16ff
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-731751212829432765649 : Int) * (824550740069592662719655 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-603366004085330796045266727440301504601131095 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P03AtanDown ^ 2)) * q11EdgeS005G022082P03AtanH4) = N3.frac (-603366004085330796045266727440301504601131095) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-603366004085330796045266727440301504601131095 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560966524282962797326764376809917963475359745439 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082P03AtanDown ^ 2)) * q11EdgeS005G022082P03AtanH4)) = N3.frac (560966524282962797326764376809917963475359745439) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560966524282962797326764376809917963475359745439 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560966524282962797326764376809917963475359745439 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082P03AtanDown ^ 2)) * q11EdgeS005G022082P03AtanH4)) = q11EdgeS005G022082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P03AtanDown ^ 2) 3 2 q11EdgeS005G022082P03AtanH4 q11EdgeS005G022082P03AtanH3 q11EdgeS005G022082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4de4bf3aeb5f409d : q11EdgeS005G022082P03AtanH2 = N3.frac (296879448972862446675431388572835675887190215145734002053513458525182453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G022082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P03AtanH2_exact : hsum (-q11EdgeS005G022082P03AtanDown ^ 2) 2 4 = q11EdgeS005G022082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G022082P03AtanDown = N3.frac (-27050900407) (274877906944) := by simp only [q11EdgeS005G022082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27050900407 : Int) * (-27050900407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (731751212829432765649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P03AtanDown ^ 2) = (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) := pow_two q11EdgeS005G022082P03AtanDown
  have hBridge8 : (q11EdgeS005G022082P03AtanDown ^ 2) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P03AtanDown ^ 2)) = N3.frac (-731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P03AtanH2 = N3.frac (296879448972862446675431388572835675887190215145734002053513458525182453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4de4bf3aeb5f409d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P03AtanH3 = N3.frac (560966524282962797326764376809917963475359745439) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6b219850924b72b6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-731751212829432765649 : Int) * (560966524282962797326764376809917963475359745439 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-410487934500769473567294942407597804419688442279173123392674383624911 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P03AtanDown ^ 2)) * q11EdgeS005G022082P03AtanH3) = N3.frac (-410487934500769473567294942407597804419688442279173123392674383624911) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-410487934500769473567294942407597804419688442279173123392674383624911 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296879448972862446675431388572835675887190215145734002053513458525182453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082P03AtanDown ^ 2)) * q11EdgeS005G022082P03AtanH3)) = N3.frac (296879448972862446675431388572835675887190215145734002053513458525182453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296879448972862446675431388572835675887190215145734002053513458525182453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296879448972862446675431388572835675887190215145734002053513458525182453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082P03AtanDown ^ 2)) * q11EdgeS005G022082P03AtanH3)) = q11EdgeS005G022082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P03AtanDown ^ 2) 2 3 q11EdgeS005G022082P03AtanH3 q11EdgeS005G022082P03AtanH2 q11EdgeS005G022082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e24c2f441e7b6978 : q11EdgeS005G022082P03AtanH1 = N3.frac (37427182945811277081350931561100237118039733830013543937243549061027509713920594155565067551483) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G022082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P03AtanH1_exact : hsum (-q11EdgeS005G022082P03AtanDown ^ 2) 1 5 = q11EdgeS005G022082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G022082P03AtanDown = N3.frac (-27050900407) (274877906944) := by simp only [q11EdgeS005G022082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27050900407 : Int) * (-27050900407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (731751212829432765649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P03AtanDown ^ 2) = (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) := pow_two q11EdgeS005G022082P03AtanDown
  have hBridge8 : (q11EdgeS005G022082P03AtanDown ^ 2) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P03AtanDown ^ 2)) = N3.frac (-731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P03AtanH1 = N3.frac (37427182945811277081350931561100237118039733830013543937243549061027509713920594155565067551483) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e24c2f441e7b6978
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P03AtanH2 = N3.frac (296879448972862446675431388572835675887190215145734002053513458525182453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4de4bf3aeb5f409d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-731751212829432765649 : Int) * (296879448972862446675431388572835675887190215145734002053513458525182453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-217241896850025792889944760705071298191402084932957974512326443041456705705868174704115956997 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P03AtanDown ^ 2)) * q11EdgeS005G022082P03AtanH2) = N3.frac (-217241896850025792889944760705071298191402084932957974512326443041456705705868174704115956997) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-217241896850025792889944760705071298191402084932957974512326443041456705705868174704115956997 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37427182945811277081350931561100237118039733830013543937243549061027509713920594155565067551483 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082P03AtanDown ^ 2)) * q11EdgeS005G022082P03AtanH2)) = N3.frac (37427182945811277081350931561100237118039733830013543937243549061027509713920594155565067551483) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37427182945811277081350931561100237118039733830013543937243549061027509713920594155565067551483 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37427182945811277081350931561100237118039733830013543937243549061027509713920594155565067551483 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082P03AtanDown ^ 2)) * q11EdgeS005G022082P03AtanH2)) = q11EdgeS005G022082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P03AtanDown ^ 2) 1 4 q11EdgeS005G022082P03AtanH2 q11EdgeS005G022082P03AtanH1 q11EdgeS005G022082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_22122f1d23aa223f : q11EdgeS005G022082P03AtanH0 = N3.frac (8505609580393292940220437920470589662172122182767778099574959110401380085549989240525618809892627346091189320769412373) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G022082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P03AtanH0_exact : hsum (-q11EdgeS005G022082P03AtanDown ^ 2) 0 6 = q11EdgeS005G022082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G022082P03AtanDown = N3.frac (-27050900407) (274877906944) := by simp only [q11EdgeS005G022082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27050900407 : Int) * (-27050900407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (731751212829432765649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P03AtanDown ^ 2) = (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) := pow_two q11EdgeS005G022082P03AtanDown
  have hBridge8 : (q11EdgeS005G022082P03AtanDown ^ 2) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P03AtanDown ^ 2)) = N3.frac (-731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P03AtanH0 = N3.frac (8505609580393292940220437920470589662172122182767778099574959110401380085549989240525618809892627346091189320769412373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_22122f1d23aa223f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P03AtanH1 = N3.frac (37427182945811277081350931561100237118039733830013543937243549061027509713920594155565067551483) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e24c2f441e7b6978
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-731751212829432765649 : Int) * (37427182945811277081350931561100237118039733830013543937243549061027509713920594155565067551483 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-27387386513386464188741701216761702490458852992395194452593179955584035589875432508783225930887197370996053381407467 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P03AtanDown ^ 2)) * q11EdgeS005G022082P03AtanH1) = N3.frac (-27387386513386464188741701216761702490458852992395194452593179955584035589875432508783225930887197370996053381407467) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-27387386513386464188741701216761702490458852992395194452593179955584035589875432508783225930887197370996053381407467 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8505609580393292940220437920470589662172122182767778099574959110401380085549989240525618809892627346091189320769412373 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082P03AtanDown ^ 2)) * q11EdgeS005G022082P03AtanH1)) = N3.frac (8505609580393292940220437920470589662172122182767778099574959110401380085549989240525618809892627346091189320769412373) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8505609580393292940220437920470589662172122182767778099574959110401380085549989240525618809892627346091189320769412373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8505609580393292940220437920470589662172122182767778099574959110401380085549989240525618809892627346091189320769412373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082P03AtanDown ^ 2)) * q11EdgeS005G022082P03AtanH1)) = q11EdgeS005G022082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P03AtanDown ^ 2) 0 5 q11EdgeS005G022082P03AtanH1 q11EdgeS005G022082P03AtanH0 q11EdgeS005G022082P03AtanH1_exact hBridge33
theorem q11EdgeS005G022082P03AtanP0_exact : (q11EdgeS005G022082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G022082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G022082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d2b9aaacc376c059 : q11EdgeS005G022082P03AtanP1 = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G022082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P03AtanP1_exact : (q11EdgeS005G022082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G022082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G022082P03AtanP1 = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d2b9aaacc376c059
  have hBridge2 : q11EdgeS005G022082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P03AtanDown = N3.frac (-27050900407) (274877906944) := by simp only [q11EdgeS005G022082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27050900407 : Int) * (-27050900407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (731751212829432765649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P03AtanDown ^ 2) = (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) := pow_two q11EdgeS005G022082P03AtanDown
  have hBridge10 : (q11EdgeS005G022082P03AtanDown ^ 2) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (731751212829432765649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (731751212829432765649 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P03AtanP0 * (q11EdgeS005G022082P03AtanDown ^ 2)) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (731751212829432765649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (731751212829432765649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P03AtanP0 * (q11EdgeS005G022082P03AtanDown ^ 2)) = q11EdgeS005G022082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P03AtanDown ^ 2) 0 q11EdgeS005G022082P03AtanP0 q11EdgeS005G022082P03AtanP1 q11EdgeS005G022082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6ff033c294a53c8b : q11EdgeS005G022082P03AtanP2 = N3.frac (535459837477345807760294145908148954391201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G022082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P03AtanP2_exact : (q11EdgeS005G022082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G022082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G022082P03AtanP2 = N3.frac (535459837477345807760294145908148954391201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6ff033c294a53c8b
  have hBridge2 : q11EdgeS005G022082P03AtanP1 = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d2b9aaacc376c059
  have hBridge3 : q11EdgeS005G022082P03AtanDown = N3.frac (-27050900407) (274877906944) := by simp only [q11EdgeS005G022082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27050900407 : Int) * (-27050900407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (731751212829432765649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P03AtanDown ^ 2) = (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) := pow_two q11EdgeS005G022082P03AtanDown
  have hBridge10 : (q11EdgeS005G022082P03AtanDown ^ 2) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (731751212829432765649 : Int) * (731751212829432765649 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (535459837477345807760294145908148954391201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P03AtanP1 * (q11EdgeS005G022082P03AtanDown ^ 2)) = N3.frac (535459837477345807760294145908148954391201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (535459837477345807760294145908148954391201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (535459837477345807760294145908148954391201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P03AtanP1 * (q11EdgeS005G022082P03AtanDown ^ 2)) = q11EdgeS005G022082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P03AtanDown ^ 2) 1 q11EdgeS005G022082P03AtanP1 q11EdgeS005G022082P03AtanP2 q11EdgeS005G022082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4f94b3c446bb1f89 : q11EdgeS005G022082P03AtanP3 = N3.frac (391823385495498751264513239459369497942634377852553408500654449) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G022082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P03AtanP3_exact : (q11EdgeS005G022082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G022082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G022082P03AtanP3 = N3.frac (391823385495498751264513239459369497942634377852553408500654449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4f94b3c446bb1f89
  have hBridge2 : q11EdgeS005G022082P03AtanP2 = N3.frac (535459837477345807760294145908148954391201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6ff033c294a53c8b
  have hBridge3 : q11EdgeS005G022082P03AtanDown = N3.frac (-27050900407) (274877906944) := by simp only [q11EdgeS005G022082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27050900407 : Int) * (-27050900407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (731751212829432765649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P03AtanDown ^ 2) = (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) := pow_two q11EdgeS005G022082P03AtanDown
  have hBridge10 : (q11EdgeS005G022082P03AtanDown ^ 2) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (535459837477345807760294145908148954391201 : Int) * (731751212829432765649 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (391823385495498751264513239459369497942634377852553408500654449 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P03AtanP2 * (q11EdgeS005G022082P03AtanDown ^ 2)) = N3.frac (391823385495498751264513239459369497942634377852553408500654449) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (391823385495498751264513239459369497942634377852553408500654449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (391823385495498751264513239459369497942634377852553408500654449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P03AtanP2 * (q11EdgeS005G022082P03AtanDown ^ 2)) = q11EdgeS005G022082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P03AtanDown ^ 2) 2 q11EdgeS005G022082P03AtanP2 q11EdgeS005G022082P03AtanP3 q11EdgeS005G022082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a6130b7236fd99cb : q11EdgeS005G022082P03AtanP4 = N3.frac (286717237551265586059779897066391007029915252710823761536152842998121674060546222401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G022082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P03AtanP4_exact : (q11EdgeS005G022082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G022082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G022082P03AtanP4 = N3.frac (286717237551265586059779897066391007029915252710823761536152842998121674060546222401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a6130b7236fd99cb
  have hBridge2 : q11EdgeS005G022082P03AtanP3 = N3.frac (391823385495498751264513239459369497942634377852553408500654449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4f94b3c446bb1f89
  have hBridge3 : q11EdgeS005G022082P03AtanDown = N3.frac (-27050900407) (274877906944) := by simp only [q11EdgeS005G022082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27050900407 : Int) * (-27050900407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (731751212829432765649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P03AtanDown ^ 2) = (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) := pow_two q11EdgeS005G022082P03AtanDown
  have hBridge10 : (q11EdgeS005G022082P03AtanDown ^ 2) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (391823385495498751264513239459369497942634377852553408500654449 : Int) * (731751212829432765649 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (286717237551265586059779897066391007029915252710823761536152842998121674060546222401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P03AtanP3 * (q11EdgeS005G022082P03AtanDown ^ 2)) = N3.frac (286717237551265586059779897066391007029915252710823761536152842998121674060546222401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286717237551265586059779897066391007029915252710823761536152842998121674060546222401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (286717237551265586059779897066391007029915252710823761536152842998121674060546222401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P03AtanP3 * (q11EdgeS005G022082P03AtanDown ^ 2)) = q11EdgeS005G022082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P03AtanDown ^ 2) 3 q11EdgeS005G022082P03AtanP3 q11EdgeS005G022082P03AtanP4 q11EdgeS005G022082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5dae058a5f7c15fd : q11EdgeS005G022082P03AtanP5 = N3.frac (209805686317243176034521775597246924528030241156476382356506121649077769984779804652201897133660867103249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G022082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P03AtanP5_exact : (q11EdgeS005G022082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G022082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G022082P03AtanP5 = N3.frac (209805686317243176034521775597246924528030241156476382356506121649077769984779804652201897133660867103249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5dae058a5f7c15fd
  have hBridge2 : q11EdgeS005G022082P03AtanP4 = N3.frac (286717237551265586059779897066391007029915252710823761536152842998121674060546222401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a6130b7236fd99cb
  have hBridge3 : q11EdgeS005G022082P03AtanDown = N3.frac (-27050900407) (274877906944) := by simp only [q11EdgeS005G022082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27050900407 : Int) * (-27050900407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (731751212829432765649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P03AtanDown ^ 2) = (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) := pow_two q11EdgeS005G022082P03AtanDown
  have hBridge10 : (q11EdgeS005G022082P03AtanDown ^ 2) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (286717237551265586059779897066391007029915252710823761536152842998121674060546222401 : Int) * (731751212829432765649 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (209805686317243176034521775597246924528030241156476382356506121649077769984779804652201897133660867103249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P03AtanP4 * (q11EdgeS005G022082P03AtanDown ^ 2)) = N3.frac (209805686317243176034521775597246924528030241156476382356506121649077769984779804652201897133660867103249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (209805686317243176034521775597246924528030241156476382356506121649077769984779804652201897133660867103249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (209805686317243176034521775597246924528030241156476382356506121649077769984779804652201897133660867103249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P03AtanP4 * (q11EdgeS005G022082P03AtanDown ^ 2)) = q11EdgeS005G022082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P03AtanDown ^ 2) 4 q11EdgeS005G022082P03AtanP4 q11EdgeS005G022082P03AtanP5 q11EdgeS005G022082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eda877c0a48d6351 : q11EdgeS005G022082P03AtanP6 = N3.frac (153525565421154221212988228229263413919397332300547571383473400587839357236813251016133370705213441596870323701279261303493601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G022082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P03AtanP6_exact : (q11EdgeS005G022082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G022082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G022082P03AtanP6 = N3.frac (153525565421154221212988228229263413919397332300547571383473400587839357236813251016133370705213441596870323701279261303493601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_eda877c0a48d6351
  have hBridge2 : q11EdgeS005G022082P03AtanP5 = N3.frac (209805686317243176034521775597246924528030241156476382356506121649077769984779804652201897133660867103249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5dae058a5f7c15fd
  have hBridge3 : q11EdgeS005G022082P03AtanDown = N3.frac (-27050900407) (274877906944) := by simp only [q11EdgeS005G022082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27050900407 : Int) * (-27050900407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (731751212829432765649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P03AtanDown ^ 2) = (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanDown) := pow_two q11EdgeS005G022082P03AtanDown
  have hBridge10 : (q11EdgeS005G022082P03AtanDown ^ 2) = N3.frac (731751212829432765649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (209805686317243176034521775597246924528030241156476382356506121649077769984779804652201897133660867103249 : Int) * (731751212829432765649 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (153525565421154221212988228229263413919397332300547571383473400587839357236813251016133370705213441596870323701279261303493601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P03AtanP5 * (q11EdgeS005G022082P03AtanDown ^ 2)) = N3.frac (153525565421154221212988228229263413919397332300547571383473400587839357236813251016133370705213441596870323701279261303493601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153525565421154221212988228229263413919397332300547571383473400587839357236813251016133370705213441596870323701279261303493601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (153525565421154221212988228229263413919397332300547571383473400587839357236813251016133370705213441596870323701279261303493601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P03AtanP5 * (q11EdgeS005G022082P03AtanDown ^ 2)) = q11EdgeS005G022082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P03AtanDown ^ 2) 5 q11EdgeS005G022082P03AtanP5 q11EdgeS005G022082P03AtanP6 q11EdgeS005G022082P03AtanP5_exact hBridge19
def q11EdgeS005G022082P03AtanSeries : QI := ⟨((-226000912330151321669816656270005437114610873994927937743245767590901571209262491785638537531206581946179520825181049060193406716227480378272004083609103 : Rat) / (45045 * 2 ^ 494)), ((-226000912328027152525192994556844892569640619672260298264450153577220002513044916058806244371334615754444876851958537476231627579758465878524340790563313 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G022082P03AtanShifted : QI := ⟨((80318340493908722996059133419447629346944172423999392764456394340149991493545529018183941413235661971169956063130278996271539410250835455673483484327108145939823715617 : Rat) / (4295825958251953125 * 2 ^ 494)), ((16063668098822259910394374560001675990545062194613094324344217763803775738899480567302332407813922403254478913206134488749756815717273383198427843342894401646186412179 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS005G022082P03AtanPositive : QI := ⟨((80318340493908722996059133419447629346944172423999392764456394340149991493545529018183941413235661971169956063130278996271539410250835455673483484327108145939823715617 : Rat) / (4295825958251953125 * 2 ^ 494)), ((16063668098822259910394374560001675990545062194613094324344217763803775738899480567302332407813922403254478913206134488749756815717273383198427843342894401646186412179 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS005G022082P03AtanValue : QI := ⟨((-100482406103 : Rat) / 274877906944), ((-200964812205 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5987442ee795f4a7 : q11EdgeS005G022082P03AtanSeries.lo = N3.frac (-226000912330151321669816656270005437114610873994927937743245767590901571209262491785638537531206581946179520825181049060193406716227480378272004083609103) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_109f72d4eda93b5e : q11EdgeS005G022082P03AtanSeries.hi = N3.frac (-226000912328027152525192994556844892569640619672260298264450153577220002513044916058806244371334615754444876851958537476231627579758465878524340790563313) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P03AtanSeries_exact : atser q11EdgeS005G022082P03AtanRatio = q11EdgeS005G022082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G022082P03AtanRatio q11EdgeS005G022082P03AtanDown q11EdgeS005G022082P03AtanUp q11EdgeS005G022082P03AtanH0 q11EdgeS005G022082P03AtanP6 q11EdgeS005G022082P03AtanSeries
    q11EdgeS005G022082P03AtanDown_exact q11EdgeS005G022082P03AtanUp_exact q11EdgeS005G022082P03AtanH0_exact q11EdgeS005G022082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P03AtanDown = N3.frac (-27050900407) (274877906944) := by simp only [q11EdgeS005G022082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082P03AtanUp = N3.frac (-108203601627) (1099511627776) := by simp only [q11EdgeS005G022082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082P03AtanH0 = N3.frac (8505609580393292940220437920470589662172122182767778099574959110401380085549989240525618809892627346091189320769412373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_22122f1d23aa223f
  have hBridge7 : q11EdgeS005G022082P03AtanP6 = N3.frac (153525565421154221212988228229263413919397332300547571383473400587839357236813251016133370705213441596870323701279261303493601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_eda877c0a48d6351
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-27050900407 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-27050900407 : Int) * (8505609580393292940220437920470589662172122182767778099574959110401380085549989240525618809892627346091189320769412373 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-230084397660044027216679270812576107523981852457886616980277947926565050489565898765380082758451328702677483056315350713936535811 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanH0) = N3.frac (-230084397660044027216679270812576107523981852457886616980277947926565050489565898765380082758451328702677483056315350713936535811) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G022082P03AtanDown) = N3.frac (27050900407) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-27050900407) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (27050900407 : Int) * (153525565421154221212988228229263413919397332300547571383473400587839357236813251016133370705213441596870323701279261303493601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4153004780136005849020191296693190572902434761523596545060062165035257707927929967295315361175940164314650169337156916015334401812795607 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G022082P03AtanDown) * q11EdgeS005G022082P03AtanP6) = N3.frac (4153004780136005849020191296693190572902434761523596545060062165035257707927929967295315361175940164314650169337156916015334401812795607) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4153004780136005849020191296693190572902434761523596545060062165035257707927929967295315361175940164314650169337156916015334401812795607 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4153004780136005849020191296693190572902434761523596545060062165035257707927929967295315361175940164314650169337156916015334401812795607 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G022082P03AtanDown) * q11EdgeS005G022082P03AtanP6) / (13 : Rat)) = N3.frac (4153004780136005849020191296693190572902434761523596545060062165035257707927929967295315361175940164314650169337156916015334401812795607) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-230084397660044027216679270812576107523981852457886616980277947926565050489565898765380082758451328702677483056315350713936535811 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4153004780136005849020191296693190572902434761523596545060062165035257707927929967295315361175940164314650169337156916015334401812795607 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-226000912330151321669816656270005437114610873994927937743245767590901571209262491785638537531206581946179520825181049060193406716227480378272004083609103 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanH0) - (((-q11EdgeS005G022082P03AtanDown) * q11EdgeS005G022082P03AtanP6) / (13 : Rat))) = N3.frac (-226000912330151321669816656270005437114610873994927937743245767590901571209262491785638537531206581946179520825181049060193406716227480378272004083609103) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-230084397660044027216679270812576107523981852457886616980277947926565050489565898765380082758451328702677483056315350713936535811 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4153004780136005849020191296693190572902434761523596545060062165035257707927929967295315361175940164314650169337156916015334401812795607 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-226000912330122541346690313749471727188924790184257723870348409066844304978458797449722596976533225410726571559842348534519900218799494110867441410052593 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanH0) + (((-q11EdgeS005G022082P03AtanDown) * q11EdgeS005G022082P03AtanP6) / (13 : Rat))) = N3.frac (-226000912330122541346690313749471727188924790184257723870348409066844304978458797449722596976533225410726571559842348534519900218799494110867441410052593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-108203601627 : Int) * 274877906944 - (-27050900407 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G022082P03AtanUp - q11EdgeS005G022082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-226000912330122541346690313749471727188924790184257723870348409066844304978458797449722596976533225410726571559842348534519900218799494110867441410052593 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-226000912328027152525192994556844892569640619672260298264450153577220002513044916058806244371334615754444876851958537476231627579758465878524340790563313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanH0) + (((-q11EdgeS005G022082P03AtanDown) * q11EdgeS005G022082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G022082P03AtanUp - q11EdgeS005G022082P03AtanDown)) = N3.frac (-226000912328027152525192994556844892569640619672260298264450153577220002513044916058806244371334615754444876851958537476231627579758465878524340790563313) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G022082P03AtanSeries.lo = N3.frac (-226000912330151321669816656270005437114610873994927937743245767590901571209262491785638537531206581946179520825181049060193406716227480378272004083609103) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5987442ee795f4a7
  have hBridge53 : q11EdgeS005G022082P03AtanSeries.hi = N3.frac (-226000912328027152525192994556844892569640619672260298264450153577220002513044916058806244371334615754444876851958537476231627579758465878524340790563313) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_109f72d4eda93b5e
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-226000912330151321669816656270005437114610873994927937743245767590901571209262491785638537531206581946179520825181049060193406716227480378272004083609103 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-226000912330151321669816656270005437114610873994927937743245767590901571209262491785638537531206581946179520825181049060193406716227480378272004083609103 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanH0) - (((-q11EdgeS005G022082P03AtanDown) * q11EdgeS005G022082P03AtanP6) / (13 : Rat))) = q11EdgeS005G022082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-226000912328027152525192994556844892569640619672260298264450153577220002513044916058806244371334615754444876851958537476231627579758465878524340790563313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-226000912328027152525192994556844892569640619672260298264450153577220002513044916058806244371334615754444876851958537476231627579758465878524340790563313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G022082P03AtanDown * q11EdgeS005G022082P03AtanH0) + (((-q11EdgeS005G022082P03AtanDown) * q11EdgeS005G022082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G022082P03AtanUp - q11EdgeS005G022082P03AtanDown)) = q11EdgeS005G022082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9cf13b791ea5d8ee : q11EdgeS005G022082P03AtanShifted.lo = N3.frac (80318340493908722996059133419447629346944172423999392764456394340149991493545529018183941413235661971169956063130278996271539410250835455673483484327108145939823715617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce58ad5f46a867db : q11EdgeS005G022082P03AtanShifted.hi = N3.frac (16063668098822259910394374560001675990545062194613094324344217763803775738899480567302332407813922403254478913206134488749756815717273383198427843342894401646186412179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P03AtanShifted_exact : atanS q11EdgeS005G022082P03AtanReduced = q11EdgeS005G022082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G022082P03AtanReduced q11EdgeS005G022082P03AtanRatio q11EdgeS005G022082P03AtanIndex q11EdgeS005G022082P03AtanSeries q11EdgeS005G022082P03AtanShifted
    q11EdgeS005G022082P03AtanIndex_exact q11EdgeS005G022082P03AtanRatio_exact q11EdgeS005G022082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082P03AtanSeries.lo = N3.frac (-226000912330151321669816656270005437114610873994927937743245767590901571209262491785638537531206581946179520825181049060193406716227480378272004083609103) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5987442ee795f4a7
  have hBridge9 : q11EdgeS005G022082P03AtanSeries.hi = N3.frac (-226000912328027152525192994556844892569640619672260298264450153577220002513044916058806244371334615754444876851958537476231627579758465878524340790563313) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_109f72d4eda93b5e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-226000912330151321669816656270005437114610873994927937743245767590901571209262491785638537531206581946179520825181049060193406716227480378272004083609103 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (80318340493908722996059133419447629346944172423999392764456394340149991493545529018183941413235661971169956063130278996271539410250835455673483484327108145939823715617 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G022082P03AtanSeries.lo) = N3.frac (80318340493908722996059133419447629346944172423999392764456394340149991493545529018183941413235661971169956063130278996271539410250835455673483484327108145939823715617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-226000912328027152525192994556844892569640619672260298264450153577220002513044916058806244371334615754444876851958537476231627579758465878524340790563313 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (16063668098822259910394374560001675990545062194613094324344217763803775738899480567302332407813922403254478913206134488749756815717273383198427843342894401646186412179 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G022082P03AtanSeries.hi) = N3.frac (16063668098822259910394374560001675990545062194613094324344217763803775738899480567302332407813922403254478913206134488749756815717273383198427843342894401646186412179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G022082P03AtanShifted.lo = N3.frac (80318340493908722996059133419447629346944172423999392764456394340149991493545529018183941413235661971169956063130278996271539410250835455673483484327108145939823715617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9cf13b791ea5d8ee
  have hBridge21 : q11EdgeS005G022082P03AtanShifted.hi = N3.frac (16063668098822259910394374560001675990545062194613094324344217763803775738899480567302332407813922403254478913206134488749756815717273383198427843342894401646186412179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ce58ad5f46a867db
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (80318340493908722996059133419447629346944172423999392764456394340149991493545529018183941413235661971169956063130278996271539410250835455673483484327108145939823715617 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (80318340493908722996059133419447629346944172423999392764456394340149991493545529018183941413235661971169956063130278996271539410250835455673483484327108145939823715617 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G022082P03AtanSeries.lo) = q11EdgeS005G022082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (16063668098822259910394374560001675990545062194613094324344217763803775738899480567302332407813922403254478913206134488749756815717273383198427843342894401646186412179 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (16063668098822259910394374560001675990545062194613094324344217763803775738899480567302332407813922403254478913206134488749756815717273383198427843342894401646186412179 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G022082P03AtanSeries.hi) = q11EdgeS005G022082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G022082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_80eef095a7a6be3d : q11EdgeS005G022082P03AtanPositive.lo = N3.frac (80318340493908722996059133419447629346944172423999392764456394340149991493545529018183941413235661971169956063130278996271539410250835455673483484327108145939823715617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c8c144a643bcc7f : q11EdgeS005G022082P03AtanPositive.hi = N3.frac (16063668098822259910394374560001675990545062194613094324344217763803775738899480567302332407813922403254478913206134488749756815717273383198427843342894401646186412179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P03AtanPositive_exact : atanP q11EdgeS005G022082P03AtanMagnitude = q11EdgeS005G022082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G022082P03AtanMagnitude q11EdgeS005G022082P03AtanReduced q11EdgeS005G022082P03AtanShifted q11EdgeS005G022082P03AtanPositive
    q11EdgeS005G022082P03AtanReduced_exact q11EdgeS005G022082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P03AtanMagnitude = N3.frac (49834327667772997387) (130198757940625000000) := by simp only [q11EdgeS005G022082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (130198757940625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (49834327667772997387 : Int) * 1 ≤ (1 : Int) * 130198757940625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P03AtanShifted.lo = N3.frac (80318340493908722996059133419447629346944172423999392764456394340149991493545529018183941413235661971169956063130278996271539410250835455673483484327108145939823715617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9cf13b791ea5d8ee
  have hBridge10 : q11EdgeS005G022082P03AtanShifted.hi = N3.frac (16063668098822259910394374560001675990545062194613094324344217763803775738899480567302332407813922403254478913206134488749756815717273383198427843342894401646186412179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ce58ad5f46a867db
  have hBridge11 : q11EdgeS005G022082P03AtanPositive.lo = N3.frac (80318340493908722996059133419447629346944172423999392764456394340149991493545529018183941413235661971169956063130278996271539410250835455673483484327108145939823715617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_80eef095a7a6be3d
  have hBridge12 : q11EdgeS005G022082P03AtanPositive.hi = N3.frac (16063668098822259910394374560001675990545062194613094324344217763803775738899480567302332407813922403254478913206134488749756815717273383198427843342894401646186412179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7c8c144a643bcc7f
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (80318340493908722996059133419447629346944172423999392764456394340149991493545529018183941413235661971169956063130278996271539410250835455673483484327108145939823715617 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (80318340493908722996059133419447629346944172423999392764456394340149991493545529018183941413235661971169956063130278996271539410250835455673483484327108145939823715617 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G022082P03AtanShifted.lo = q11EdgeS005G022082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (16063668098822259910394374560001675990545062194613094324344217763803775738899480567302332407813922403254478913206134488749756815717273383198427843342894401646186412179 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (16063668098822259910394374560001675990545062194613094324344217763803775738899480567302332407813922403254478913206134488749756815717273383198427843342894401646186412179 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G022082P03AtanShifted.hi = q11EdgeS005G022082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G022082P03AtanValue_exact : atanI q11EdgeS005G022082P03AtanArgument = q11EdgeS005G022082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G022082P03AtanArgument q11EdgeS005G022082P03AtanMagnitude q11EdgeS005G022082P03AtanPositive q11EdgeS005G022082P03AtanValue
    q11EdgeS005G022082P03AtanMagnitude_exact q11EdgeS005G022082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P03AtanArgument = N3.frac (-49834327667772997387) (130198757940625000000) := by simp only [q11EdgeS005G022082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (130198757940625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-49834327667772997387 : Int) * 1 < (0 : Int) * 130198757940625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P03AtanPositive.lo = N3.frac (80318340493908722996059133419447629346944172423999392764456394340149991493545529018183941413235661971169956063130278996271539410250835455673483484327108145939823715617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_80eef095a7a6be3d
  have hBridge10 : q11EdgeS005G022082P03AtanPositive.hi = N3.frac (16063668098822259910394374560001675990545062194613094324344217763803775738899480567302332407813922403254478913206134488749756815717273383198427843342894401646186412179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7c8c144a643bcc7f
  have hBridge11 : (-q11EdgeS005G022082P03AtanPositive.hi) = N3.frac (-16063668098822259910394374560001675990545062194613094324344217763803775738899480567302332407813922403254478913206134488749756815717273383198427843342894401646186412179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (16063668098822259910394374560001675990545062194613094324344217763803775738899480567302332407813922403254478913206134488749756815717273383198427843342894401646186412179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-401929624412 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (-16063668098822259910394374560001675990545062194613094324344217763803775738899480567302332407813922403254478913206134488749756815717273383198427843342894401646186412179 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41697970325776147832578685240649856333462605524577626176808710255676790657869361365194281107373371126466531562687564749428122353760551771778171429924043922334438916096 rfl
  have hInt14 : (-16063668098822259910394374560001675990545062194613094324344217763803775738899480567302332407813922403254478913206134488749756815717273383198427843342894401646186412179 : Int) * 1099511627776 < ((-401929624412 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2245518252031311561978829514360511242301645518029756788957141383799731209360745621780465271531315073812969722426110665673582041387429731853653875675956077665561083903 rfl
  have hBridge15 : (rdn (-q11EdgeS005G022082P03AtanPositive.hi)) = N3.frac (-401929624412) 1099511627776 := root129_rdn_cert (-401929624412 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G022082P03AtanPositive.lo) = N3.frac (-80318340493908722996059133419447629346944172423999392764456394340149991493545529018183941413235661971169956063130278996271539410250835455673483484327108145939823715617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (80318340493908722996059133419447629346944172423999392764456394340149991493545529018183941413235661971169956063130278996271539410250835455673483484327108145939823715617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-401929624410 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-80318340493908722996059133419447629346944172423999392764456394340149991493545529018183941413235661971169956063130278996271539410250835455673483484327108145939823715617 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 211507687480715395925714682646995165870718981346533405411664494681328542580064879425553525216794199621883248014419092672649530266086367318115613422915061099463817822207 rfl
  have hInt19 : (-80318340493908722996059133419447629346944172423999392764456394340149991493545529018183941413235661971169956063130278996271539410250835455673483484327108145939823715617 : Int) * 1099511627776 ≤ (-401929624410 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8209755408321901047072891128056672008102273866503509417164763516054066756085655509320206677729231379514258411149284402858991709653540200043513105084938900536182177792 rfl
  have hBridge20 : (rup (-q11EdgeS005G022082P03AtanPositive.lo)) = N3.frac (-401929624410) 1099511627776 := root129_rup_cert (-401929624410 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G022082P03AtanValue.lo = N3.frac (-100482406103) (274877906944) := by simp only [q11EdgeS005G022082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G022082P03AtanValue.hi = N3.frac (-200964812205) (549755813888) := by simp only [q11EdgeS005G022082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-401929624412 : Int) * 274877906944 = (-100482406103 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G022082P03AtanPositive.hi)) = q11EdgeS005G022082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-401929624410 : Int) * 549755813888 = (-200964812205 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G022082P03AtanPositive.lo)) = q11EdgeS005G022082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G022082P03 : EV := ⟨⟨((2720560161 : Rat) / 68719476736), ((43528962579 : Rat) / 1099511627776)⟩, ⟨((-163505647319 : Rat) / 2199023255552), ((-163505647317 : Rat) / 2199023255552)⟩, ⟨((-100482406103 : Rat) / 274877906944), ((-200964812205 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G022082P03AtU_exact : edge q11EdgeS005G022082P03U q11EdgeS005G022082Y = q11EdgeS005G022082P03 := by
  refine q11Edge082_exact q11EdgeS005G022082P03U q11EdgeS005G022082Y q11EdgeS005G022082P03LogArgument q11EdgeS005G022082P03AtanArgument q11EdgeS005G022082P03LogValue q11EdgeS005G022082P03AtanValue q11EdgeS005G022082P03
    q11EdgeS005G022082P03LogArgument_exact q11EdgeS005G022082P03AtanArgument_exact q11EdgeS005G022082P03LogValue_exact q11EdgeS005G022082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P03U = N3.frac (-149502983003318992161) (450512587723579711250) := by simp only [q11EdgeS005G022082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (450512587723579711250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-149502983003318992161 : Int) * 1 < (0 : Int) * 450512587723579711250 := by decide +kernel
  have hBridge19 : q11EdgeS005G022082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 360410070178863769 ≤ (312477019057500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G022082P03LogValue.lo = N3.frac (-163505647319) (1099511627776) := by simp only [q11EdgeS005G022082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G022082P03LogValue.hi = N3.frac (-163505647317) (1099511627776) := by simp only [q11EdgeS005G022082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-163505647319 : Int) * (2199023255552 : Int) = (-163505647319 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P03LogValue.lo) = N3.frac (-163505647319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-163505647317 : Int) * (2199023255552 : Int) = (-163505647317 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P03LogValue.hi) = N3.frac (-163505647317) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G022082P03AtanValue.lo = N3.frac (-100482406103) (274877906944) := by simp only [q11EdgeS005G022082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G022082P03AtanValue.hi = N3.frac (-200964812205) (549755813888) := by simp only [q11EdgeS005G022082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-163505647317 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2362528902869 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P03LogValue.hi) - (1 : Rat)) = N3.frac (-2362528902869) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (450512587723579711250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (990687657323062245308351119360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-149502983003318992161 : Int) * (-2362528902869 : Int) * (990687657323062245308351119360000 : Int) = (353205118410473973135758141409909 : Int) * 450512587723579711250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P03LogValue.hi) - (1 : Rat))) = N3.frac (353205118410473973135758141409909) (990687657323062245308351119360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3095898929134569516588597248 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (312477019057500000 : Int) * (-100482406103 : Int) * (3095898929134569516588597248 : Int) = (-981201335212205790872578125 : Int) * 360410070178863769 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G022082Y * q11EdgeS005G022082P03AtanValue.lo) = N3.frac (-981201335212205790872578125) (3095898929134569516588597248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (990687657323062245308351119360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3095898929134569516588597248 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (990687657323062245308351119360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((353205118410473973135758141409909 : Int) * 3095898929134569516588597248 + (-981201335212205790872578125 : Int) * 990687657323062245308351119360000) * (990687657323062245308351119360000 : Int) = (39220691142568120056533141409909 : Int) * 990687657323062245308351119360000 * 3095898929134569516588597248 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P03AtanValue.lo)) = N3.frac (39220691142568120056533141409909) (990687657323062245308351119360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-163505647319 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2362528902871 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P03LogValue.lo) - (1 : Rat)) = N3.frac (-2362528902871) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (450512587723579711250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (990687657323062245308351119360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-149502983003318992161 : Int) * (-2362528902871 : Int) * (990687657323062245308351119360000 : Int) = (353205118410772979101764779394231 : Int) * 450512587723579711250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P03LogValue.lo) - (1 : Rat))) = N3.frac (353205118410772979101764779394231) (990687657323062245308351119360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (312477019057500000 : Int) * (-200964812205 : Int) * (6191797858269139033177194496 : Int) = (-1962402670414646674899609375 : Int) * 360410070178863769 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G022082Y * q11EdgeS005G022082P03AtanValue.hi) = N3.frac (-1962402670414646674899609375) (6191797858269139033177194496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (990687657323062245308351119360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (990687657323062245308351119360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((353205118410772979101764779394231 : Int) * 6191797858269139033177194496 + (-1962402670414646674899609375 : Int) * 990687657323062245308351119360000) * (990687657323062245308351119360000 : Int) = (39220691144429511117827279394231 : Int) * 990687657323062245308351119360000 * 6191797858269139033177194496 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P03AtanValue.hi)) = N3.frac (39220691144429511117827279394231) (990687657323062245308351119360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (990687657323062245308351119360000 : Nat) := by decide +kernel
  have hInt79 : (43528962576 : Int) * 990687657323062245308351119360000 ≤ (39220691142568120056533141409909 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (39220691142568120056533141409909 : Int) * 1099511627776 < ((43528962576 : Int)+1) * 990687657323062245308351119360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P03AtanValue.lo))) = N3.frac (43528962576) 1099511627776 := root129_rdn_cert (43528962576 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (990687657323062245308351119360000 : Nat) := by decide +kernel
  have hInt83 : ((43528962579 : Int)-1) * 990687657323062245308351119360000 < (39220691144429511117827279394231 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (39220691144429511117827279394231 : Int) * 1099511627776 ≤ (43528962579 : Int) * 990687657323062245308351119360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P03AtanValue.hi))) = N3.frac (43528962579) 1099511627776 := root129_rup_cert (43528962579 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G022082P03.g.lo = N3.frac (2720560161) (68719476736) := by simp only [q11EdgeS005G022082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (43528962576 : Int) * 68719476736 = (2720560161 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P03AtanValue.lo))) = q11EdgeS005G022082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G022082P03.g.hi = N3.frac (43528962579) (1099511627776) := by simp only [q11EdgeS005G022082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (43528962579 : Int) * 1099511627776 = (43528962579 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P03AtanValue.hi))) = q11EdgeS005G022082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G022082P03.l.lo = N3.frac (-163505647319) (2199023255552) := by simp only [q11EdgeS005G022082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-163505647319 : Int) * 2199023255552 = (-163505647319 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P03LogValue.lo) = q11EdgeS005G022082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G022082P03.l.hi = N3.frac (-163505647317) (2199023255552) := by simp only [q11EdgeS005G022082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-163505647317 : Int) * 2199023255552 = (-163505647317 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P03LogValue.hi) = q11EdgeS005G022082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G022082P03.a.lo = N3.frac (-100482406103) (274877906944) := by simp only [q11EdgeS005G022082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-100482406103 : Int) * 274877906944 = (-100482406103 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G022082P03AtanValue.lo = q11EdgeS005G022082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G022082P03.a.hi = N3.frac (-200964812205) (549755813888) := by simp only [q11EdgeS005G022082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-200964812205 : Int) * 549755813888 = (-200964812205 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G022082P03AtanValue.hi = q11EdgeS005G022082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G022082P03_exact : edge (q11EdgeS005G022082X - pinnedEdge 3) q11EdgeS005G022082Y = q11EdgeS005G022082P03 := by
  rw [q11EdgeS005G022082P03U_exact]
  exact q11EdgeS005G022082P03AtU_exact

end Li2Lean.P0.Q11Data
end
