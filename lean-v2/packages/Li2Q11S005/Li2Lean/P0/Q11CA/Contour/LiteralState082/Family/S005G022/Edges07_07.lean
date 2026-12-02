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

def q11EdgeS005G022082P07U : Rat := ((-187379638432554423893 : Rat) / 225256293861789855625)
def q11EdgeS005G022082P07LogArgument : Rat := ((73252491179998115270648240003655129275449 : Rat) / 50740397924349026188867151508158344140625)
def q11EdgeS005G022082P07AtanArgument : Rat := ((-187379638432554423893 : Rat) / 195298136910937500000)
theorem q11EdgeS005G022082P07U_exact : q11EdgeS005G022082X - pinnedEdge 7 = q11EdgeS005G022082P07U := by
  have hBridge1 : q11EdgeS005G022082X = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (225256293861789855625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((528269537295673309481 : Int) * 32 - (36 : Int) * 1802050350894318845000) * (225256293861789855625 : Int) = (-187379638432554423893 : Int) * 1802050350894318845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082X - pinnedEdge 7) = N3.frac (-187379638432554423893) (225256293861789855625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G022082P07U = N3.frac (-187379638432554423893) (225256293861789855625) := by simp only [q11EdgeS005G022082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (225256293861789855625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (225256293861789855625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-187379638432554423893 : Int) * 225256293861789855625 = (-187379638432554423893 : Int) * 225256293861789855625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G022082X - pinnedEdge 7) = q11EdgeS005G022082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G022082P07LogArgument_exact : q11EdgeS005G022082P07U ^ 2 + q11EdgeS005G022082Y ^ 2 = q11EdgeS005G022082P07LogArgument := by
  have hBridge1 : q11EdgeS005G022082P07U = N3.frac (-187379638432554423893) (225256293861789855625) := by simp only [q11EdgeS005G022082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (225256293861789855625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (225256293861789855625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (50740397924349026188867151508158344140625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-187379638432554423893 : Int) * (-187379638432554423893 : Int) * (50740397924349026188867151508158344140625 : Int) = (35111128899114826915841111097405129275449 : Int) * 225256293861789855625 * 225256293861789855625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P07U * q11EdgeS005G022082P07U) = N3.frac (35111128899114826915841111097405129275449) (50740397924349026188867151508158344140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P07U ^ 2) = (q11EdgeS005G022082P07U * q11EdgeS005G022082P07U) := pow_two q11EdgeS005G022082P07U
  have hBridge8 : (q11EdgeS005G022082P07U ^ 2) = N3.frac (35111128899114826915841111097405129275449) (50740397924349026188867151508158344140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (312477019057500000 : Int) * (312477019057500000 : Int) * (129895418686333507043499907860885361 : Int) = (97641887439061218188306250000000000 : Int) * 360410070178863769 * 360410070178863769 := by decide +kernel
  have hBridge14 : (q11EdgeS005G022082Y * q11EdgeS005G022082Y) = N3.frac (97641887439061218188306250000000000) (129895418686333507043499907860885361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G022082Y ^ 2) = (q11EdgeS005G022082Y * q11EdgeS005G022082Y) := pow_two q11EdgeS005G022082Y
  have hBridge16 : (q11EdgeS005G022082Y ^ 2) = N3.frac (97641887439061218188306250000000000) (129895418686333507043499907860885361) := hBridge15.trans hBridge14
  have hInt17 : (50740397924349026188867151508158344140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (50740397924349026188867151508158344140625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((35111128899114826915841111097405129275449 : Int) * 129895418686333507043499907860885361 + (97641887439061218188306250000000000 : Int) * 50740397924349026188867151508158344140625) * (50740397924349026188867151508158344140625 : Int) = (73252491179998115270648240003655129275449 : Int) * 50740397924349026188867151508158344140625 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G022082P07U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = N3.frac (73252491179998115270648240003655129275449) (50740397924349026188867151508158344140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082P07LogArgument = N3.frac (73252491179998115270648240003655129275449) (50740397924349026188867151508158344140625) := by simp only [q11EdgeS005G022082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (50740397924349026188867151508158344140625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (50740397924349026188867151508158344140625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (73252491179998115270648240003655129275449 : Int) * 50740397924349026188867151508158344140625 = (73252491179998115270648240003655129275449 : Int) * 50740397924349026188867151508158344140625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G022082P07U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = q11EdgeS005G022082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G022082P07AtanArgument_exact : q11EdgeS005G022082P07U / q11EdgeS005G022082Y = q11EdgeS005G022082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G022082P07U = N3.frac (-187379638432554423893) (225256293861789855625) := by simp only [q11EdgeS005G022082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (225256293861789855625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (195298136910937500000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (312477019057500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-187379638432554423893 : Int) * 360410070178863769 * (195298136910937500000 : Int) = (-187379638432554423893 : Int) * 225256293861789855625 * (312477019057500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P07U / q11EdgeS005G022082Y) = N3.frac (-187379638432554423893) (195298136910937500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G022082P07AtanArgument = N3.frac (-187379638432554423893) (195298136910937500000) := by simp only [q11EdgeS005G022082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (195298136910937500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (195298136910937500000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-187379638432554423893 : Int) * 195298136910937500000 = (-187379638432554423893 : Int) * 195298136910937500000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082P07U / q11EdgeS005G022082Y) = q11EdgeS005G022082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G022082P07LogK : Int := 1
def q11EdgeS005G022082P07LogDown : Rat := ((793667069147 : Rat) / 1099511627776)
def q11EdgeS005G022082P07LogUp : Rat := ((198416767287 : Rat) / 274877906944)
def q11EdgeS005G022082P07LogY : Rat := ((-305844558629 : Rat) / 1893178696923)
theorem q11EdgeS005G022082P07LogK_exact : logRed q11EdgeS005G022082P07LogArgument = q11EdgeS005G022082P07LogK := by
  have hBridge1 : q11EdgeS005G022082P07LogArgument = N3.frac (73252491179998115270648240003655129275449) (50740397924349026188867151508158344140625) := by simp only [q11EdgeS005G022082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (50740397924349026188867151508158344140625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-14311251699389961584519925670848419274826 : Int) * 73252491179998115270648240003655129275449 + (20660753201961527753769631333653975975947 : Int) * 50740397924349026188867151508158344140625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G022082P07LogArgument.num = (73252491179998115270648240003655129275449 : Int) ∧ q11EdgeS005G022082P07LogArgument.den = (50740397924349026188867151508158344140625 : Nat) := N3.canonical hInt2 (-14311251699389961584519925670848419274826) (20660753201961527753769631333653975975947) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 73252491179998115270648240003655129275449 := by decide +kernel
  have hInt6 : (73252491179998115270648240003655129275449 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 73252491179998115270648240003655129275449 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 50740397924349026188867151508158344140625 := by decide +kernel
  have hInt9 : (50740397924349026188867151508158344140625 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 50740397924349026188867151508158344140625 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (50740397924349026188867151508158344140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (50740397924349026188867151508158344140625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (73252491179998115270648240003655129275449 : Int) * 1 * (50740397924349026188867151508158344140625 : Int) = (73252491179998115270648240003655129275449 : Int) * 50740397924349026188867151508158344140625 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P07LogArgument / pow2z (0 : Int)) = N3.frac (73252491179998115270648240003655129275449) (50740397924349026188867151508158344140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50740397924349026188867151508158344140625 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 50740397924349026188867151508158344140625 < (73252491179998115270648240003655129275449 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G022082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (135 : Int) - 135 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G022082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G022082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 73252491179998115270648240003655129275449 : Int) - (Nat.log2 50740397924349026188867151508158344140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G022082P07LogArgument (0) he hBridge42
theorem q11EdgeS005G022082P07LogDown_exact : rdn (q11EdgeS005G022082P07LogArgument / pow2z q11EdgeS005G022082P07LogK) = q11EdgeS005G022082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G022082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G022082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P07LogArgument = N3.frac (73252491179998115270648240003655129275449) (50740397924349026188867151508158344140625) := by simp only [q11EdgeS005G022082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (50740397924349026188867151508158344140625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (101480795848698052377734303016316688281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (73252491179998115270648240003655129275449 : Int) * 1 * (101480795848698052377734303016316688281250 : Int) = (73252491179998115270648240003655129275449 : Int) * 50740397924349026188867151508158344140625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P07LogArgument / pow2z q11EdgeS005G022082P07LogK) = N3.frac (73252491179998115270648240003655129275449) (101480795848698052377734303016316688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101480795848698052377734303016316688281250 : Nat) := by decide +kernel
  have hInt17 : (793667069147 : Int) * 101480795848698052377734303016316688281250 ≤ (73252491179998115270648240003655129275449 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (73252491179998115270648240003655129275449 : Int) * 1099511627776 < ((793667069147 : Int)+1) * 101480795848698052377734303016316688281250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G022082P07LogArgument / pow2z q11EdgeS005G022082P07LogK)) = N3.frac (793667069147) 1099511627776 := root129_rdn_cert (793667069147 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082P07LogDown = N3.frac (793667069147) (1099511627776) := by simp only [q11EdgeS005G022082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (793667069147 : Int) * 1099511627776 = (793667069147 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G022082P07LogArgument / pow2z q11EdgeS005G022082P07LogK)) = q11EdgeS005G022082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082P07LogUp_exact : rup (q11EdgeS005G022082P07LogArgument / pow2z q11EdgeS005G022082P07LogK) = q11EdgeS005G022082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G022082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G022082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P07LogArgument = N3.frac (73252491179998115270648240003655129275449) (50740397924349026188867151508158344140625) := by simp only [q11EdgeS005G022082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (50740397924349026188867151508158344140625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (101480795848698052377734303016316688281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (73252491179998115270648240003655129275449 : Int) * 1 * (101480795848698052377734303016316688281250 : Int) = (73252491179998115270648240003655129275449 : Int) * 50740397924349026188867151508158344140625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P07LogArgument / pow2z q11EdgeS005G022082P07LogK) = N3.frac (73252491179998115270648240003655129275449) (101480795848698052377734303016316688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101480795848698052377734303016316688281250 : Nat) := by decide +kernel
  have hInt17 : ((793667069148 : Int)-1) * 101480795848698052377734303016316688281250 < (73252491179998115270648240003655129275449 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (73252491179998115270648240003655129275449 : Int) * 1099511627776 ≤ (793667069148 : Int) * 101480795848698052377734303016316688281250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G022082P07LogArgument / pow2z q11EdgeS005G022082P07LogK)) = N3.frac (793667069148) 1099511627776 := root129_rup_cert (793667069148 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082P07LogUp = N3.frac (198416767287) (274877906944) := by simp only [q11EdgeS005G022082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (793667069148 : Int) * 274877906944 = (198416767287 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G022082P07LogArgument / pow2z q11EdgeS005G022082P07LogK)) = q11EdgeS005G022082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082P07LogY_exact : logCoordinate q11EdgeS005G022082P07LogDown = q11EdgeS005G022082P07LogY := by
  have hBridge1 : q11EdgeS005G022082P07LogDown = N3.frac (793667069147) (1099511627776) := by simp only [q11EdgeS005G022082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((793667069147 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-305844558629 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082P07LogDown - (1 : Rat)) = N3.frac (-305844558629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((793667069147 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1893178696923 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082P07LogDown + (1 : Rat)) = N3.frac (1893178696923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-305844558629 : Int) * 1099511627776 * (1893178696923 : Int) = (-305844558629 : Int) * 1099511627776 * (1893178696923 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G022082P07LogDown - (1 : Rat)) / (q11EdgeS005G022082P07LogDown + (1 : Rat))) = N3.frac (-305844558629) (1893178696923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G022082P07LogDown = ((q11EdgeS005G022082P07LogDown - (1 : Rat)) / (q11EdgeS005G022082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G022082P07LogDown = N3.frac (-305844558629) (1893178696923) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G022082P07LogY = N3.frac (-305844558629) (1893178696923) := by simp only [q11EdgeS005G022082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-305844558629 : Int) * 1893178696923 = (-305844558629 : Int) * 1893178696923 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G022082P07LogDown = q11EdgeS005G022082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G022082P07LogH0 : Rat := ((229719791086327754248377436749783880361376245451627136116402519031010797747745982199387682284355447619253591779719707353485228 : Rat) / 227707229117600962594078896890532563817918820586668096371240824021245706375621034906373762321482999701117538104403771894599865)
def q11EdgeS005G022082P07LogH1 : Rat := ((21515316796120479992982554998529683690529749334238511554494057929207102456937413305232135325401388843 : Rat) / 63532157043999252459206079236753647063980399708649824664332643068874571789144227469429886064959577185)
def q11EdgeS005G022082P07LogH2 : Rat := ((3612656456246482672124971442274654922552529429810270811271034522075198066528 : Rat) / 17725985223678563612685083670338351544297111379343608075453396143890670344265)
def q11EdgeS005G022082P07LogH3 : Rat := ((144235122404929349691861522984241143614695092328135 : Rat) / 989138624499917346075577100980113906308688018476157)
def q11EdgeS005G022082P07LogH4 : Rat := ((4474138823300051283509332 : Rat) / 39425381363313751186347219)
def q11EdgeS005G022082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082P07LogP1 : Rat := ((93540894042967818359641 : Rat) / 3584125578483068289667929)
def q11EdgeS005G022082P07LogP2 : Rat := ((8749898858357732287027098732695102196017648881 : Rat) / 12845956162336588910072429882858622159853091149041)
def q11EdgeS005G022082P07LogP3 : Rat := ((818473361996325714752324612802904225690040732081925524784694919211721 : Rat) / 46041520061502762630350866676203510504667821764528852144034795178936806089)
def q11EdgeS005G022082P07LogP4 : Rat := ((76560730031489946823584251221705882486500611689287668049854396225501195751880396835000552161 : Rat) / 165018589724673383010924881134425057309039999243246297829435436542531355296478512907610093675219681)
def q11EdgeS005G022082P07LogP5 : Rat := ((7161559135727865319365102956799482632587409850797689715840168351721272297334801751805367730009669487289788277734201 : Rat) / 591447348357405097646958173741643022903685248277059990574651490964274562014600090665905876159696103119785813258191615310649)
def q11EdgeS005G022082P07LogP6 : Rat := ((669898644297568434800789746684363814910506875325521938181146261411938247430724774158353948487294761352771305128405935970297346936023781841 : Rat) / 2119821569573761355183693881344797962644513477963044070183822478994593766887222862903686506033541062088448064431728239777837053986114083332387475921)
theorem q11EdgeS005G022082P07LogH6_exact : hsum (q11EdgeS005G022082P07LogY ^ 2) 6 0 = q11EdgeS005G022082P07LogH6 := by
  have hBridge1 : q11EdgeS005G022082P07LogY = N3.frac (-305844558629) (1893178696923) := by simp only [q11EdgeS005G022082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-305844558629 : Int) * (-305844558629 : Int) * (3584125578483068289667929 : Int) = (93540894042967818359641 : Int) * 1893178696923 * 1893178696923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) = N3.frac (93540894042967818359641) (3584125578483068289667929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P07LogY ^ 2) = (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) := pow_two q11EdgeS005G022082P07LogY
  have hBridge8 : (q11EdgeS005G022082P07LogY ^ 2) = N3.frac (93540894042967818359641) (3584125578483068289667929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G022082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G022082P07LogH5_exact : hsum (q11EdgeS005G022082P07LogY ^ 2) 5 1 = q11EdgeS005G022082P07LogH5 := by
  have hBridge1 : q11EdgeS005G022082P07LogY = N3.frac (-305844558629) (1893178696923) := by simp only [q11EdgeS005G022082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-305844558629 : Int) * (-305844558629 : Int) * (3584125578483068289667929 : Int) = (93540894042967818359641 : Int) * 1893178696923 * 1893178696923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) = N3.frac (93540894042967818359641) (3584125578483068289667929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P07LogY ^ 2) = (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) := pow_two q11EdgeS005G022082P07LogY
  have hBridge8 : (q11EdgeS005G022082P07LogY ^ 2) = N3.frac (93540894042967818359641) (3584125578483068289667929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (93540894042967818359641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3584125578483068289667929 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P07LogY ^ 2) * q11EdgeS005G022082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082P07LogY ^ 2) * q11EdgeS005G022082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082P07LogY ^ 2) * q11EdgeS005G022082P07LogH6)) = q11EdgeS005G022082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P07LogY ^ 2) 5 0 q11EdgeS005G022082P07LogH6 q11EdgeS005G022082P07LogH5 q11EdgeS005G022082P07LogH6_exact hBridge32
theorem q11EdgeS005G022082P07LogH4_exact : hsum (q11EdgeS005G022082P07LogY ^ 2) 4 2 = q11EdgeS005G022082P07LogH4 := by
  have hBridge1 : q11EdgeS005G022082P07LogY = N3.frac (-305844558629) (1893178696923) := by simp only [q11EdgeS005G022082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-305844558629 : Int) * (-305844558629 : Int) * (3584125578483068289667929 : Int) = (93540894042967818359641 : Int) * 1893178696923 * 1893178696923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) = N3.frac (93540894042967818359641) (3584125578483068289667929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P07LogY ^ 2) = (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) := pow_two q11EdgeS005G022082P07LogY
  have hBridge8 : (q11EdgeS005G022082P07LogY ^ 2) = N3.frac (93540894042967818359641) (3584125578483068289667929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P07LogH4 = N3.frac (4474138823300051283509332) (39425381363313751186347219) := by simp only [q11EdgeS005G022082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39425381363313751186347219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (93540894042967818359641 : Int) * (1 : Int) * (39425381363313751186347219 : Int) = (93540894042967818359641 : Int) * 3584125578483068289667929 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P07LogY ^ 2) * q11EdgeS005G022082P07LogH5) = N3.frac (93540894042967818359641) (39425381363313751186347219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39425381363313751186347219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (39425381363313751186347219 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39425381363313751186347219 + (93540894042967818359641 : Int) * 9) * (39425381363313751186347219 : Int) = (4474138823300051283509332 : Int) * 9 * 39425381363313751186347219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082P07LogY ^ 2) * q11EdgeS005G022082P07LogH5)) = N3.frac (4474138823300051283509332) (39425381363313751186347219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39425381363313751186347219 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (39425381363313751186347219 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4474138823300051283509332 : Int) * 39425381363313751186347219 = (4474138823300051283509332 : Int) * 39425381363313751186347219 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082P07LogY ^ 2) * q11EdgeS005G022082P07LogH5)) = q11EdgeS005G022082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P07LogY ^ 2) 4 1 q11EdgeS005G022082P07LogH5 q11EdgeS005G022082P07LogH4 q11EdgeS005G022082P07LogH5_exact hBridge32
theorem q11EdgeS005G022082P07LogH3_exact : hsum (q11EdgeS005G022082P07LogY ^ 2) 3 3 = q11EdgeS005G022082P07LogH3 := by
  have hBridge1 : q11EdgeS005G022082P07LogY = N3.frac (-305844558629) (1893178696923) := by simp only [q11EdgeS005G022082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-305844558629 : Int) * (-305844558629 : Int) * (3584125578483068289667929 : Int) = (93540894042967818359641 : Int) * 1893178696923 * 1893178696923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) = N3.frac (93540894042967818359641) (3584125578483068289667929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P07LogY ^ 2) = (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) := pow_two q11EdgeS005G022082P07LogY
  have hBridge8 : (q11EdgeS005G022082P07LogY ^ 2) = N3.frac (93540894042967818359641) (3584125578483068289667929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P07LogH3 = N3.frac (144235122404929349691861522984241143614695092328135) (989138624499917346075577100980113906308688018476157) := by simp only [q11EdgeS005G022082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P07LogH4 = N3.frac (4474138823300051283509332) (39425381363313751186347219) := by simp only [q11EdgeS005G022082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (39425381363313751186347219 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (141305517785702478010796728711444843758384002639451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (93540894042967818359641 : Int) * (4474138823300051283509332 : Int) * (141305517785702478010796728711444843758384002639451 : Int) = (418514945603838811580684896113757122330155669812 : Int) * 3584125578483068289667929 * 39425381363313751186347219 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P07LogY ^ 2) * q11EdgeS005G022082P07LogH4) = N3.frac (418514945603838811580684896113757122330155669812) (141305517785702478010796728711444843758384002639451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (141305517785702478010796728711444843758384002639451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (989138624499917346075577100980113906308688018476157 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 141305517785702478010796728711444843758384002639451 + (418514945603838811580684896113757122330155669812 : Int) * 7) * (989138624499917346075577100980113906308688018476157 : Int) = (144235122404929349691861522984241143614695092328135 : Int) * 7 * 141305517785702478010796728711444843758384002639451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082P07LogY ^ 2) * q11EdgeS005G022082P07LogH4)) = N3.frac (144235122404929349691861522984241143614695092328135) (989138624499917346075577100980113906308688018476157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (989138624499917346075577100980113906308688018476157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (989138624499917346075577100980113906308688018476157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (144235122404929349691861522984241143614695092328135 : Int) * 989138624499917346075577100980113906308688018476157 = (144235122404929349691861522984241143614695092328135 : Int) * 989138624499917346075577100980113906308688018476157 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082P07LogY ^ 2) * q11EdgeS005G022082P07LogH4)) = q11EdgeS005G022082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P07LogY ^ 2) 3 2 q11EdgeS005G022082P07LogH4 q11EdgeS005G022082P07LogH3 q11EdgeS005G022082P07LogH4_exact hBridge32
theorem q11EdgeS005G022082P07LogH2_exact : hsum (q11EdgeS005G022082P07LogY ^ 2) 2 4 = q11EdgeS005G022082P07LogH2 := by
  have hBridge1 : q11EdgeS005G022082P07LogY = N3.frac (-305844558629) (1893178696923) := by simp only [q11EdgeS005G022082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-305844558629 : Int) * (-305844558629 : Int) * (3584125578483068289667929 : Int) = (93540894042967818359641 : Int) * 1893178696923 * 1893178696923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) = N3.frac (93540894042967818359641) (3584125578483068289667929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P07LogY ^ 2) = (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) := pow_two q11EdgeS005G022082P07LogY
  have hBridge8 : (q11EdgeS005G022082P07LogY ^ 2) = N3.frac (93540894042967818359641) (3584125578483068289667929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P07LogH2 = N3.frac (3612656456246482672124971442274654922552529429810270811271034522075198066528) (17725985223678563612685083670338351544297111379343608075453396143890670344265) := by simp only [q11EdgeS005G022082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P07LogH3 = N3.frac (144235122404929349691861522984241143614695092328135) (989138624499917346075577100980113906308688018476157) := by simp only [q11EdgeS005G022082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (989138624499917346075577100980113906308688018476157 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3545197044735712722537016734067670308859422275868721615090679228778134068853 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (93540894042967818359641 : Int) * (144235122404929349691861522984241143614695092328135 : Int) * (3545197044735712722537016734067670308859422275868721615090679228778134068853 : Int) = (13491882302153989917590941641396922738621430788309839236071058659412799535 : Int) * 3584125578483068289667929 * 989138624499917346075577100980113906308688018476157 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P07LogY ^ 2) * q11EdgeS005G022082P07LogH3) = N3.frac (13491882302153989917590941641396922738621430788309839236071058659412799535) (3545197044735712722537016734067670308859422275868721615090679228778134068853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3545197044735712722537016734067670308859422275868721615090679228778134068853 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17725985223678563612685083670338351544297111379343608075453396143890670344265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3545197044735712722537016734067670308859422275868721615090679228778134068853 + (13491882302153989917590941641396922738621430788309839236071058659412799535 : Int) * 5) * (17725985223678563612685083670338351544297111379343608075453396143890670344265 : Int) = (3612656456246482672124971442274654922552529429810270811271034522075198066528 : Int) * 5 * 3545197044735712722537016734067670308859422275868721615090679228778134068853 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082P07LogY ^ 2) * q11EdgeS005G022082P07LogH3)) = N3.frac (3612656456246482672124971442274654922552529429810270811271034522075198066528) (17725985223678563612685083670338351544297111379343608075453396143890670344265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17725985223678563612685083670338351544297111379343608075453396143890670344265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17725985223678563612685083670338351544297111379343608075453396143890670344265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3612656456246482672124971442274654922552529429810270811271034522075198066528 : Int) * 17725985223678563612685083670338351544297111379343608075453396143890670344265 = (3612656456246482672124971442274654922552529429810270811271034522075198066528 : Int) * 17725985223678563612685083670338351544297111379343608075453396143890670344265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082P07LogY ^ 2) * q11EdgeS005G022082P07LogH3)) = q11EdgeS005G022082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P07LogY ^ 2) 2 3 q11EdgeS005G022082P07LogH3 q11EdgeS005G022082P07LogH2 q11EdgeS005G022082P07LogH3_exact hBridge32
theorem q11EdgeS005G022082P07LogH1_exact : hsum (q11EdgeS005G022082P07LogY ^ 2) 1 5 = q11EdgeS005G022082P07LogH1 := by
  have hBridge1 : q11EdgeS005G022082P07LogY = N3.frac (-305844558629) (1893178696923) := by simp only [q11EdgeS005G022082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-305844558629 : Int) * (-305844558629 : Int) * (3584125578483068289667929 : Int) = (93540894042967818359641 : Int) * 1893178696923 * 1893178696923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) = N3.frac (93540894042967818359641) (3584125578483068289667929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P07LogY ^ 2) = (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) := pow_two q11EdgeS005G022082P07LogY
  have hBridge8 : (q11EdgeS005G022082P07LogY ^ 2) = N3.frac (93540894042967818359641) (3584125578483068289667929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P07LogH1 = N3.frac (21515316796120479992982554998529683690529749334238511554494057929207102456937413305232135325401388843) (63532157043999252459206079236753647063980399708649824664332643068874571789144227469429886064959577185) := by simp only [q11EdgeS005G022082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P07LogH2 = N3.frac (3612656456246482672124971442274654922552529429810270811271034522075198066528) (17725985223678563612685083670338351544297111379343608075453396143890670344265) := by simp only [q11EdgeS005G022082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17725985223678563612685083670338351544297111379343608075453396143890670344265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (63532157043999252459206079236753647063980399708649824664332643068874571789144227469429886064959577185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (93540894042967818359641 : Int) * (3612656456246482672124971442274654922552529429810270811271034522075198066528 : Int) * (63532157043999252459206079236753647063980399708649824664332643068874571789144227469429886064959577185 : Int) = (337931114787395839913861919611801335869616098021903333049843572915578527222670815422173303748196448 : Int) * 3584125578483068289667929 * 17725985223678563612685083670338351544297111379343608075453396143890670344265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P07LogY ^ 2) * q11EdgeS005G022082P07LogH2) = N3.frac (337931114787395839913861919611801335869616098021903333049843572915578527222670815422173303748196448) (63532157043999252459206079236753647063980399708649824664332643068874571789144227469429886064959577185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63532157043999252459206079236753647063980399708649824664332643068874571789144227469429886064959577185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (63532157043999252459206079236753647063980399708649824664332643068874571789144227469429886064959577185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 63532157043999252459206079236753647063980399708649824664332643068874571789144227469429886064959577185 + (337931114787395839913861919611801335869616098021903333049843572915578527222670815422173303748196448 : Int) * 3) * (63532157043999252459206079236753647063980399708649824664332643068874571789144227469429886064959577185 : Int) = (21515316796120479992982554998529683690529749334238511554494057929207102456937413305232135325401388843 : Int) * 3 * 63532157043999252459206079236753647063980399708649824664332643068874571789144227469429886064959577185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082P07LogY ^ 2) * q11EdgeS005G022082P07LogH2)) = N3.frac (21515316796120479992982554998529683690529749334238511554494057929207102456937413305232135325401388843) (63532157043999252459206079236753647063980399708649824664332643068874571789144227469429886064959577185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63532157043999252459206079236753647063980399708649824664332643068874571789144227469429886064959577185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (63532157043999252459206079236753647063980399708649824664332643068874571789144227469429886064959577185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21515316796120479992982554998529683690529749334238511554494057929207102456937413305232135325401388843 : Int) * 63532157043999252459206079236753647063980399708649824664332643068874571789144227469429886064959577185 = (21515316796120479992982554998529683690529749334238511554494057929207102456937413305232135325401388843 : Int) * 63532157043999252459206079236753647063980399708649824664332643068874571789144227469429886064959577185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082P07LogY ^ 2) * q11EdgeS005G022082P07LogH2)) = q11EdgeS005G022082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P07LogY ^ 2) 1 4 q11EdgeS005G022082P07LogH2 q11EdgeS005G022082P07LogH1 q11EdgeS005G022082P07LogH2_exact hBridge32
theorem q11EdgeS005G022082P07LogH0_exact : hsum (q11EdgeS005G022082P07LogY ^ 2) 0 6 = q11EdgeS005G022082P07LogH0 := by
  have hBridge1 : q11EdgeS005G022082P07LogY = N3.frac (-305844558629) (1893178696923) := by simp only [q11EdgeS005G022082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-305844558629 : Int) * (-305844558629 : Int) * (3584125578483068289667929 : Int) = (93540894042967818359641 : Int) * 1893178696923 * 1893178696923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) = N3.frac (93540894042967818359641) (3584125578483068289667929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P07LogY ^ 2) = (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) := pow_two q11EdgeS005G022082P07LogY
  have hBridge8 : (q11EdgeS005G022082P07LogY ^ 2) = N3.frac (93540894042967818359641) (3584125578483068289667929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P07LogH0 = N3.frac (229719791086327754248377436749783880361376245451627136116402519031010797747745982199387682284355447619253591779719707353485228) (227707229117600962594078896890532563817918820586668096371240824021245706375621034906373762321482999701117538104403771894599865) := by simp only [q11EdgeS005G022082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P07LogH1 = N3.frac (21515316796120479992982554998529683690529749334238511554494057929207102456937413305232135325401388843) (63532157043999252459206079236753647063980399708649824664332643068874571789144227469429886064959577185) := by simp only [q11EdgeS005G022082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (63532157043999252459206079236753647063980399708649824664332643068874571789144227469429886064959577185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (227707229117600962594078896890532563817918820586668096371240824021245706375621034906373762321482999701117538104403771894599865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (93540894042967818359641 : Int) * (21515316796120479992982554998529683690529749334238511554494057929207102456937413305232135325401388843 : Int) * (227707229117600962594078896890532563817918820586668096371240824021245706375621034906373762321482999701117538104403771894599865 : Int) = (2012561968726791654298539859251316543457424864959039745161695009765091372124947293013919962872447918136053675315935458885363 : Int) * 3584125578483068289667929 * 63532157043999252459206079236753647063980399708649824664332643068874571789144227469429886064959577185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P07LogY ^ 2) * q11EdgeS005G022082P07LogH1) = N3.frac (2012561968726791654298539859251316543457424864959039745161695009765091372124947293013919962872447918136053675315935458885363) (227707229117600962594078896890532563817918820586668096371240824021245706375621034906373762321482999701117538104403771894599865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (227707229117600962594078896890532563817918820586668096371240824021245706375621034906373762321482999701117538104403771894599865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (227707229117600962594078896890532563817918820586668096371240824021245706375621034906373762321482999701117538104403771894599865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 227707229117600962594078896890532563817918820586668096371240824021245706375621034906373762321482999701117538104403771894599865 + (2012561968726791654298539859251316543457424864959039745161695009765091372124947293013919962872447918136053675315935458885363 : Int) * 1) * (227707229117600962594078896890532563817918820586668096371240824021245706375621034906373762321482999701117538104403771894599865 : Int) = (229719791086327754248377436749783880361376245451627136116402519031010797747745982199387682284355447619253591779719707353485228 : Int) * 1 * 227707229117600962594078896890532563817918820586668096371240824021245706375621034906373762321482999701117538104403771894599865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082P07LogY ^ 2) * q11EdgeS005G022082P07LogH1)) = N3.frac (229719791086327754248377436749783880361376245451627136116402519031010797747745982199387682284355447619253591779719707353485228) (227707229117600962594078896890532563817918820586668096371240824021245706375621034906373762321482999701117538104403771894599865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (227707229117600962594078896890532563817918820586668096371240824021245706375621034906373762321482999701117538104403771894599865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (227707229117600962594078896890532563817918820586668096371240824021245706375621034906373762321482999701117538104403771894599865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (229719791086327754248377436749783880361376245451627136116402519031010797747745982199387682284355447619253591779719707353485228 : Int) * 227707229117600962594078896890532563817918820586668096371240824021245706375621034906373762321482999701117538104403771894599865 = (229719791086327754248377436749783880361376245451627136116402519031010797747745982199387682284355447619253591779719707353485228 : Int) * 227707229117600962594078896890532563817918820586668096371240824021245706375621034906373762321482999701117538104403771894599865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082P07LogY ^ 2) * q11EdgeS005G022082P07LogH1)) = q11EdgeS005G022082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P07LogY ^ 2) 0 5 q11EdgeS005G022082P07LogH1 q11EdgeS005G022082P07LogH0 q11EdgeS005G022082P07LogH1_exact hBridge32
theorem q11EdgeS005G022082P07LogP0_exact : (q11EdgeS005G022082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G022082P07LogP0 := by
  have hBridge1 : q11EdgeS005G022082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G022082P07LogP1_exact : (q11EdgeS005G022082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G022082P07LogP1 := by
  have hBridge1 : q11EdgeS005G022082P07LogP1 = N3.frac (93540894042967818359641) (3584125578483068289667929) := by simp only [q11EdgeS005G022082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P07LogY = N3.frac (-305844558629) (1893178696923) := by simp only [q11EdgeS005G022082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-305844558629 : Int) * (-305844558629 : Int) * (3584125578483068289667929 : Int) = (93540894042967818359641 : Int) * 1893178696923 * 1893178696923 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) = N3.frac (93540894042967818359641) (3584125578483068289667929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P07LogY ^ 2) = (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) := pow_two q11EdgeS005G022082P07LogY
  have hBridge10 : (q11EdgeS005G022082P07LogY ^ 2) = N3.frac (93540894042967818359641) (3584125578483068289667929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (93540894042967818359641 : Int) * (3584125578483068289667929 : Int) = (93540894042967818359641 : Int) * 1 * 3584125578483068289667929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P07LogP0 * (q11EdgeS005G022082P07LogY ^ 2)) = N3.frac (93540894042967818359641) (3584125578483068289667929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (93540894042967818359641 : Int) * 3584125578483068289667929 = (93540894042967818359641 : Int) * 3584125578483068289667929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P07LogP0 * (q11EdgeS005G022082P07LogY ^ 2)) = q11EdgeS005G022082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P07LogY ^ 2) 0 q11EdgeS005G022082P07LogP0 q11EdgeS005G022082P07LogP1 q11EdgeS005G022082P07LogP0_exact hBridge19
theorem q11EdgeS005G022082P07LogP2_exact : (q11EdgeS005G022082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G022082P07LogP2 := by
  have hBridge1 : q11EdgeS005G022082P07LogP2 = N3.frac (8749898858357732287027098732695102196017648881) (12845956162336588910072429882858622159853091149041) := by simp only [q11EdgeS005G022082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P07LogP1 = N3.frac (93540894042967818359641) (3584125578483068289667929) := by simp only [q11EdgeS005G022082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P07LogY = N3.frac (-305844558629) (1893178696923) := by simp only [q11EdgeS005G022082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-305844558629 : Int) * (-305844558629 : Int) * (3584125578483068289667929 : Int) = (93540894042967818359641 : Int) * 1893178696923 * 1893178696923 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) = N3.frac (93540894042967818359641) (3584125578483068289667929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P07LogY ^ 2) = (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) := pow_two q11EdgeS005G022082P07LogY
  have hBridge10 : (q11EdgeS005G022082P07LogY ^ 2) = N3.frac (93540894042967818359641) (3584125578483068289667929) := hBridge9.trans hBridge8
  have hInt11 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12845956162336588910072429882858622159853091149041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (93540894042967818359641 : Int) * (93540894042967818359641 : Int) * (12845956162336588910072429882858622159853091149041 : Int) = (8749898858357732287027098732695102196017648881 : Int) * 3584125578483068289667929 * 3584125578483068289667929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P07LogP1 * (q11EdgeS005G022082P07LogY ^ 2)) = N3.frac (8749898858357732287027098732695102196017648881) (12845956162336588910072429882858622159853091149041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12845956162336588910072429882858622159853091149041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12845956162336588910072429882858622159853091149041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8749898858357732287027098732695102196017648881 : Int) * 12845956162336588910072429882858622159853091149041 = (8749898858357732287027098732695102196017648881 : Int) * 12845956162336588910072429882858622159853091149041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P07LogP1 * (q11EdgeS005G022082P07LogY ^ 2)) = q11EdgeS005G022082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P07LogY ^ 2) 1 q11EdgeS005G022082P07LogP1 q11EdgeS005G022082P07LogP2 q11EdgeS005G022082P07LogP1_exact hBridge19
theorem q11EdgeS005G022082P07LogP3_exact : (q11EdgeS005G022082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G022082P07LogP3 := by
  have hBridge1 : q11EdgeS005G022082P07LogP3 = N3.frac (818473361996325714752324612802904225690040732081925524784694919211721) (46041520061502762630350866676203510504667821764528852144034795178936806089) := by simp only [q11EdgeS005G022082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P07LogP2 = N3.frac (8749898858357732287027098732695102196017648881) (12845956162336588910072429882858622159853091149041) := by simp only [q11EdgeS005G022082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P07LogY = N3.frac (-305844558629) (1893178696923) := by simp only [q11EdgeS005G022082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-305844558629 : Int) * (-305844558629 : Int) * (3584125578483068289667929 : Int) = (93540894042967818359641 : Int) * 1893178696923 * 1893178696923 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) = N3.frac (93540894042967818359641) (3584125578483068289667929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P07LogY ^ 2) = (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) := pow_two q11EdgeS005G022082P07LogY
  have hBridge10 : (q11EdgeS005G022082P07LogY ^ 2) = N3.frac (93540894042967818359641) (3584125578483068289667929) := hBridge9.trans hBridge8
  have hInt11 : (12845956162336588910072429882858622159853091149041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (46041520061502762630350866676203510504667821764528852144034795178936806089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8749898858357732287027098732695102196017648881 : Int) * (93540894042967818359641 : Int) * (46041520061502762630350866676203510504667821764528852144034795178936806089 : Int) = (818473361996325714752324612802904225690040732081925524784694919211721 : Int) * 12845956162336588910072429882858622159853091149041 * 3584125578483068289667929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P07LogP2 * (q11EdgeS005G022082P07LogY ^ 2)) = N3.frac (818473361996325714752324612802904225690040732081925524784694919211721) (46041520061502762630350866676203510504667821764528852144034795178936806089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46041520061502762630350866676203510504667821764528852144034795178936806089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (46041520061502762630350866676203510504667821764528852144034795178936806089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (818473361996325714752324612802904225690040732081925524784694919211721 : Int) * 46041520061502762630350866676203510504667821764528852144034795178936806089 = (818473361996325714752324612802904225690040732081925524784694919211721 : Int) * 46041520061502762630350866676203510504667821764528852144034795178936806089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P07LogP2 * (q11EdgeS005G022082P07LogY ^ 2)) = q11EdgeS005G022082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P07LogY ^ 2) 2 q11EdgeS005G022082P07LogP2 q11EdgeS005G022082P07LogP3 q11EdgeS005G022082P07LogP2_exact hBridge19
theorem q11EdgeS005G022082P07LogP4_exact : (q11EdgeS005G022082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G022082P07LogP4 := by
  have hBridge1 : q11EdgeS005G022082P07LogP4 = N3.frac (76560730031489946823584251221705882486500611689287668049854396225501195751880396835000552161) (165018589724673383010924881134425057309039999243246297829435436542531355296478512907610093675219681) := by simp only [q11EdgeS005G022082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P07LogP3 = N3.frac (818473361996325714752324612802904225690040732081925524784694919211721) (46041520061502762630350866676203510504667821764528852144034795178936806089) := by simp only [q11EdgeS005G022082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P07LogY = N3.frac (-305844558629) (1893178696923) := by simp only [q11EdgeS005G022082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-305844558629 : Int) * (-305844558629 : Int) * (3584125578483068289667929 : Int) = (93540894042967818359641 : Int) * 1893178696923 * 1893178696923 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) = N3.frac (93540894042967818359641) (3584125578483068289667929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P07LogY ^ 2) = (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) := pow_two q11EdgeS005G022082P07LogY
  have hBridge10 : (q11EdgeS005G022082P07LogY ^ 2) = N3.frac (93540894042967818359641) (3584125578483068289667929) := hBridge9.trans hBridge8
  have hInt11 : (46041520061502762630350866676203510504667821764528852144034795178936806089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (165018589724673383010924881134425057309039999243246297829435436542531355296478512907610093675219681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (818473361996325714752324612802904225690040732081925524784694919211721 : Int) * (93540894042967818359641 : Int) * (165018589724673383010924881134425057309039999243246297829435436542531355296478512907610093675219681 : Int) = (76560730031489946823584251221705882486500611689287668049854396225501195751880396835000552161 : Int) * 46041520061502762630350866676203510504667821764528852144034795178936806089 * 3584125578483068289667929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P07LogP3 * (q11EdgeS005G022082P07LogY ^ 2)) = N3.frac (76560730031489946823584251221705882486500611689287668049854396225501195751880396835000552161) (165018589724673383010924881134425057309039999243246297829435436542531355296478512907610093675219681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165018589724673383010924881134425057309039999243246297829435436542531355296478512907610093675219681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (165018589724673383010924881134425057309039999243246297829435436542531355296478512907610093675219681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (76560730031489946823584251221705882486500611689287668049854396225501195751880396835000552161 : Int) * 165018589724673383010924881134425057309039999243246297829435436542531355296478512907610093675219681 = (76560730031489946823584251221705882486500611689287668049854396225501195751880396835000552161 : Int) * 165018589724673383010924881134425057309039999243246297829435436542531355296478512907610093675219681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P07LogP3 * (q11EdgeS005G022082P07LogY ^ 2)) = q11EdgeS005G022082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P07LogY ^ 2) 3 q11EdgeS005G022082P07LogP3 q11EdgeS005G022082P07LogP4 q11EdgeS005G022082P07LogP3_exact hBridge19
theorem q11EdgeS005G022082P07LogP5_exact : (q11EdgeS005G022082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G022082P07LogP5 := by
  have hBridge1 : q11EdgeS005G022082P07LogP5 = N3.frac (7161559135727865319365102956799482632587409850797689715840168351721272297334801751805367730009669487289788277734201) (591447348357405097646958173741643022903685248277059990574651490964274562014600090665905876159696103119785813258191615310649) := by simp only [q11EdgeS005G022082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P07LogP4 = N3.frac (76560730031489946823584251221705882486500611689287668049854396225501195751880396835000552161) (165018589724673383010924881134425057309039999243246297829435436542531355296478512907610093675219681) := by simp only [q11EdgeS005G022082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P07LogY = N3.frac (-305844558629) (1893178696923) := by simp only [q11EdgeS005G022082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-305844558629 : Int) * (-305844558629 : Int) * (3584125578483068289667929 : Int) = (93540894042967818359641 : Int) * 1893178696923 * 1893178696923 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) = N3.frac (93540894042967818359641) (3584125578483068289667929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P07LogY ^ 2) = (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) := pow_two q11EdgeS005G022082P07LogY
  have hBridge10 : (q11EdgeS005G022082P07LogY ^ 2) = N3.frac (93540894042967818359641) (3584125578483068289667929) := hBridge9.trans hBridge8
  have hInt11 : (165018589724673383010924881134425057309039999243246297829435436542531355296478512907610093675219681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (591447348357405097646958173741643022903685248277059990574651490964274562014600090665905876159696103119785813258191615310649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (76560730031489946823584251221705882486500611689287668049854396225501195751880396835000552161 : Int) * (93540894042967818359641 : Int) * (591447348357405097646958173741643022903685248277059990574651490964274562014600090665905876159696103119785813258191615310649 : Int) = (7161559135727865319365102956799482632587409850797689715840168351721272297334801751805367730009669487289788277734201 : Int) * 165018589724673383010924881134425057309039999243246297829435436542531355296478512907610093675219681 * 3584125578483068289667929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P07LogP4 * (q11EdgeS005G022082P07LogY ^ 2)) = N3.frac (7161559135727865319365102956799482632587409850797689715840168351721272297334801751805367730009669487289788277734201) (591447348357405097646958173741643022903685248277059990574651490964274562014600090665905876159696103119785813258191615310649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (591447348357405097646958173741643022903685248277059990574651490964274562014600090665905876159696103119785813258191615310649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (591447348357405097646958173741643022903685248277059990574651490964274562014600090665905876159696103119785813258191615310649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7161559135727865319365102956799482632587409850797689715840168351721272297334801751805367730009669487289788277734201 : Int) * 591447348357405097646958173741643022903685248277059990574651490964274562014600090665905876159696103119785813258191615310649 = (7161559135727865319365102956799482632587409850797689715840168351721272297334801751805367730009669487289788277734201 : Int) * 591447348357405097646958173741643022903685248277059990574651490964274562014600090665905876159696103119785813258191615310649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P07LogP4 * (q11EdgeS005G022082P07LogY ^ 2)) = q11EdgeS005G022082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P07LogY ^ 2) 4 q11EdgeS005G022082P07LogP4 q11EdgeS005G022082P07LogP5 q11EdgeS005G022082P07LogP4_exact hBridge19
theorem q11EdgeS005G022082P07LogP6_exact : (q11EdgeS005G022082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G022082P07LogP6 := by
  have hBridge1 : q11EdgeS005G022082P07LogP6 = N3.frac (669898644297568434800789746684363814910506875325521938181146261411938247430724774158353948487294761352771305128405935970297346936023781841) (2119821569573761355183693881344797962644513477963044070183822478994593766887222862903686506033541062088448064431728239777837053986114083332387475921) := by simp only [q11EdgeS005G022082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P07LogP5 = N3.frac (7161559135727865319365102956799482632587409850797689715840168351721272297334801751805367730009669487289788277734201) (591447348357405097646958173741643022903685248277059990574651490964274562014600090665905876159696103119785813258191615310649) := by simp only [q11EdgeS005G022082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P07LogY = N3.frac (-305844558629) (1893178696923) := by simp only [q11EdgeS005G022082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-305844558629 : Int) * (-305844558629 : Int) * (3584125578483068289667929 : Int) = (93540894042967818359641 : Int) * 1893178696923 * 1893178696923 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) = N3.frac (93540894042967818359641) (3584125578483068289667929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P07LogY ^ 2) = (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) := pow_two q11EdgeS005G022082P07LogY
  have hBridge10 : (q11EdgeS005G022082P07LogY ^ 2) = N3.frac (93540894042967818359641) (3584125578483068289667929) := hBridge9.trans hBridge8
  have hInt11 : (591447348357405097646958173741643022903685248277059990574651490964274562014600090665905876159696103119785813258191615310649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2119821569573761355183693881344797962644513477963044070183822478994593766887222862903686506033541062088448064431728239777837053986114083332387475921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7161559135727865319365102956799482632587409850797689715840168351721272297334801751805367730009669487289788277734201 : Int) * (93540894042967818359641 : Int) * (2119821569573761355183693881344797962644513477963044070183822478994593766887222862903686506033541062088448064431728239777837053986114083332387475921 : Int) = (669898644297568434800789746684363814910506875325521938181146261411938247430724774158353948487294761352771305128405935970297346936023781841 : Int) * 591447348357405097646958173741643022903685248277059990574651490964274562014600090665905876159696103119785813258191615310649 * 3584125578483068289667929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P07LogP5 * (q11EdgeS005G022082P07LogY ^ 2)) = N3.frac (669898644297568434800789746684363814910506875325521938181146261411938247430724774158353948487294761352771305128405935970297346936023781841) (2119821569573761355183693881344797962644513477963044070183822478994593766887222862903686506033541062088448064431728239777837053986114083332387475921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2119821569573761355183693881344797962644513477963044070183822478994593766887222862903686506033541062088448064431728239777837053986114083332387475921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2119821569573761355183693881344797962644513477963044070183822478994593766887222862903686506033541062088448064431728239777837053986114083332387475921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (669898644297568434800789746684363814910506875325521938181146261411938247430724774158353948487294761352771305128405935970297346936023781841 : Int) * 2119821569573761355183693881344797962644513477963044070183822478994593766887222862903686506033541062088448064431728239777837053986114083332387475921 = (669898644297568434800789746684363814910506875325521938181146261411938247430724774158353948487294761352771305128405935970297346936023781841 : Int) * 2119821569573761355183693881344797962644513477963044070183822478994593766887222862903686506033541062088448064431728239777837053986114083332387475921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P07LogP5 * (q11EdgeS005G022082P07LogY ^ 2)) = q11EdgeS005G022082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P07LogY ^ 2) 5 q11EdgeS005G022082P07LogP5 q11EdgeS005G022082P07LogP6 q11EdgeS005G022082P07LogP5_exact hBridge19
def q11EdgeS005G022082P07LogPositive : QI := ⟨((403729520611 : Rat) / 1099511627776), ((100932380211 : Rat) / 274877906944)⟩
theorem q11EdgeS005G022082P07LogPositive_exact : logPos q11EdgeS005G022082P07LogArgument q11EdgeS005G022082P07LogK = q11EdgeS005G022082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G022082P07LogArgument q11EdgeS005G022082P07LogK q11EdgeS005G022082P07LogDown q11EdgeS005G022082P07LogUp q11EdgeS005G022082P07LogY q11EdgeS005G022082P07LogH0 q11EdgeS005G022082P07LogP6 q11EdgeS005G022082P07LogPositive
    q11EdgeS005G022082P07LogDown_exact q11EdgeS005G022082P07LogUp_exact q11EdgeS005G022082P07LogY_exact q11EdgeS005G022082P07LogH0_exact q11EdgeS005G022082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P07LogDown = N3.frac (793667069147) (1099511627776) := by simp only [q11EdgeS005G022082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082P07LogUp = N3.frac (198416767287) (274877906944) := by simp only [q11EdgeS005G022082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082P07LogY = N3.frac (-305844558629) (1893178696923) := by simp only [q11EdgeS005G022082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G022082P07LogH0 = N3.frac (229719791086327754248377436749783880361376245451627136116402519031010797747745982199387682284355447619253591779719707353485228) (227707229117600962594078896890532563817918820586668096371240824021245706375621034906373762321482999701117538104403771894599865) := by simp only [q11EdgeS005G022082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082P07LogP6 = N3.frac (669898644297568434800789746684363814910506875325521938181146261411938247430724774158353948487294761352771305128405935970297346936023781841) (2119821569573761355183693881344797962644513477963044070183822478994593766887222862903686506033541062088448064431728239777837053986114083332387475921) := by simp only [q11EdgeS005G022082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (793667069147 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G022082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1893178696923 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-305844558629 : Int) * 1 < (0 : Int) * 1893178696923 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G022082P07LogY) = N3.frac (305844558629) (1893178696923) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-305844558629) (1893178696923))
  have hInt18 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (227707229117600962594078896890532563817918820586668096371240824021245706375621034906373762321482999701117538104403771894599865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (431090475300806793487748751810671715744305890596065333074402688073162703263406904038917376658982100783058899255356932403264703321191715395 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-305844558629 : Int) * (229719791086327754248377436749783880361376245451627136116402519031010797747745982199387682284355447619253591779719707353485228 : Int) * (431090475300806793487748751810671715744305890596065333074402688073162703263406904038917376658982100783058899255356932403264703321191715395 : Int) = (-70258548113144000434527776782140015200264058809158070215400433600343270200892557205379816362317974348862343620291316488859735242531432412 : Int) * 1893178696923 * 227707229117600962594078896890532563817918820586668096371240824021245706375621034906373762321482999701117538104403771894599865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogH0) = N3.frac (-70258548113144000434527776782140015200264058809158070215400433600343270200892557205379816362317974348862343620291316488859735242531432412) (431090475300806793487748751810671715744305890596065333074402688073162703263406904038917376658982100783058899255356932403264703321191715395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (431090475300806793487748751810671715744305890596065333074402688073162703263406904038917376658982100783058899255356932403264703321191715395 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (431090475300806793487748751810671715744305890596065333074402688073162703263406904038917376658982100783058899255356932403264703321191715395 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-70258548113144000434527776782140015200264058809158070215400433600343270200892557205379816362317974348862343620291316488859735242531432412 : Int) * (431090475300806793487748751810671715744305890596065333074402688073162703263406904038917376658982100783058899255356932403264703321191715395 : Int) = (-140517096226288000869055553564280030400528117618316140430800867200686540401785114410759632724635948697724687240582632977719470485062864824 : Int) * 1 * 431090475300806793487748751810671715744305890596065333074402688073162703263406904038917376658982100783058899255356932403264703321191715395 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogH0)) = N3.frac (-140517096226288000869055553564280030400528117618316140430800867200686540401785114410759632724635948697724687240582632977719470485062864824) (431090475300806793487748751810671715744305890596065333074402688073162703263406904038917376658982100783058899255356932403264703321191715395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2119821569573761355183693881344797962644513477963044070183822478994593766887222862903686506033541062088448064431728239777837053986114083332387475921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4013201036794922106938440153582072785784045257285386449141031197858140566757290605490294695545478045256021543592220813479466048880856663219627955146643819291083 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (305844558629 : Int) * (669898644297568434800789746684363814910506875325521938181146261411938247430724774158353948487294761352771305128405935970297346936023781841 : Int) * (4013201036794922106938440153582072785784045257285386449141031197858140566757290605490294695545478045256021543592220813479466048880856663219627955146643819291083 : Int) = (204884855191355285679569903615307967146962624418604187882069301370827707636853811806037468328256068500162226782973597657179226927537879057408030055989 : Int) * 1893178696923 * 2119821569573761355183693881344797962644513477963044070183822478994593766887222862903686506033541062088448064431728239777837053986114083332387475921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G022082P07LogY) * q11EdgeS005G022082P07LogP6) = N3.frac (204884855191355285679569903615307967146962624418604187882069301370827707636853811806037468328256068500162226782973597657179226927537879057408030055989) (4013201036794922106938440153582072785784045257285386449141031197858140566757290605490294695545478045256021543592220813479466048880856663219627955146643819291083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1893178696923 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-305844558629 : Int) * (-305844558629 : Int) * (3584125578483068289667929 : Int) = (93540894042967818359641 : Int) * 1893178696923 * 1893178696923 := by decide +kernel
  have hBridge37 : (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) = N3.frac (93540894042967818359641) (3584125578483068289667929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G022082P07LogY ^ 2) = (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogY) := pow_two q11EdgeS005G022082P07LogY
  have hBridge39 : (q11EdgeS005G022082P07LogY ^ 2) = N3.frac (93540894042967818359641) (3584125578483068289667929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3584125578483068289667929 - (93540894042967818359641 : Int) * 1) * (3584125578483068289667929 : Int) = (3490584684440100471308288 : Int) * 1 * 3584125578483068289667929 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G022082P07LogY ^ 2)) = N3.frac (3490584684440100471308288) (3584125578483068289667929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4013201036794922106938440153582072785784045257285386449141031197858140566757290605490294695545478045256021543592220813479466048880856663219627955146643819291083 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3584125578483068289667929 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3908461845955843136488014783516729978912637958569508525235459879661058425763094547960157230917274128450758414444898383037119174462813429172840044841872734027776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3490584684440100471308288 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (204884855191355285679569903615307967146962624418604187882069301370827707636853811806037468328256068500162226782973597657179226927537879057408030055989 : Int) * 3584125578483068289667929 * (3908461845955843136488014783516729978912637958569508525235459879661058425763094547960157230917274128450758414444898383037119174462813429172840044841872734027776 : Int) = (204884855191355285679569903615307967146962624418604187882069301370827707636853811806037468328256068500162226782973597657179226927537879057408030055989 : Int) * 4013201036794922106938440153582072785784045257285386449141031197858140566757290605490294695545478045256021543592220813479466048880856663219627955146643819291083 * (3490584684440100471308288 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G022082P07LogY) * q11EdgeS005G022082P07LogP6) / ((1 : Rat) - (q11EdgeS005G022082P07LogY ^ 2))) = N3.frac (204884855191355285679569903615307967146962624418604187882069301370827707636853811806037468328256068500162226782973597657179226927537879057408030055989) (3908461845955843136488014783516729978912637958569508525235459879661058425763094547960157230917274128450758414444898383037119174462813429172840044841872734027776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3908461845955843136488014783516729978912637958569508525235459879661058425763094547960157230917274128450758414444898383037119174462813429172840044841872734027776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1954230922977921568244007391758364989456318979284754262617729939830529212881547273980078615458637064225379207222449191518559587231406714586420022420936367013888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (204884855191355285679569903615307967146962624418604187882069301370827707636853811806037468328256068500162226782973597657179226927537879057408030055989 : Int) * (1954230922977921568244007391758364989456318979284754262617729939830529212881547273980078615458637064225379207222449191518559587231406714586420022420936367013888 : Int) = (204884855191355285679569903615307967146962624418604187882069301370827707636853811806037468328256068500162226782973597657179226927537879057408030055989 : Int) * 1 * 3908461845955843136488014783516729978912637958569508525235459879661058425763094547960157230917274128450758414444898383037119174462813429172840044841872734027776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G022082P07LogY) * q11EdgeS005G022082P07LogP6) / ((1 : Rat) - (q11EdgeS005G022082P07LogY ^ 2)))) = N3.frac (204884855191355285679569903615307967146962624418604187882069301370827707636853811806037468328256068500162226782973597657179226927537879057408030055989) (1954230922977921568244007391758364989456318979284754262617729939830529212881547273980078615458637064225379207222449191518559587231406714586420022420936367013888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G022082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G022082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G022082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G022082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((198416767287 : Int) * 1099511627776 - (793667069147 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G022082P07LogUp - q11EdgeS005G022082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (793667069147 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (793667069147 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (793667069147 : Int) = (1 : Int) * 1099511627776 * (793667069147 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082P07LogUp - q11EdgeS005G022082P07LogDown) / q11EdgeS005G022082P07LogDown) = N3.frac (1) (793667069147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (431090475300806793487748751810671715744305890596065333074402688073162703263406904038917376658982100783058899255356932403264703321191715395 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1954230922977921568244007391758364989456318979284754262617729939830529212881547273980078615458637064225379207222449191518559587231406714586420022420936367013888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (752378905346499803773942845826970520940682807024630391107826026834753746959395700482330266951575269726770994780642938734645441084091585115771708632060501300346880 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-140517096226288000869055553564280030400528117618316140430800867200686540401785114410759632724635948697724687240582632977719470485062864824 : Int) * 1954230922977921568244007391758364989456318979284754262617729939830529212881547273980078615458637064225379207222449191518559587231406714586420022420936367013888 - (204884855191355285679569903615307967146962624418604187882069301370827707636853811806037468328256068500162226782973597657179226927537879057408030055989 : Int) * 431090475300806793487748751810671715744305890596065333074402688073162703263406904038917376658982100783058899255356932403264703321191715395) * (752378905346499803773942845826970520940682807024630391107826026834753746959395700482330266951575269726770994780642938734645441084091585115771708632060501300346880 : Int) = (-245243412073619036389954490557707971523824868112698801842377118764320402565158498601757052072539006897104135827302957683171411293858850843901433940377487858986421 : Int) * 431090475300806793487748751810671715744305890596065333074402688073162703263406904038917376658982100783058899255356932403264703321191715395 * 1954230922977921568244007391758364989456318979284754262617729939830529212881547273980078615458637064225379207222449191518559587231406714586420022420936367013888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P07LogY) * q11EdgeS005G022082P07LogP6) / ((1 : Rat) - (q11EdgeS005G022082P07LogY ^ 2))))) = N3.frac (-245243412073619036389954490557707971523824868112698801842377118764320402565158498601757052072539006897104135827302957683171411293858850843901433940377487858986421) (752378905346499803773942845826970520940682807024630391107826026834753746959395700482330266951575269726770994780642938734645441084091585115771708632060501300346880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G022082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (752378905346499803773942845826970520940682807024630391107826026834753746959395700482330266951575269726770994780642938734645441084091585115771708632060501300346880 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (71752443823480587365526470740029384702747612669432677374632456477618574806155748413308169074208762142827128866256994126762909038933905135705157149511385088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-245243412073619036389954490557707971523824868112698801842377118764320402565158498601757052072539006897104135827302957683171411293858850843901433940377487858986421 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 752378905346499803773942845826970520940682807024630391107826026834753746959395700482330266951575269726770994780642938734645441084091585115771708632060501300346880) * (71752443823480587365526470740029384702747612669432677374632456477618574806155748413308169074208762142827128866256994126762909038933905135705157149511385088000000000000000000000 : Int) = (26346769798286940042455381272369539655494394535329461725136597934315381349599088445842147897292181524384553286878245507088551222362765331883030506680840240807460699146772820571 : Int) * 752378905346499803773942845826970520940682807024630391107826026834753746959395700482330266951575269726770994780642938734645441084091585115771708632060501300346880 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P07LogY) * q11EdgeS005G022082P07LogP6) / ((1 : Rat) - (q11EdgeS005G022082P07LogY ^ 2))))) + ((q11EdgeS005G022082P07LogK : Rat) * L2.lo)) = N3.frac (26346769798286940042455381272369539655494394535329461725136597934315381349599088445842147897292181524384553286878245507088551222362765331883030506680840240807460699146772820571) (71752443823480587365526470740029384702747612669432677374632456477618574806155748413308169074208762142827128866256994126762909038933905135705157149511385088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (431090475300806793487748751810671715744305890596065333074402688073162703263406904038917376658982100783058899255356932403264703321191715395 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1954230922977921568244007391758364989456318979284754262617729939830529212881547273980078615458637064225379207222449191518559587231406714586420022420936367013888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (250792968448833267924647615275656840313560935674876797035942008944917915653131900160776755650525089908923664926880979578215147028030528371923902877353500433448960 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-140517096226288000869055553564280030400528117618316140430800867200686540401785114410759632724635948697724687240582632977719470485062864824 : Int) * 1954230922977921568244007391758364989456318979284754262617729939830529212881547273980078615458637064225379207222449191518559587231406714586420022420936367013888 + (204884855191355285679569903615307967146962624418604187882069301370827707636853811806037468328256068500162226782973597657179226927537879057408030055989 : Int) * 431090475300806793487748751810671715744305890596065333074402688073162703263406904038917376658982100783058899255356932403264703321191715395) * (250792968448833267924647615275656840313560935674876797035942008944917915653131900160776755650525089908923664926880979578215147028030528371923902877353500433448960 : Int) = (-81747803971952565964203640194813048580012577803179193680017298031709013503207054573793205660630052094782321027392681020093913699276948703232422355391101571958297 : Int) * 431090475300806793487748751810671715744305890596065333074402688073162703263406904038917376658982100783058899255356932403264703321191715395 * 1954230922977921568244007391758364989456318979284754262617729939830529212881547273980078615458637064225379207222449191518559587231406714586420022420936367013888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P07LogY) * q11EdgeS005G022082P07LogP6) / ((1 : Rat) - (q11EdgeS005G022082P07LogY ^ 2))))) = N3.frac (-81747803971952565964203640194813048580012577803179193680017298031709013503207054573793205660630052094782321027392681020093913699276948703232422355391101571958297) (250792968448833267924647615275656840313560935674876797035942008944917915653131900160776755650525089908923664926880979578215147028030528371923902877353500433448960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (250792968448833267924647615275656840313560935674876797035942008944917915653131900160776755650525089908923664926880979578215147028030528371923902877353500433448960 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (793667069147 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (250792968448833267924647615275656840313560935674876797035942008944917915653131900160776755650525089908923664926880979578215147028030528371923902877353500433448960 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-81747803971952565964203640194813048580012577803179193680017298031709013503207054573793205660630052094782321027392681020093913699276948703232422355391101571958297 : Int) * 793667069147 + (1 : Int) * 250792968448833267924647615275656840313560935674876797035942008944917915653131900160776755650525089908923664926880979578215147028030528371923902877353500433448960) * (250792968448833267924647615275656840313560935674876797035942008944917915653131900160776755650525089908923664926880979578215147028030528371923902877353500433448960 : Int) = (-81747803971636573304059160460977186109067868546148537321902267921529360096485565837229444999059874312340261615337194903717420169253882320828896211157686792750617 : Int) * 250792968448833267924647615275656840313560935674876797035942008944917915653131900160776755650525089908923664926880979578215147028030528371923902877353500433448960 * 793667069147 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P07LogY) * q11EdgeS005G022082P07LogP6) / ((1 : Rat) - (q11EdgeS005G022082P07LogY ^ 2))))) + ((q11EdgeS005G022082P07LogUp - q11EdgeS005G022082P07LogDown) / q11EdgeS005G022082P07LogDown)) = N3.frac (-81747803971636573304059160460977186109067868546148537321902267921529360096485565837229444999059874312340261615337194903717420169253882320828896211157686792750617) (250792968448833267924647615275656840313560935674876797035942008944917915653131900160776755650525089908923664926880979578215147028030528371923902877353500433448960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G022082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (250792968448833267924647615275656840313560935674876797035942008944917915653131900160776755650525089908923664926880979578215147028030528371923902877353500433448960 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (23917481274493529121842156913343128234249204223144225791544152159206191602051916137769389691402920714275709622085664708920969679644635045235052383170461696000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-81747803971636573304059160460977186109067868546148537321902267921529360096485565837229444999059874312340261615337194903717420169253882320828896211157686792750617 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 250792968448833267924647615275656840313560935674876797035942008944917915653131900160776755650525089908923664926880979578215147028030528371923902877353500433448960) * (23917481274493529121842156913343128234249204223144225791544152159206191602051916137769389691402920714275709622085664708920969679644635045235052383170461696000000000000000000000 : Int) = (8782256604474213310817283846876924423802442797433739248167016695737323945591664784074695318788822333071907511445979431475155151566837216269022519229959056514090881643846037303 : Int) * 250792968448833267924647615275656840313560935674876797035942008944917915653131900160776755650525089908923664926880979578215147028030528371923902877353500433448960 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P07LogY) * q11EdgeS005G022082P07LogP6) / ((1 : Rat) - (q11EdgeS005G022082P07LogY ^ 2))))) + ((q11EdgeS005G022082P07LogUp - q11EdgeS005G022082P07LogDown) / q11EdgeS005G022082P07LogDown)) + ((q11EdgeS005G022082P07LogK : Rat) * L2.hi)) = N3.frac (8782256604474213310817283846876924423802442797433739248167016695737323945591664784074695318788822333071907511445979431475155151566837216269022519229959056514090881643846037303) (23917481274493529121842156913343128234249204223144225791544152159206191602051916137769389691402920714275709622085664708920969679644635045235052383170461696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (71752443823480587365526470740029384702747612669432677374632456477618574806155748413308169074208762142827128866256994126762909038933905135705157149511385088000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (403729520611 : Int) * 71752443823480587365526470740029384702747612669432677374632456477618574806155748413308169074208762142827128866256994126762909038933905135705157149511385088000000000000000000000 ≤ (26346769798286940042455381272369539655494394535329461725136597934315381349599088445842147897292181524384553286878245507088551222362765331883030506680840240807460699146772820571 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (26346769798286940042455381272369539655494394535329461725136597934315381349599088445842147897292181524384553286878245507088551222362765331883030506680840240807460699146772820571 : Int) * 1099511627776 < ((403729520611 : Int)+1) * 71752443823480587365526470740029384702747612669432677374632456477618574806155748413308169074208762142827128866256994126762909038933905135705157149511385088000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P07LogY) * q11EdgeS005G022082P07LogP6) / ((1 : Rat) - (q11EdgeS005G022082P07LogY ^ 2))))) + ((q11EdgeS005G022082P07LogK : Rat) * L2.lo))) = N3.frac (403729520611) 1099511627776 := root129_rdn_cert (403729520611 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23917481274493529121842156913343128234249204223144225791544152159206191602051916137769389691402920714275709622085664708920969679644635045235052383170461696000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((403729520844 : Int)-1) * 23917481274493529121842156913343128234249204223144225791544152159206191602051916137769389691402920714275709622085664708920969679644635045235052383170461696000000000000000000000 < (8782256604474213310817283846876924423802442797433739248167016695737323945591664784074695318788822333071907511445979431475155151566837216269022519229959056514090881643846037303 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (8782256604474213310817283846876924423802442797433739248167016695737323945591664784074695318788822333071907511445979431475155151566837216269022519229959056514090881643846037303 : Int) * 1099511627776 ≤ (403729520844 : Int) * 23917481274493529121842156913343128234249204223144225791544152159206191602051916137769389691402920714275709622085664708920969679644635045235052383170461696000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P07LogY) * q11EdgeS005G022082P07LogP6) / ((1 : Rat) - (q11EdgeS005G022082P07LogY ^ 2))))) + ((q11EdgeS005G022082P07LogUp - q11EdgeS005G022082P07LogDown) / q11EdgeS005G022082P07LogDown)) + ((q11EdgeS005G022082P07LogK : Rat) * L2.hi))) = N3.frac (403729520844) 1099511627776 := root129_rup_cert (403729520844 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G022082P07LogPositive.lo = N3.frac (403729520611) (1099511627776) := by simp only [q11EdgeS005G022082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G022082P07LogPositive.hi = N3.frac (100932380211) (274877906944) := by simp only [q11EdgeS005G022082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (403729520611 : Int) * 1099511627776 = (403729520611 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P07LogY) * q11EdgeS005G022082P07LogP6) / ((1 : Rat) - (q11EdgeS005G022082P07LogY ^ 2))))) + ((q11EdgeS005G022082P07LogK : Rat) * L2.lo))) = q11EdgeS005G022082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (403729520844 : Int) * 274877906944 = (100932380211 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G022082P07LogY * q11EdgeS005G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P07LogY) * q11EdgeS005G022082P07LogP6) / ((1 : Rat) - (q11EdgeS005G022082P07LogY ^ 2))))) + ((q11EdgeS005G022082P07LogUp - q11EdgeS005G022082P07LogDown) / q11EdgeS005G022082P07LogDown)) + ((q11EdgeS005G022082P07LogK : Rat) * L2.hi))) = q11EdgeS005G022082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G022082P07LogValue : QI := ⟨((403729520611 : Rat) / 1099511627776), ((100932380211 : Rat) / 274877906944)⟩
theorem q11EdgeS005G022082P07LogValue_exact : logI q11EdgeS005G022082P07LogArgument = q11EdgeS005G022082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G022082P07LogArgument q11EdgeS005G022082P07LogK q11EdgeS005G022082P07LogPositive q11EdgeS005G022082P07LogValue q11EdgeS005G022082P07LogK_exact q11EdgeS005G022082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P07LogArgument = N3.frac (73252491179998115270648240003655129275449) (50740397924349026188867151508158344140625) := by simp only [q11EdgeS005G022082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (50740397924349026188867151508158344140625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 50740397924349026188867151508158344140625 < (73252491179998115270648240003655129275449 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G022082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P07LogPositive.lo = N3.frac (403729520611) (1099511627776) := by simp only [q11EdgeS005G022082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G022082P07LogPositive.hi = N3.frac (100932380211) (274877906944) := by simp only [q11EdgeS005G022082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G022082P07LogValue.lo = N3.frac (403729520611) (1099511627776) := by simp only [q11EdgeS005G022082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G022082P07LogValue.hi = N3.frac (100932380211) (274877906944) := by simp only [q11EdgeS005G022082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (403729520611 : Int) * 1099511627776 = (403729520611 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082P07LogPositive.lo = q11EdgeS005G022082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (100932380211 : Int) * 274877906944 = (100932380211 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G022082P07LogPositive.hi = q11EdgeS005G022082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G022082P07AtanMagnitude : Rat := ((187379638432554423893 : Rat) / 195298136910937500000)
def q11EdgeS005G022082P07AtanReduced : Rat := ((187379638432554423893 : Rat) / 195298136910937500000)
def q11EdgeS005G022082P07AtanRatio : Rat := ((163624142997405195572 : Rat) / 1343331462941413271679)
def q11EdgeS005G022082P07AtanDown : Rat := ((133925730747 : Rat) / 1099511627776)
def q11EdgeS005G022082P07AtanUp : Rat := ((33481432687 : Rat) / 274877906944)
def q11EdgeS005G022082P07AtanIndex : Nat := 3
theorem q11EdgeS005G022082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G022082P07AtanArgument = q11EdgeS005G022082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G022082P07AtanArgument = N3.frac (-187379638432554423893) (195298136910937500000) := by simp only [q11EdgeS005G022082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (195298136910937500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-187379638432554423893 : Int) * 1 < (0 : Int) * 195298136910937500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G022082P07AtanArgument) = N3.frac (187379638432554423893) (195298136910937500000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-187379638432554423893) (195298136910937500000))
  have hBridge8 : q11EdgeS005G022082P07AtanMagnitude = N3.frac (187379638432554423893) (195298136910937500000) := by simp only [q11EdgeS005G022082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (195298136910937500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (195298136910937500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (187379638432554423893 : Int) * 195298136910937500000 = (187379638432554423893 : Int) * 195298136910937500000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G022082P07AtanArgument) = q11EdgeS005G022082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G022082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G022082P07AtanMagnitude = q11EdgeS005G022082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G022082P07AtanMagnitude = N3.frac (187379638432554423893) (195298136910937500000) := by simp only [q11EdgeS005G022082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (195298136910937500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (187379638432554423893 : Int) * 1 ≤ (1 : Int) * 195298136910937500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G022082P07AtanReduced = N3.frac (187379638432554423893) (195298136910937500000) := by simp only [q11EdgeS005G022082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (195298136910937500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (195298136910937500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (187379638432554423893 : Int) * 195298136910937500000 = (187379638432554423893 : Int) * 195298136910937500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082P07AtanMagnitude = q11EdgeS005G022082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G022082P07AtanIndex_exact : atIdx q11EdgeS005G022082P07AtanReduced = q11EdgeS005G022082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G022082P07AtanReduced = N3.frac (187379638432554423893) (195298136910937500000) := by simp only [q11EdgeS005G022082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (195298136910937500000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 195298136910937500000 ≤ (187379638432554423893 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (195298136910937500000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 195298136910937500000 ≤ (187379638432554423893 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (195298136910937500000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 195298136910937500000 ≤ (187379638432554423893 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G022082P07AtanIndex]
theorem q11EdgeS005G022082P07AtanRatio_exact : (q11EdgeS005G022082P07AtanReduced - (q11EdgeS005G022082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G022082P07AtanReduced * ((q11EdgeS005G022082P07AtanIndex : Rat) / 4)) = q11EdgeS005G022082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G022082P07AtanReduced = N3.frac (187379638432554423893) (195298136910937500000) := by simp only [q11EdgeS005G022082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G022082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G022082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G022082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G022082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (195298136910937500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (195298136910937500000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((187379638432554423893 : Int) * 4 - (3 : Int) * 195298136910937500000) * (195298136910937500000 : Int) = (40906035749351298893 : Int) * 195298136910937500000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G022082P07AtanReduced - ((q11EdgeS005G022082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (40906035749351298893) (195298136910937500000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (195298136910937500000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (260397515881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (187379638432554423893 : Int) * (3 : Int) * (260397515881250000000 : Int) = (187379638432554423893 : Int) * 195298136910937500000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P07AtanReduced * ((q11EdgeS005G022082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (187379638432554423893) (260397515881250000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (260397515881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (260397515881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 260397515881250000000 + (187379638432554423893 : Int) * 1) * (260397515881250000000 : Int) = (447777154313804423893 : Int) * 1 * 260397515881250000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G022082P07AtanReduced * ((q11EdgeS005G022082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (447777154313804423893) (260397515881250000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (195298136910937500000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (260397515881250000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1343331462941413271679 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (447777154313804423893 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (40906035749351298893 : Int) * 260397515881250000000 * (1343331462941413271679 : Int) = (163624142997405195572 : Int) * 195298136910937500000 * (447777154313804423893 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G022082P07AtanReduced - ((q11EdgeS005G022082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082P07AtanReduced * ((q11EdgeS005G022082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (163624142997405195572) (1343331462941413271679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G022082P07AtanRatio = N3.frac (163624142997405195572) (1343331462941413271679) := by simp only [q11EdgeS005G022082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1343331462941413271679 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1343331462941413271679 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (163624142997405195572 : Int) * 1343331462941413271679 = (163624142997405195572 : Int) * 1343331462941413271679 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G022082P07AtanReduced - ((q11EdgeS005G022082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082P07AtanReduced * ((q11EdgeS005G022082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G022082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G022082P07AtanDown_exact : rdn q11EdgeS005G022082P07AtanRatio = q11EdgeS005G022082P07AtanDown := by
  have hBridge1 : q11EdgeS005G022082P07AtanRatio = N3.frac (163624142997405195572) (1343331462941413271679) := by simp only [q11EdgeS005G022082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1343331462941413271679 : Nat) := by decide +kernel
  have hInt3 : (133925730747 : Int) * 1343331462941413271679 ≤ (163624142997405195572 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (163624142997405195572 : Int) * 1099511627776 < ((133925730747 : Int)+1) * 1343331462941413271679 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G022082P07AtanRatio) = N3.frac (133925730747) 1099511627776 := root129_rdn_cert (133925730747 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082P07AtanDown = N3.frac (133925730747) (1099511627776) := by simp only [q11EdgeS005G022082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (133925730747 : Int) * 1099511627776 = (133925730747 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G022082P07AtanRatio) = q11EdgeS005G022082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G022082P07AtanUp_exact : rup q11EdgeS005G022082P07AtanRatio = q11EdgeS005G022082P07AtanUp := by
  have hBridge1 : q11EdgeS005G022082P07AtanRatio = N3.frac (163624142997405195572) (1343331462941413271679) := by simp only [q11EdgeS005G022082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1343331462941413271679 : Nat) := by decide +kernel
  have hInt3 : ((133925730748 : Int)-1) * 1343331462941413271679 < (163624142997405195572 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (163624142997405195572 : Int) * 1099511627776 ≤ (133925730748 : Int) * 1343331462941413271679 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G022082P07AtanRatio) = N3.frac (133925730748) 1099511627776 := root129_rup_cert (133925730748 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082P07AtanUp = N3.frac (33481432687) (274877906944) := by simp only [q11EdgeS005G022082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (133925730748 : Int) * 274877906944 = (33481432687 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G022082P07AtanRatio) = q11EdgeS005G022082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G022082P07AtanH0 : Rat := ((989292897170856000467892590267951393700788402045095824157102234300165499034210203675415705023335075077731809854348272442997 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G022082P07AtanH1 : Rat := ((815111232231335327316442134043755398504070662880784710801057576585502944355431073190923065978286921 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G022082P07AtanH2 : Rat := ((134621908711583480009995363274674355961395717899189790544560196456128453957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G022082P07AtanH3 : Rat := ((15893256266261489798043436939466265413989706441751 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G022082P07AtanH4 : Rat := ((13136759103555859451165855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G022082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082P07AtanP1 : Rat := ((17936101356117941178009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G022082P07AtanP2 : Rat := ((321703731856935848581644834681878150625204081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G022082P07AtanP3 : Rat := ((5770110741227389588855349071086891769672725932850168745159174254729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G022082P07AtanP4 : Rat := ((103493291090679281167071451452420521911197111177723764571796836118783612640340442899054561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G022082P07AtanP5 : Rat := ((1856266158680641494569078581805501627858622147746707154109328473819416430058657416910339577340404009996704349049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G022082P07AtanP6 : Rat := ((33294177966027695299143353165885498179459072016598159559568091698228247635681952544283046436275057724173468842639864933578532578863441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G022082P07AtanH6_exact : hsum (-q11EdgeS005G022082P07AtanDown ^ 2) 6 0 = q11EdgeS005G022082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G022082P07AtanDown = N3.frac (133925730747) (1099511627776) := by simp only [q11EdgeS005G022082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133925730747 : Int) * (133925730747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17936101356117941178009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P07AtanDown ^ 2) = (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) := pow_two q11EdgeS005G022082P07AtanDown
  have hBridge8 : (q11EdgeS005G022082P07AtanDown ^ 2) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P07AtanDown ^ 2)) = N3.frac (-17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G022082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G022082P07AtanH5_exact : hsum (-q11EdgeS005G022082P07AtanDown ^ 2) 5 1 = q11EdgeS005G022082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G022082P07AtanDown = N3.frac (133925730747) (1099511627776) := by simp only [q11EdgeS005G022082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133925730747 : Int) * (133925730747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17936101356117941178009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P07AtanDown ^ 2) = (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) := pow_two q11EdgeS005G022082P07AtanDown
  have hBridge8 : (q11EdgeS005G022082P07AtanDown ^ 2) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P07AtanDown ^ 2)) = N3.frac (-17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-17936101356117941178009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P07AtanDown ^ 2)) * q11EdgeS005G022082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082P07AtanDown ^ 2)) * q11EdgeS005G022082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082P07AtanDown ^ 2)) * q11EdgeS005G022082P07AtanH6)) = q11EdgeS005G022082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P07AtanDown ^ 2) 5 0 q11EdgeS005G022082P07AtanH6 q11EdgeS005G022082P07AtanH5 q11EdgeS005G022082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_73d5b4ac061aef7f : q11EdgeS005G022082P07AtanH4 = N3.frac (13136759103555859451165855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G022082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P07AtanH4_exact : hsum (-q11EdgeS005G022082P07AtanDown ^ 2) 4 2 = q11EdgeS005G022082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G022082P07AtanDown = N3.frac (133925730747) (1099511627776) := by simp only [q11EdgeS005G022082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133925730747 : Int) * (133925730747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17936101356117941178009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P07AtanDown ^ 2) = (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) := pow_two q11EdgeS005G022082P07AtanDown
  have hBridge8 : (q11EdgeS005G022082P07AtanDown ^ 2) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P07AtanDown ^ 2)) = N3.frac (-17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P07AtanH4 = N3.frac (13136759103555859451165855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_73d5b4ac061aef7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17936101356117941178009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17936101356117941178009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P07AtanDown ^ 2)) * q11EdgeS005G022082P07AtanH5) = N3.frac (-17936101356117941178009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17936101356117941178009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13136759103555859451165855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082P07AtanDown ^ 2)) * q11EdgeS005G022082P07AtanH5)) = N3.frac (13136759103555859451165855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13136759103555859451165855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13136759103555859451165855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082P07AtanDown ^ 2)) * q11EdgeS005G022082P07AtanH5)) = q11EdgeS005G022082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P07AtanDown ^ 2) 4 1 q11EdgeS005G022082P07AtanH5 q11EdgeS005G022082P07AtanH4 q11EdgeS005G022082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9c8126b68b2866eb : q11EdgeS005G022082P07AtanH3 = N3.frac (15893256266261489798043436939466265413989706441751) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G022082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P07AtanH3_exact : hsum (-q11EdgeS005G022082P07AtanDown ^ 2) 3 3 = q11EdgeS005G022082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G022082P07AtanDown = N3.frac (133925730747) (1099511627776) := by simp only [q11EdgeS005G022082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133925730747 : Int) * (133925730747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17936101356117941178009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P07AtanDown ^ 2) = (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) := pow_two q11EdgeS005G022082P07AtanDown
  have hBridge8 : (q11EdgeS005G022082P07AtanDown ^ 2) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P07AtanDown ^ 2)) = N3.frac (-17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P07AtanH3 = N3.frac (15893256266261489798043436939466265413989706441751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9c8126b68b2866eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P07AtanH4 = N3.frac (13136759103555859451165855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_73d5b4ac061aef7f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17936101356117941178009 : Int) * (13136759103555859451165855 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-26180249196920328885299460058978257460793075855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P07AtanDown ^ 2)) * q11EdgeS005G022082P07AtanH4) = N3.frac (-26180249196920328885299460058978257460793075855) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-26180249196920328885299460058978257460793075855 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15893256266261489798043436939466265413989706441751 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082P07AtanDown ^ 2)) * q11EdgeS005G022082P07AtanH4)) = N3.frac (15893256266261489798043436939466265413989706441751) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15893256266261489798043436939466265413989706441751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15893256266261489798043436939466265413989706441751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082P07AtanDown ^ 2)) * q11EdgeS005G022082P07AtanH4)) = q11EdgeS005G022082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P07AtanDown ^ 2) 3 2 q11EdgeS005G022082P07AtanH4 q11EdgeS005G022082P07AtanH3 q11EdgeS005G022082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e2204c3b8982de06 : q11EdgeS005G022082P07AtanH2 = N3.frac (134621908711583480009995363274674355961395717899189790544560196456128453957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G022082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P07AtanH2_exact : hsum (-q11EdgeS005G022082P07AtanDown ^ 2) 2 4 = q11EdgeS005G022082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G022082P07AtanDown = N3.frac (133925730747) (1099511627776) := by simp only [q11EdgeS005G022082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133925730747 : Int) * (133925730747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17936101356117941178009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P07AtanDown ^ 2) = (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) := pow_two q11EdgeS005G022082P07AtanDown
  have hBridge8 : (q11EdgeS005G022082P07AtanDown ^ 2) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P07AtanDown ^ 2)) = N3.frac (-17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P07AtanH2 = N3.frac (134621908711583480009995363274674355961395717899189790544560196456128453957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e2204c3b8982de06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P07AtanH3 = N3.frac (15893256266261489798043436939466265413989706441751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9c8126b68b2866eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-17936101356117941178009 : Int) * (15893256266261489798043436939466265413989706441751 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-285063055270422673583708856506073951464108432046573846160696208680653759 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P07AtanDown ^ 2)) * q11EdgeS005G022082P07AtanH3) = N3.frac (-285063055270422673583708856506073951464108432046573846160696208680653759) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-285063055270422673583708856506073951464108432046573846160696208680653759 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134621908711583480009995363274674355961395717899189790544560196456128453957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082P07AtanDown ^ 2)) * q11EdgeS005G022082P07AtanH3)) = N3.frac (134621908711583480009995363274674355961395717899189790544560196456128453957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134621908711583480009995363274674355961395717899189790544560196456128453957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134621908711583480009995363274674355961395717899189790544560196456128453957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082P07AtanDown ^ 2)) * q11EdgeS005G022082P07AtanH3)) = q11EdgeS005G022082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P07AtanDown ^ 2) 2 3 q11EdgeS005G022082P07AtanH3 q11EdgeS005G022082P07AtanH2 q11EdgeS005G022082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e9aaed35d3c33cad : q11EdgeS005G022082P07AtanH1 = N3.frac (815111232231335327316442134043755398504070662880784710801057576585502944355431073190923065978286921) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G022082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P07AtanH1_exact : hsum (-q11EdgeS005G022082P07AtanDown ^ 2) 1 5 = q11EdgeS005G022082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G022082P07AtanDown = N3.frac (133925730747) (1099511627776) := by simp only [q11EdgeS005G022082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133925730747 : Int) * (133925730747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17936101356117941178009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P07AtanDown ^ 2) = (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) := pow_two q11EdgeS005G022082P07AtanDown
  have hBridge8 : (q11EdgeS005G022082P07AtanDown ^ 2) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P07AtanDown ^ 2)) = N3.frac (-17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P07AtanH1 = N3.frac (815111232231335327316442134043755398504070662880784710801057576585502944355431073190923065978286921) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e9aaed35d3c33cad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P07AtanH2 = N3.frac (134621908711583480009995363274674355961395717899189790544560196456128453957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e2204c3b8982de06
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17936101356117941178009 : Int) * (134621908711583480009995363274674355961395717899189790544560196456128453957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2414592199405018135213740943840721872656859408842201876184480808683883356705179522639112497431613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P07AtanDown ^ 2)) * q11EdgeS005G022082P07AtanH2) = N3.frac (-2414592199405018135213740943840721872656859408842201876184480808683883356705179522639112497431613) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2414592199405018135213740943840721872656859408842201876184480808683883356705179522639112497431613 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (815111232231335327316442134043755398504070662880784710801057576585502944355431073190923065978286921 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082P07AtanDown ^ 2)) * q11EdgeS005G022082P07AtanH2)) = N3.frac (815111232231335327316442134043755398504070662880784710801057576585502944355431073190923065978286921) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (815111232231335327316442134043755398504070662880784710801057576585502944355431073190923065978286921 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (815111232231335327316442134043755398504070662880784710801057576585502944355431073190923065978286921 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082P07AtanDown ^ 2)) * q11EdgeS005G022082P07AtanH2)) = q11EdgeS005G022082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P07AtanDown ^ 2) 1 4 q11EdgeS005G022082P07AtanH2 q11EdgeS005G022082P07AtanH1 q11EdgeS005G022082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a8190e1df2049228 : q11EdgeS005G022082P07AtanH0 = N3.frac (989292897170856000467892590267951393700788402045095824157102234300165499034210203675415705023335075077731809854348272442997) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G022082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P07AtanH0_exact : hsum (-q11EdgeS005G022082P07AtanDown ^ 2) 0 6 = q11EdgeS005G022082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G022082P07AtanDown = N3.frac (133925730747) (1099511627776) := by simp only [q11EdgeS005G022082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133925730747 : Int) * (133925730747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17936101356117941178009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P07AtanDown ^ 2) = (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) := pow_two q11EdgeS005G022082P07AtanDown
  have hBridge8 : (q11EdgeS005G022082P07AtanDown ^ 2) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P07AtanDown ^ 2)) = N3.frac (-17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P07AtanH0 = N3.frac (989292897170856000467892590267951393700788402045095824157102234300165499034210203675415705023335075077731809854348272442997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8190e1df2049228
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P07AtanH1 = N3.frac (815111232231335327316442134043755398504070662880784710801057576585502944355431073190923065978286921) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e9aaed35d3c33cad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17936101356117941178009 : Int) * (815111232231335327316442134043755398504070662880784710801057576585502944355431073190923065978286921 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4873305892603806549636290953208177916148328194155228282701617967983835442273656256997755989517990025090911355159512506763 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P07AtanDown ^ 2)) * q11EdgeS005G022082P07AtanH1) = N3.frac (-4873305892603806549636290953208177916148328194155228282701617967983835442273656256997755989517990025090911355159512506763) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4873305892603806549636290953208177916148328194155228282701617967983835442273656256997755989517990025090911355159512506763 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989292897170856000467892590267951393700788402045095824157102234300165499034210203675415705023335075077731809854348272442997 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082P07AtanDown ^ 2)) * q11EdgeS005G022082P07AtanH1)) = N3.frac (989292897170856000467892590267951393700788402045095824157102234300165499034210203675415705023335075077731809854348272442997) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989292897170856000467892590267951393700788402045095824157102234300165499034210203675415705023335075077731809854348272442997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989292897170856000467892590267951393700788402045095824157102234300165499034210203675415705023335075077731809854348272442997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082P07AtanDown ^ 2)) * q11EdgeS005G022082P07AtanH1)) = q11EdgeS005G022082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P07AtanDown ^ 2) 0 5 q11EdgeS005G022082P07AtanH1 q11EdgeS005G022082P07AtanH0 q11EdgeS005G022082P07AtanH1_exact hBridge33
theorem q11EdgeS005G022082P07AtanP0_exact : (q11EdgeS005G022082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G022082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G022082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9e0b798d04fc29f3 : q11EdgeS005G022082P07AtanP1 = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G022082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P07AtanP1_exact : (q11EdgeS005G022082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G022082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G022082P07AtanP1 = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e0b798d04fc29f3
  have hBridge2 : q11EdgeS005G022082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P07AtanDown = N3.frac (133925730747) (1099511627776) := by simp only [q11EdgeS005G022082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133925730747 : Int) * (133925730747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17936101356117941178009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P07AtanDown ^ 2) = (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) := pow_two q11EdgeS005G022082P07AtanDown
  have hBridge10 : (q11EdgeS005G022082P07AtanDown ^ 2) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17936101356117941178009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17936101356117941178009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P07AtanP0 * (q11EdgeS005G022082P07AtanDown ^ 2)) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17936101356117941178009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17936101356117941178009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P07AtanP0 * (q11EdgeS005G022082P07AtanDown ^ 2)) = q11EdgeS005G022082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P07AtanDown ^ 2) 0 q11EdgeS005G022082P07AtanP0 q11EdgeS005G022082P07AtanP1 q11EdgeS005G022082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c6cde8391442a765 : q11EdgeS005G022082P07AtanP2 = N3.frac (321703731856935848581644834681878150625204081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G022082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P07AtanP2_exact : (q11EdgeS005G022082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G022082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G022082P07AtanP2 = N3.frac (321703731856935848581644834681878150625204081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6cde8391442a765
  have hBridge2 : q11EdgeS005G022082P07AtanP1 = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e0b798d04fc29f3
  have hBridge3 : q11EdgeS005G022082P07AtanDown = N3.frac (133925730747) (1099511627776) := by simp only [q11EdgeS005G022082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133925730747 : Int) * (133925730747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17936101356117941178009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P07AtanDown ^ 2) = (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) := pow_two q11EdgeS005G022082P07AtanDown
  have hBridge10 : (q11EdgeS005G022082P07AtanDown ^ 2) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17936101356117941178009 : Int) * (17936101356117941178009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (321703731856935848581644834681878150625204081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P07AtanP1 * (q11EdgeS005G022082P07AtanDown ^ 2)) = N3.frac (321703731856935848581644834681878150625204081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (321703731856935848581644834681878150625204081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (321703731856935848581644834681878150625204081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P07AtanP1 * (q11EdgeS005G022082P07AtanDown ^ 2)) = q11EdgeS005G022082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P07AtanDown ^ 2) 1 q11EdgeS005G022082P07AtanP1 q11EdgeS005G022082P07AtanP2 q11EdgeS005G022082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5aa76fd7281d03af : q11EdgeS005G022082P07AtanP3 = N3.frac (5770110741227389588855349071086891769672725932850168745159174254729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G022082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P07AtanP3_exact : (q11EdgeS005G022082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G022082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G022082P07AtanP3 = N3.frac (5770110741227389588855349071086891769672725932850168745159174254729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5aa76fd7281d03af
  have hBridge2 : q11EdgeS005G022082P07AtanP2 = N3.frac (321703731856935848581644834681878150625204081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6cde8391442a765
  have hBridge3 : q11EdgeS005G022082P07AtanDown = N3.frac (133925730747) (1099511627776) := by simp only [q11EdgeS005G022082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133925730747 : Int) * (133925730747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17936101356117941178009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P07AtanDown ^ 2) = (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) := pow_two q11EdgeS005G022082P07AtanDown
  have hBridge10 : (q11EdgeS005G022082P07AtanDown ^ 2) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (321703731856935848581644834681878150625204081 : Int) * (17936101356117941178009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5770110741227389588855349071086891769672725932850168745159174254729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P07AtanP2 * (q11EdgeS005G022082P07AtanDown ^ 2)) = N3.frac (5770110741227389588855349071086891769672725932850168745159174254729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5770110741227389588855349071086891769672725932850168745159174254729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5770110741227389588855349071086891769672725932850168745159174254729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P07AtanP2 * (q11EdgeS005G022082P07AtanDown ^ 2)) = q11EdgeS005G022082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P07AtanDown ^ 2) 2 q11EdgeS005G022082P07AtanP2 q11EdgeS005G022082P07AtanP3 q11EdgeS005G022082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ec7dcc236f09730b : q11EdgeS005G022082P07AtanP4 = N3.frac (103493291090679281167071451452420521911197111177723764571796836118783612640340442899054561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G022082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P07AtanP4_exact : (q11EdgeS005G022082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G022082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G022082P07AtanP4 = N3.frac (103493291090679281167071451452420521911197111177723764571796836118783612640340442899054561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec7dcc236f09730b
  have hBridge2 : q11EdgeS005G022082P07AtanP3 = N3.frac (5770110741227389588855349071086891769672725932850168745159174254729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5aa76fd7281d03af
  have hBridge3 : q11EdgeS005G022082P07AtanDown = N3.frac (133925730747) (1099511627776) := by simp only [q11EdgeS005G022082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133925730747 : Int) * (133925730747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17936101356117941178009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P07AtanDown ^ 2) = (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) := pow_two q11EdgeS005G022082P07AtanDown
  have hBridge10 : (q11EdgeS005G022082P07AtanDown ^ 2) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5770110741227389588855349071086891769672725932850168745159174254729 : Int) * (17936101356117941178009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (103493291090679281167071451452420521911197111177723764571796836118783612640340442899054561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P07AtanP3 * (q11EdgeS005G022082P07AtanDown ^ 2)) = N3.frac (103493291090679281167071451452420521911197111177723764571796836118783612640340442899054561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103493291090679281167071451452420521911197111177723764571796836118783612640340442899054561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (103493291090679281167071451452420521911197111177723764571796836118783612640340442899054561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P07AtanP3 * (q11EdgeS005G022082P07AtanDown ^ 2)) = q11EdgeS005G022082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P07AtanDown ^ 2) 3 q11EdgeS005G022082P07AtanP3 q11EdgeS005G022082P07AtanP4 q11EdgeS005G022082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5468f9e9e35a147e : q11EdgeS005G022082P07AtanP5 = N3.frac (1856266158680641494569078581805501627858622147746707154109328473819416430058657416910339577340404009996704349049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G022082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P07AtanP5_exact : (q11EdgeS005G022082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G022082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G022082P07AtanP5 = N3.frac (1856266158680641494569078581805501627858622147746707154109328473819416430058657416910339577340404009996704349049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5468f9e9e35a147e
  have hBridge2 : q11EdgeS005G022082P07AtanP4 = N3.frac (103493291090679281167071451452420521911197111177723764571796836118783612640340442899054561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec7dcc236f09730b
  have hBridge3 : q11EdgeS005G022082P07AtanDown = N3.frac (133925730747) (1099511627776) := by simp only [q11EdgeS005G022082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133925730747 : Int) * (133925730747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17936101356117941178009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P07AtanDown ^ 2) = (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) := pow_two q11EdgeS005G022082P07AtanDown
  have hBridge10 : (q11EdgeS005G022082P07AtanDown ^ 2) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103493291090679281167071451452420521911197111177723764571796836118783612640340442899054561 : Int) * (17936101356117941178009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1856266158680641494569078581805501627858622147746707154109328473819416430058657416910339577340404009996704349049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P07AtanP4 * (q11EdgeS005G022082P07AtanDown ^ 2)) = N3.frac (1856266158680641494569078581805501627858622147746707154109328473819416430058657416910339577340404009996704349049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1856266158680641494569078581805501627858622147746707154109328473819416430058657416910339577340404009996704349049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1856266158680641494569078581805501627858622147746707154109328473819416430058657416910339577340404009996704349049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P07AtanP4 * (q11EdgeS005G022082P07AtanDown ^ 2)) = q11EdgeS005G022082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P07AtanDown ^ 2) 4 q11EdgeS005G022082P07AtanP4 q11EdgeS005G022082P07AtanP5 q11EdgeS005G022082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d7b7d0cf403c9568 : q11EdgeS005G022082P07AtanP6 = N3.frac (33294177966027695299143353165885498179459072016598159559568091698228247635681952544283046436275057724173468842639864933578532578863441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G022082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P07AtanP6_exact : (q11EdgeS005G022082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G022082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G022082P07AtanP6 = N3.frac (33294177966027695299143353165885498179459072016598159559568091698228247635681952544283046436275057724173468842639864933578532578863441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d7b7d0cf403c9568
  have hBridge2 : q11EdgeS005G022082P07AtanP5 = N3.frac (1856266158680641494569078581805501627858622147746707154109328473819416430058657416910339577340404009996704349049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5468f9e9e35a147e
  have hBridge3 : q11EdgeS005G022082P07AtanDown = N3.frac (133925730747) (1099511627776) := by simp only [q11EdgeS005G022082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133925730747 : Int) * (133925730747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17936101356117941178009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P07AtanDown ^ 2) = (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanDown) := pow_two q11EdgeS005G022082P07AtanDown
  have hBridge10 : (q11EdgeS005G022082P07AtanDown ^ 2) = N3.frac (17936101356117941178009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1856266158680641494569078581805501627858622147746707154109328473819416430058657416910339577340404009996704349049 : Int) * (17936101356117941178009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (33294177966027695299143353165885498179459072016598159559568091698228247635681952544283046436275057724173468842639864933578532578863441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P07AtanP5 * (q11EdgeS005G022082P07AtanDown ^ 2)) = N3.frac (33294177966027695299143353165885498179459072016598159559568091698228247635681952544283046436275057724173468842639864933578532578863441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33294177966027695299143353165885498179459072016598159559568091698228247635681952544283046436275057724173468842639864933578532578863441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (33294177966027695299143353165885498179459072016598159559568091698228247635681952544283046436275057724173468842639864933578532578863441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P07AtanP5 * (q11EdgeS005G022082P07AtanDown ^ 2)) = q11EdgeS005G022082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P07AtanDown ^ 2) 5 q11EdgeS005G022082P07AtanP5 q11EdgeS005G022082P07AtanP6 q11EdgeS005G022082P07AtanP5_exact hBridge19
def q11EdgeS005G022082P07AtanSeries : QI := ⟨((2082245446947863992615207354241554666030930536854677206747565027126156137595575148783272267250436639825273912243570952086638220910183108381761258009271202138197 : Rat) / (5005 * 2 ^ 520)), ((2082245446966921733387104007789628643524649149881309870112654291458900472652920066483815799184291891681916422440513530584532953860887647406904995089068083197867 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G022082P07AtanShifted : QI := ⟨((1252846858410995666329302398997907570581922443232834903441994294170913003163747871040036933227263752645624740356984358170438542044638733012425020749461548151851958276302136901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1252846858412813154121229337025532733498626699269243694973681651708311623468270820497887900038473229700895814241728799061868959770198131651377431910385140906293311740981713339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G022082P07AtanPositive : QI := ⟨((1252846858410995666329302398997907570581922443232834903441994294170913003163747871040036933227263752645624740356984358170438542044638733012425020749461548151851958276302136901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1252846858412813154121229337025532733498626699269243694973681651708311623468270820497887900038473229700895814241728799061868959770198131651377431910385140906293311740981713339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G022082P07AtanValue : QI := ⟨((-420403095733 : Rat) / 549755813888), ((-105100773933 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_36a183b01367a10e : q11EdgeS005G022082P07AtanSeries.lo = N3.frac (2082245446947863992615207354241554666030930536854677206747565027126156137595575148783272267250436639825273912243570952086638220910183108381761258009271202138197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8486c3df3b0ca23d : q11EdgeS005G022082P07AtanSeries.hi = N3.frac (2082245446966921733387104007789628643524649149881309870112654291458900472652920066483815799184291891681916422440513530584532953860887647406904995089068083197867) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P07AtanSeries_exact : atser q11EdgeS005G022082P07AtanRatio = q11EdgeS005G022082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G022082P07AtanRatio q11EdgeS005G022082P07AtanDown q11EdgeS005G022082P07AtanUp q11EdgeS005G022082P07AtanH0 q11EdgeS005G022082P07AtanP6 q11EdgeS005G022082P07AtanSeries
    q11EdgeS005G022082P07AtanDown_exact q11EdgeS005G022082P07AtanUp_exact q11EdgeS005G022082P07AtanH0_exact q11EdgeS005G022082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P07AtanDown = N3.frac (133925730747) (1099511627776) := by simp only [q11EdgeS005G022082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082P07AtanUp = N3.frac (33481432687) (274877906944) := by simp only [q11EdgeS005G022082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082P07AtanH0 = N3.frac (989292897170856000467892590267951393700788402045095824157102234300165499034210203675415705023335075077731809854348272442997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8190e1df2049228
  have hBridge7 : q11EdgeS005G022082P07AtanP6 = N3.frac (33294177966027695299143353165885498179459072016598159559568091698228247635681952544283046436275057724173468842639864933578532578863441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d7b7d0cf403c9568
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (133925730747 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G022082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (133925730747 : Int) * (989292897170856000467892590267951393700788402045095824157102234300165499034210203675415705023335075077731809854348272442997 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (132491774176423618774172289062742050936055179413911887497878132058636072601194524279233753494250348616821340462030448022365416127728759 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanH0) = N3.frac (132491774176423618774172289062742050936055179413911887497878132058636072601194524279233753494250348616821340462030448022365416127728759) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (133925730747 : Int) * (33294177966027695299143353165885498179459072016598159559568091698228247635681952544283046436275057724173468842639864933578532578863441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4458947113720925233778030335849111255014194365001407432070460356389522269805980526172882871181471274399538581340380263782885593336232742647920427 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanP6) = N3.frac (4458947113720925233778030335849111255014194365001407432070460356389522269805980526172882871181471274399538581340380263782885593336232742647920427) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (4458947113720925233778030335849111255014194365001407432070460356389522269805980526172882871181471274399538581340380263782885593336232742647920427 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4458947113720925233778030335849111255014194365001407432070460356389522269805980526172882871181471274399538581340380263782885593336232742647920427 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanP6) / (13 : Rat)) = N3.frac (4458947113720925233778030335849111255014194365001407432070460356389522269805980526172882871181471274399538581340380263782885593336232742647920427) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((132491774176423618774172289062742050936055179413911887497878132058636072601194524279233753494250348616821340462030448022365416127728759 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4458947113720925233778030335849111255014194365001407432070460356389522269805980526172882871181471274399538581340380263782885593336232742647920427 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2082245446947863992615207354241554666030930536854677206747565027126156137595575148783272267250436639825273912243570952086638220910183108381761258009271202138197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanH0) - ((q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanP6) / (13 : Rat))) = N3.frac (2082245446947863992615207354241554666030930536854677206747565027126156137595575148783272267250436639825273912243570952086638220910183108381761258009271202138197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((132491774176423618774172289062742050936055179413911887497878132058636072601194524279233753494250348616821340462030448022365416127728759 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4458947113720925233778030335849111255014194365001407432070460356389522269805980526172882871181471274399538581340380263782885593336232742647920427 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2082245446951297381892772466671563749389534352521038136408616110848850392069995080931022872255589759636083645124858596794270313713295930288630157221110100866987 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanH0) + ((q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanP6) / (13 : Rat))) = N3.frac (2082245446951297381892772466671563749389534352521038136408616110848850392069995080931022872255589759636083645124858596794270313713295930288630157221110100866987) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((33481432687 : Int) * 1099511627776 - (133925730747 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G022082P07AtanUp - q11EdgeS005G022082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2082245446951297381892772466671563749389534352521038136408616110848850392069995080931022872255589759636083645124858596794270313713295930288630157221110100866987 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2082245446966921733387104007789628643524649149881309870112654291458900472652920066483815799184291891681916422440513530584532953860887647406904995089068083197867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanH0) + ((q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G022082P07AtanUp - q11EdgeS005G022082P07AtanDown)) = N3.frac (2082245446966921733387104007789628643524649149881309870112654291458900472652920066483815799184291891681916422440513530584532953860887647406904995089068083197867) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G022082P07AtanSeries.lo = N3.frac (2082245446947863992615207354241554666030930536854677206747565027126156137595575148783272267250436639825273912243570952086638220910183108381761258009271202138197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36a183b01367a10e
  have hBridge52 : q11EdgeS005G022082P07AtanSeries.hi = N3.frac (2082245446966921733387104007789628643524649149881309870112654291458900472652920066483815799184291891681916422440513530584532953860887647406904995089068083197867) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8486c3df3b0ca23d
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2082245446947863992615207354241554666030930536854677206747565027126156137595575148783272267250436639825273912243570952086638220910183108381761258009271202138197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2082245446947863992615207354241554666030930536854677206747565027126156137595575148783272267250436639825273912243570952086638220910183108381761258009271202138197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanH0) - ((q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanP6) / (13 : Rat))) = q11EdgeS005G022082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2082245446966921733387104007789628643524649149881309870112654291458900472652920066483815799184291891681916422440513530584532953860887647406904995089068083197867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2082245446966921733387104007789628643524649149881309870112654291458900472652920066483815799184291891681916422440513530584532953860887647406904995089068083197867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanH0) + ((q11EdgeS005G022082P07AtanDown * q11EdgeS005G022082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G022082P07AtanUp - q11EdgeS005G022082P07AtanDown)) = q11EdgeS005G022082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4d0ddc94e18b7d6d : q11EdgeS005G022082P07AtanShifted.lo = N3.frac (1252846858410995666329302398997907570581922443232834903441994294170913003163747871040036933227263752645624740356984358170438542044638733012425020749461548151851958276302136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e2d7205853d34f1 : q11EdgeS005G022082P07AtanShifted.hi = N3.frac (1252846858412813154121229337025532733498626699269243694973681651708311623468270820497887900038473229700895814241728799061868959770198131651377431910385140906293311740981713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P07AtanShifted_exact : atanS q11EdgeS005G022082P07AtanReduced = q11EdgeS005G022082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G022082P07AtanReduced q11EdgeS005G022082P07AtanRatio q11EdgeS005G022082P07AtanIndex q11EdgeS005G022082P07AtanSeries q11EdgeS005G022082P07AtanShifted
    q11EdgeS005G022082P07AtanIndex_exact q11EdgeS005G022082P07AtanRatio_exact q11EdgeS005G022082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082P07AtanSeries.lo = N3.frac (2082245446947863992615207354241554666030930536854677206747565027126156137595575148783272267250436639825273912243570952086638220910183108381761258009271202138197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36a183b01367a10e
  have hBridge9 : q11EdgeS005G022082P07AtanSeries.hi = N3.frac (2082245446966921733387104007789628643524649149881309870112654291458900472652920066483815799184291891681916422440513530584532953860887647406904995089068083197867) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8486c3df3b0ca23d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2082245446947863992615207354241554666030930536854677206747565027126156137595575148783272267250436639825273912243570952086638220910183108381761258009271202138197 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1252846858410995666329302398997907570581922443232834903441994294170913003163747871040036933227263752645624740356984358170438542044638733012425020749461548151851958276302136901 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G022082P07AtanSeries.lo) = N3.frac (1252846858410995666329302398997907570581922443232834903441994294170913003163747871040036933227263752645624740356984358170438542044638733012425020749461548151851958276302136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2082245446966921733387104007789628643524649149881309870112654291458900472652920066483815799184291891681916422440513530584532953860887647406904995089068083197867 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1252846858412813154121229337025532733498626699269243694973681651708311623468270820497887900038473229700895814241728799061868959770198131651377431910385140906293311740981713339 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G022082P07AtanSeries.hi) = N3.frac (1252846858412813154121229337025532733498626699269243694973681651708311623468270820497887900038473229700895814241728799061868959770198131651377431910385140906293311740981713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G022082P07AtanShifted.lo = N3.frac (1252846858410995666329302398997907570581922443232834903441994294170913003163747871040036933227263752645624740356984358170438542044638733012425020749461548151851958276302136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d0ddc94e18b7d6d
  have hBridge21 : q11EdgeS005G022082P07AtanShifted.hi = N3.frac (1252846858412813154121229337025532733498626699269243694973681651708311623468270820497887900038473229700895814241728799061868959770198131651377431910385140906293311740981713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e2d7205853d34f1
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1252846858410995666329302398997907570581922443232834903441994294170913003163747871040036933227263752645624740356984358170438542044638733012425020749461548151851958276302136901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1252846858410995666329302398997907570581922443232834903441994294170913003163747871040036933227263752645624740356984358170438542044638733012425020749461548151851958276302136901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G022082P07AtanSeries.lo) = q11EdgeS005G022082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1252846858412813154121229337025532733498626699269243694973681651708311623468270820497887900038473229700895814241728799061868959770198131651377431910385140906293311740981713339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1252846858412813154121229337025532733498626699269243694973681651708311623468270820497887900038473229700895814241728799061868959770198131651377431910385140906293311740981713339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G022082P07AtanSeries.hi) = q11EdgeS005G022082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G022082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a13cd3ec5f7391cb : q11EdgeS005G022082P07AtanPositive.lo = N3.frac (1252846858410995666329302398997907570581922443232834903441994294170913003163747871040036933227263752645624740356984358170438542044638733012425020749461548151851958276302136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3768309a3cadc9e5 : q11EdgeS005G022082P07AtanPositive.hi = N3.frac (1252846858412813154121229337025532733498626699269243694973681651708311623468270820497887900038473229700895814241728799061868959770198131651377431910385140906293311740981713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P07AtanPositive_exact : atanP q11EdgeS005G022082P07AtanMagnitude = q11EdgeS005G022082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G022082P07AtanMagnitude q11EdgeS005G022082P07AtanReduced q11EdgeS005G022082P07AtanShifted q11EdgeS005G022082P07AtanPositive
    q11EdgeS005G022082P07AtanReduced_exact q11EdgeS005G022082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P07AtanMagnitude = N3.frac (187379638432554423893) (195298136910937500000) := by simp only [q11EdgeS005G022082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (195298136910937500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (187379638432554423893 : Int) * 1 ≤ (1 : Int) * 195298136910937500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P07AtanShifted.lo = N3.frac (1252846858410995666329302398997907570581922443232834903441994294170913003163747871040036933227263752645624740356984358170438542044638733012425020749461548151851958276302136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d0ddc94e18b7d6d
  have hBridge10 : q11EdgeS005G022082P07AtanShifted.hi = N3.frac (1252846858412813154121229337025532733498626699269243694973681651708311623468270820497887900038473229700895814241728799061868959770198131651377431910385140906293311740981713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e2d7205853d34f1
  have hBridge11 : q11EdgeS005G022082P07AtanPositive.lo = N3.frac (1252846858410995666329302398997907570581922443232834903441994294170913003163747871040036933227263752645624740356984358170438542044638733012425020749461548151851958276302136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a13cd3ec5f7391cb
  have hBridge12 : q11EdgeS005G022082P07AtanPositive.hi = N3.frac (1252846858412813154121229337025532733498626699269243694973681651708311623468270820497887900038473229700895814241728799061868959770198131651377431910385140906293311740981713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3768309a3cadc9e5
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (1252846858410995666329302398997907570581922443232834903441994294170913003163747871040036933227263752645624740356984358170438542044638733012425020749461548151851958276302136901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1252846858410995666329302398997907570581922443232834903441994294170913003163747871040036933227263752645624740356984358170438542044638733012425020749461548151851958276302136901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G022082P07AtanShifted.lo = q11EdgeS005G022082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (1252846858412813154121229337025532733498626699269243694973681651708311623468270820497887900038473229700895814241728799061868959770198131651377431910385140906293311740981713339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1252846858412813154121229337025532733498626699269243694973681651708311623468270820497887900038473229700895814241728799061868959770198131651377431910385140906293311740981713339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G022082P07AtanShifted.hi = q11EdgeS005G022082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G022082P07AtanValue_exact : atanI q11EdgeS005G022082P07AtanArgument = q11EdgeS005G022082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G022082P07AtanArgument q11EdgeS005G022082P07AtanMagnitude q11EdgeS005G022082P07AtanPositive q11EdgeS005G022082P07AtanValue
    q11EdgeS005G022082P07AtanMagnitude_exact q11EdgeS005G022082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P07AtanArgument = N3.frac (-187379638432554423893) (195298136910937500000) := by simp only [q11EdgeS005G022082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (195298136910937500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-187379638432554423893 : Int) * 1 < (0 : Int) * 195298136910937500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P07AtanPositive.lo = N3.frac (1252846858410995666329302398997907570581922443232834903441994294170913003163747871040036933227263752645624740356984358170438542044638733012425020749461548151851958276302136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a13cd3ec5f7391cb
  have hBridge10 : q11EdgeS005G022082P07AtanPositive.hi = N3.frac (1252846858412813154121229337025532733498626699269243694973681651708311623468270820497887900038473229700895814241728799061868959770198131651377431910385140906293311740981713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3768309a3cadc9e5
  have hBridge11 : (-q11EdgeS005G022082P07AtanPositive.hi) = N3.frac (-1252846858412813154121229337025532733498626699269243694973681651708311623468270820497887900038473229700895814241728799061868959770198131651377431910385140906293311740981713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1252846858412813154121229337025532733498626699269243694973681651708311623468270820497887900038473229700895814241728799061868959770198131651377431910385140906293311740981713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-840806191466 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-1252846858412813154121229337025532733498626699269243694973681651708311623468270820497887900038473229700895814241728799061868959770198131651377431910385140906293311740981713339 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 447670233627503527041713316022642269573831341461955908847125567188566699770028082170943034269471761998526683459274779546126654807903852276654975012657533171383878386697895936 rfl
  have hInt14 : (-1252846858412813154121229337025532733498626699269243694973681651708311623468270820497887900038473229700895814241728799061868959770198131651377431910385140906293311740981713339 : Int) * 1099511627776 < ((-840806191466 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1190661765624515478899888127239571106110598002582598018289261762543548265330511532548133646939643268655492101946569035993986582093311786946535953045825154828616121613302104063 rfl
  have hBridge15 : (rdn (-q11EdgeS005G022082P07AtanPositive.hi)) = N3.frac (-840806191466) 1099511627776 := root129_rdn_cert (-840806191466 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G022082P07AtanPositive.lo) = N3.frac (-1252846858410995666329302398997907570581922443232834903441994294170913003163747871040036933227263752645624740356984358170438542044638733012425020749461548151851958276302136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1252846858410995666329302398997907570581922443232834903441994294170913003163747871040036933227263752645624740356984358170438542044638733012425020749461548151851958276302136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-840806191464 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-1252846858410995666329302398997907570581922443232834903441994294170913003163747871040036933227263752645624740356984358170438542044638733012425020749461548151851958276302136901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 807687194940080143517729606883117349668306295780012751575998045059044708219781688860150553419178299287431916357106046475471455596932728000593399952106846649802289994293837823 rfl
  have hInt19 : (-1252846858410995666329302398997907570581922443232834903441994294170913003163747871040036933227263752645624740356984358170438542044638733012425020749461548151851958276302136901 : Int) * 1099511627776 ≤ (-840806191464 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 830644804311938862423871836379096026016123048264541175560389284673070256880757925858926127789936731366586869048737769064641781304282911222597528106375841350197710005706162176 rfl
  have hBridge20 : (rup (-q11EdgeS005G022082P07AtanPositive.lo)) = N3.frac (-840806191464) 1099511627776 := root129_rup_cert (-840806191464 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G022082P07AtanValue.lo = N3.frac (-420403095733) (549755813888) := by simp only [q11EdgeS005G022082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G022082P07AtanValue.hi = N3.frac (-105100773933) (137438953472) := by simp only [q11EdgeS005G022082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-840806191466 : Int) * 549755813888 = (-420403095733 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G022082P07AtanPositive.hi)) = q11EdgeS005G022082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-840806191464 : Int) * 137438953472 = (-105100773933 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G022082P07AtanPositive.lo)) = q11EdgeS005G022082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G022082P07 : EV := ⟨⟨((4431466353 : Rat) / 274877906944), ((2215733189 : Rat) / 137438953472)⟩, ⟨((403729520611 : Rat) / 2199023255552), ((100932380211 : Rat) / 549755813888)⟩, ⟨((-420403095733 : Rat) / 549755813888), ((-105100773933 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G022082P07AtU_exact : edge q11EdgeS005G022082P07U q11EdgeS005G022082Y = q11EdgeS005G022082P07 := by
  refine q11Edge082_exact q11EdgeS005G022082P07U q11EdgeS005G022082Y q11EdgeS005G022082P07LogArgument q11EdgeS005G022082P07AtanArgument q11EdgeS005G022082P07LogValue q11EdgeS005G022082P07AtanValue q11EdgeS005G022082P07
    q11EdgeS005G022082P07LogArgument_exact q11EdgeS005G022082P07AtanArgument_exact q11EdgeS005G022082P07LogValue_exact q11EdgeS005G022082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P07U = N3.frac (-187379638432554423893) (225256293861789855625) := by simp only [q11EdgeS005G022082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (225256293861789855625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-187379638432554423893 : Int) * 1 < (0 : Int) * 225256293861789855625 := by decide +kernel
  have hBridge19 : q11EdgeS005G022082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 360410070178863769 ≤ (312477019057500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G022082P07LogValue.lo = N3.frac (403729520611) (1099511627776) := by simp only [q11EdgeS005G022082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G022082P07LogValue.hi = N3.frac (100932380211) (274877906944) := by simp only [q11EdgeS005G022082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (403729520611 : Int) * (2199023255552 : Int) = (403729520611 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P07LogValue.lo) = N3.frac (403729520611) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (100932380211 : Int) * (549755813888 : Int) = (100932380211 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P07LogValue.hi) = N3.frac (100932380211) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G022082P07AtanValue.lo = N3.frac (-420403095733) (549755813888) := by simp only [q11EdgeS005G022082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G022082P07AtanValue.hi = N3.frac (-105100773933) (137438953472) := by simp only [q11EdgeS005G022082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((100932380211 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-448823433677 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P07LogValue.hi) - (1 : Rat)) = N3.frac (-448823433677) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (225256293861789855625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (123835957165382780663543889920000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-187379638432554423893 : Int) * (-448823433677 : Int) * (123835957165382780663543889920000 : Int) = (84100372722453830709832829644561 : Int) * 225256293861789855625 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P07LogValue.hi) - (1 : Rat))) = N3.frac (84100372722453830709832829644561) (123835957165382780663543889920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (312477019057500000 : Int) * (-420403095733 : Int) * (6191797858269139033177194496 : Int) = (-4105197067412269935363984375 : Int) * 360410070178863769 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G022082Y * q11EdgeS005G022082P07AtanValue.lo) = N3.frac (-4105197067412269935363984375) (6191797858269139033177194496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (123835957165382780663543889920000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (123835957165382780663543889920000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((84100372722453830709832829644561 : Int) * 6191797858269139033177194496 + (-4105197067412269935363984375 : Int) * 123835957165382780663543889920000) * (123835957165382780663543889920000 : Int) = (1996431374208432002553142144561 : Int) * 123835957165382780663543889920000 * 6191797858269139033177194496 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P07AtanValue.lo)) = N3.frac (1996431374208432002553142144561) (123835957165382780663543889920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((403729520611 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1795293734941 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1795293734941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (225256293861789855625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (495343828661531122654175559680000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-187379638432554423893 : Int) * (-1795293734941 : Int) * (495343828661531122654175559680000 : Int) = (336401490933474778594116499345313 : Int) * 225256293861789855625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P07LogValue.lo) - (1 : Rat))) = N3.frac (336401490933474778594116499345313) (495343828661531122654175559680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1547949464567284758294298624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (312477019057500000 : Int) * (-105100773933 : Int) * (1547949464567284758294298624 : Int) = (-1026299266850626257129609375 : Int) * 360410070178863769 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G022082Y * q11EdgeS005G022082P07AtanValue.hi) = N3.frac (-1026299266850626257129609375) (1547949464567284758294298624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (495343828661531122654175559680000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1547949464567284758294298624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (495343828661531122654175559680000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((336401490933474778594116499345313 : Int) * 1547949464567284758294298624 + (-1026299266850626257129609375 : Int) * 495343828661531122654175559680000) * (495343828661531122654175559680000 : Int) = (7985725541274376312641499345313 : Int) * 495343828661531122654175559680000 * 1547949464567284758294298624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P07AtanValue.hi)) = N3.frac (7985725541274376312641499345313) (495343828661531122654175559680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (123835957165382780663543889920000 : Nat) := by decide +kernel
  have hInt79 : (17725865412 : Int) * 123835957165382780663543889920000 ≤ (1996431374208432002553142144561 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1996431374208432002553142144561 : Int) * 1099511627776 < ((17725865412 : Int)+1) * 123835957165382780663543889920000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P07AtanValue.lo))) = N3.frac (17725865412) 1099511627776 := root129_rdn_cert (17725865412 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (495343828661531122654175559680000 : Nat) := by decide +kernel
  have hInt83 : ((17725865512 : Int)-1) * 495343828661531122654175559680000 < (7985725541274376312641499345313 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (7985725541274376312641499345313 : Int) * 1099511627776 ≤ (17725865512 : Int) * 495343828661531122654175559680000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P07AtanValue.hi))) = N3.frac (17725865512) 1099511627776 := root129_rup_cert (17725865512 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G022082P07.g.lo = N3.frac (4431466353) (274877906944) := by simp only [q11EdgeS005G022082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (17725865412 : Int) * 274877906944 = (4431466353 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P07AtanValue.lo))) = q11EdgeS005G022082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G022082P07.g.hi = N3.frac (2215733189) (137438953472) := by simp only [q11EdgeS005G022082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (17725865512 : Int) * 137438953472 = (2215733189 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P07AtanValue.hi))) = q11EdgeS005G022082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G022082P07.l.lo = N3.frac (403729520611) (2199023255552) := by simp only [q11EdgeS005G022082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (403729520611 : Int) * 2199023255552 = (403729520611 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P07LogValue.lo) = q11EdgeS005G022082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G022082P07.l.hi = N3.frac (100932380211) (549755813888) := by simp only [q11EdgeS005G022082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (100932380211 : Int) * 549755813888 = (100932380211 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P07LogValue.hi) = q11EdgeS005G022082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G022082P07.a.lo = N3.frac (-420403095733) (549755813888) := by simp only [q11EdgeS005G022082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-420403095733 : Int) * 549755813888 = (-420403095733 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G022082P07AtanValue.lo = q11EdgeS005G022082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G022082P07.a.hi = N3.frac (-105100773933) (137438953472) := by simp only [q11EdgeS005G022082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-105100773933 : Int) * 137438953472 = (-105100773933 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G022082P07AtanValue.hi = q11EdgeS005G022082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G022082P07_exact : edge (q11EdgeS005G022082X - pinnedEdge 7) q11EdgeS005G022082Y = q11EdgeS005G022082P07 := by
  rw [q11EdgeS005G022082P07U_exact]
  exact q11EdgeS005G022082P07AtU_exact

end Li2Lean.P0.Q11Data
end
