/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G036.Coordinates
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

def q11EdgeS005G036082P07U : Rat := ((-106672827423642415564837 : Rat) / 84904879566846310825625)
def q11EdgeS005G036082P07LogArgument : Rat := ((11655324683327009101918237973070546841750836569 : Rat) / 7208838574260676185806901545371070069156640625)
def q11EdgeS005G036082P07AtanArgument : Rat := ((-106672827423642415564837 : Rat) / 16620245869806250000000)
theorem q11EdgeS005G036082P07U_exact : q11EdgeS005G036082X - pinnedEdge 7 = q11EdgeS005G036082P07U := by
  have hBridge1 : q11EdgeS005G036082X = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (84904879566846310825625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-89238703287522527088071 : Int) * 32 - (36 : Int) * 679239036534770486605000) * (84904879566846310825625 : Int) = (-106672827423642415564837 : Int) * 679239036534770486605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082X - pinnedEdge 7) = N3.frac (-106672827423642415564837) (84904879566846310825625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G036082P07U = N3.frac (-106672827423642415564837) (84904879566846310825625) := by simp only [q11EdgeS005G036082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (84904879566846310825625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (84904879566846310825625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-106672827423642415564837 : Int) * 84904879566846310825625 = (-106672827423642415564837 : Int) * 84904879566846310825625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G036082X - pinnedEdge 7) = q11EdgeS005G036082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G036082P07LogArgument_exact : q11EdgeS005G036082P07U ^ 2 + q11EdgeS005G036082Y ^ 2 = q11EdgeS005G036082P07LogArgument := by
  have hBridge1 : q11EdgeS005G036082P07U = N3.frac (-106672827423642415564837) (84904879566846310825625) := by simp only [q11EdgeS005G036082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (84904879566846310825625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (84904879566846310825625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7208838574260676185806901545371070069156640625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-106672827423642415564837 : Int) * (-106672827423642415564837 : Int) * (7208838574260676185806901545371070069156640625 : Int) = (11379092110554197390292825434008046841750836569 : Int) * 84904879566846310825625 * 84904879566846310825625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P07U * q11EdgeS005G036082P07U) = N3.frac (11379092110554197390292825434008046841750836569) (7208838574260676185806901545371070069156640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P07U ^ 2) = (q11EdgeS005G036082P07U * q11EdgeS005G036082P07U) := pow_two q11EdgeS005G036082P07U
  have hBridge8 : (q11EdgeS005G036082P07U ^ 2) = N3.frac (11379092110554197390292825434008046841750836569) (7208838574260676185806901545371070069156640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18454626750107331035665667956149939377041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26592393391690000000 : Int) * (26592393391690000000 : Int) * (18454626750107331035665667956149939377041 : Int) = (707155386298397981761056100000000000000 : Int) * 135847807306954097321 * 135847807306954097321 := by decide +kernel
  have hBridge14 : (q11EdgeS005G036082Y * q11EdgeS005G036082Y) = N3.frac (707155386298397981761056100000000000000) (18454626750107331035665667956149939377041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G036082Y ^ 2) = (q11EdgeS005G036082Y * q11EdgeS005G036082Y) := pow_two q11EdgeS005G036082Y
  have hBridge16 : (q11EdgeS005G036082Y ^ 2) = N3.frac (707155386298397981761056100000000000000) (18454626750107331035665667956149939377041) := hBridge15.trans hBridge14
  have hInt17 : (7208838574260676185806901545371070069156640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18454626750107331035665667956149939377041 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7208838574260676185806901545371070069156640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((11379092110554197390292825434008046841750836569 : Int) * 18454626750107331035665667956149939377041 + (707155386298397981761056100000000000000 : Int) * 7208838574260676185806901545371070069156640625) * (7208838574260676185806901545371070069156640625 : Int) = (11655324683327009101918237973070546841750836569 : Int) * 7208838574260676185806901545371070069156640625 * 18454626750107331035665667956149939377041 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G036082P07U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = N3.frac (11655324683327009101918237973070546841750836569) (7208838574260676185806901545371070069156640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082P07LogArgument = N3.frac (11655324683327009101918237973070546841750836569) (7208838574260676185806901545371070069156640625) := by simp only [q11EdgeS005G036082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (7208838574260676185806901545371070069156640625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7208838574260676185806901545371070069156640625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11655324683327009101918237973070546841750836569 : Int) * 7208838574260676185806901545371070069156640625 = (11655324683327009101918237973070546841750836569 : Int) * 7208838574260676185806901545371070069156640625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G036082P07U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = q11EdgeS005G036082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G036082P07AtanArgument_exact : q11EdgeS005G036082P07U / q11EdgeS005G036082Y = q11EdgeS005G036082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G036082P07U = N3.frac (-106672827423642415564837) (84904879566846310825625) := by simp only [q11EdgeS005G036082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (84904879566846310825625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16620245869806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (26592393391690000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-106672827423642415564837 : Int) * 135847807306954097321 * (16620245869806250000000 : Int) = (-106672827423642415564837 : Int) * 84904879566846310825625 * (26592393391690000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P07U / q11EdgeS005G036082Y) = N3.frac (-106672827423642415564837) (16620245869806250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G036082P07AtanArgument = N3.frac (-106672827423642415564837) (16620245869806250000000) := by simp only [q11EdgeS005G036082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (16620245869806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (16620245869806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-106672827423642415564837 : Int) * 16620245869806250000000 = (-106672827423642415564837 : Int) * 16620245869806250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082P07U / q11EdgeS005G036082Y) = q11EdgeS005G036082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G036082P07LogK : Int := 1
def q11EdgeS005G036082P07LogDown : Rat := ((444425439785 : Rat) / 549755813888)
def q11EdgeS005G036082P07LogUp : Rat := ((888850879571 : Rat) / 1099511627776)
def q11EdgeS005G036082P07LogY : Rat := ((-105330374103 : Rat) / 994181253673)
theorem q11EdgeS005G036082P07LogK_exact : logRed q11EdgeS005G036082P07LogArgument = q11EdgeS005G036082P07LogK := by
  have hBridge1 : q11EdgeS005G036082P07LogArgument = N3.frac (11655324683327009101918237973070546841750836569) (7208838574260676185806901545371070069156640625) := by simp only [q11EdgeS005G036082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7208838574260676185806901545371070069156640625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (2347087048968978374502822879908559138388617404 : Int) * 11655324683327009101918237973070546841750836569 + (-3794794589164574847950972176686988285011127179 : Int) * 7208838574260676185806901545371070069156640625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G036082P07LogArgument.num = (11655324683327009101918237973070546841750836569 : Int) ∧ q11EdgeS005G036082P07LogArgument.den = (7208838574260676185806901545371070069156640625 : Nat) := N3.canonical hInt2 (2347087048968978374502822879908559138388617404) (-3794794589164574847950972176686988285011127179) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 153 ≤ 11655324683327009101918237973070546841750836569 := by decide +kernel
  have hInt6 : (11655324683327009101918237973070546841750836569 : Nat) < 2 ^ (153 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 11655324683327009101918237973070546841750836569 = 153 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 152 ≤ 7208838574260676185806901545371070069156640625 := by decide +kernel
  have hInt9 : (7208838574260676185806901545371070069156640625 : Nat) < 2 ^ (152 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 7208838574260676185806901545371070069156640625 = 152 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (7208838574260676185806901545371070069156640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (14417677148521352371613803090742140138313281250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11655324683327009101918237973070546841750836569 : Int) * 1 * (14417677148521352371613803090742140138313281250 : Int) = (11655324683327009101918237973070546841750836569 : Int) * 7208838574260676185806901545371070069156640625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P07LogArgument / pow2z (1 : Int)) = N3.frac (11655324683327009101918237973070546841750836569) (14417677148521352371613803090742140138313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (14417677148521352371613803090742140138313281250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (11655324683327009101918237973070546841750836569 : Int) * 3 ≤ (4 : Int) * 14417677148521352371613803090742140138313281250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G036082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (14417677148521352371613803090742140138313281250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 14417677148521352371613803090742140138313281250 ≤ (11655324683327009101918237973070546841750836569 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G036082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (153 : Int) - 152 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G036082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G036082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 11655324683327009101918237973070546841750836569 : Int) - (Nat.log2 7208838574260676185806901545371070069156640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G036082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G036082P07LogDown_exact : rdn (q11EdgeS005G036082P07LogArgument / pow2z q11EdgeS005G036082P07LogK) = q11EdgeS005G036082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G036082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G036082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P07LogArgument = N3.frac (11655324683327009101918237973070546841750836569) (7208838574260676185806901545371070069156640625) := by simp only [q11EdgeS005G036082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7208838574260676185806901545371070069156640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14417677148521352371613803090742140138313281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11655324683327009101918237973070546841750836569 : Int) * 1 * (14417677148521352371613803090742140138313281250 : Int) = (11655324683327009101918237973070546841750836569 : Int) * 7208838574260676185806901545371070069156640625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P07LogArgument / pow2z q11EdgeS005G036082P07LogK) = N3.frac (11655324683327009101918237973070546841750836569) (14417677148521352371613803090742140138313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14417677148521352371613803090742140138313281250 : Nat) := by decide +kernel
  have hInt17 : (888850879570 : Int) * 14417677148521352371613803090742140138313281250 ≤ (11655324683327009101918237973070546841750836569 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (11655324683327009101918237973070546841750836569 : Int) * 1099511627776 < ((888850879570 : Int)+1) * 14417677148521352371613803090742140138313281250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G036082P07LogArgument / pow2z q11EdgeS005G036082P07LogK)) = N3.frac (888850879570) 1099511627776 := root129_rdn_cert (888850879570 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082P07LogDown = N3.frac (444425439785) (549755813888) := by simp only [q11EdgeS005G036082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (888850879570 : Int) * 549755813888 = (444425439785 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G036082P07LogArgument / pow2z q11EdgeS005G036082P07LogK)) = q11EdgeS005G036082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082P07LogUp_exact : rup (q11EdgeS005G036082P07LogArgument / pow2z q11EdgeS005G036082P07LogK) = q11EdgeS005G036082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G036082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G036082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P07LogArgument = N3.frac (11655324683327009101918237973070546841750836569) (7208838574260676185806901545371070069156640625) := by simp only [q11EdgeS005G036082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7208838574260676185806901545371070069156640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14417677148521352371613803090742140138313281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11655324683327009101918237973070546841750836569 : Int) * 1 * (14417677148521352371613803090742140138313281250 : Int) = (11655324683327009101918237973070546841750836569 : Int) * 7208838574260676185806901545371070069156640625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P07LogArgument / pow2z q11EdgeS005G036082P07LogK) = N3.frac (11655324683327009101918237973070546841750836569) (14417677148521352371613803090742140138313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14417677148521352371613803090742140138313281250 : Nat) := by decide +kernel
  have hInt17 : ((888850879571 : Int)-1) * 14417677148521352371613803090742140138313281250 < (11655324683327009101918237973070546841750836569 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (11655324683327009101918237973070546841750836569 : Int) * 1099511627776 ≤ (888850879571 : Int) * 14417677148521352371613803090742140138313281250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G036082P07LogArgument / pow2z q11EdgeS005G036082P07LogK)) = N3.frac (888850879571) 1099511627776 := root129_rup_cert (888850879571 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082P07LogUp = N3.frac (888850879571) (1099511627776) := by simp only [q11EdgeS005G036082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (888850879571 : Int) * 1099511627776 = (888850879571 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G036082P07LogArgument / pow2z q11EdgeS005G036082P07LogK)) = q11EdgeS005G036082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082P07LogY_exact : logCoordinate q11EdgeS005G036082P07LogDown = q11EdgeS005G036082P07LogY := by
  have hBridge1 : q11EdgeS005G036082P07LogDown = N3.frac (444425439785) (549755813888) := by simp only [q11EdgeS005G036082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((444425439785 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-105330374103 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082P07LogDown - (1 : Rat)) = N3.frac (-105330374103) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((444425439785 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (994181253673 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082P07LogDown + (1 : Rat)) = N3.frac (994181253673) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-105330374103 : Int) * 549755813888 * (994181253673 : Int) = (-105330374103 : Int) * 549755813888 * (994181253673 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G036082P07LogDown - (1 : Rat)) / (q11EdgeS005G036082P07LogDown + (1 : Rat))) = N3.frac (-105330374103) (994181253673) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G036082P07LogDown = ((q11EdgeS005G036082P07LogDown - (1 : Rat)) / (q11EdgeS005G036082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G036082P07LogDown = N3.frac (-105330374103) (994181253673) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G036082P07LogY = N3.frac (-105330374103) (994181253673) := by simp only [q11EdgeS005G036082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-105330374103 : Int) * 994181253673 = (-105330374103 : Int) * 994181253673 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G036082P07LogDown = q11EdgeS005G036082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G036082P07LogH0 : Rat := ((364543478284307801284299620017147620313379311014662451347589079017350661513118475594740845570504115364433612966304124015308 : Rat) / 363175403355257567285620848163866533231498144676564308261560062658103843474777599120281761315624146109876765888640448374865)
def q11EdgeS005G036082P07LogH1 : Rat := ((369933690939189755595619873281745449906156209169632241194310434673963460461630791833011006900922081 : Rat) / 1102317095121160426657380645906211450771504194303911924055878260495469883982357891871340727499871555)
def q11EdgeS005G036082P07LogH2 : Rat := ((74951912987233500756277504246851856394473229197375397864620434290160215648 : Rat) / 371752714458333193820363051187503819706593289099542707201555923133536009265)
def q11EdgeS005G036082P07LogH3 : Rat := ((10840880829431715026388851607964401867243327715351 : Rat) / 75223407848146733131583673110379535857520751794157)
def q11EdgeS005G036082P07LogH4 : Rat := ((10972210406081099133391700 : Rat) / 97851240150326979623101971)
def q11EdgeS005G036082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082P07LogP1 : Rat := ((11094487708677933054609 : Rat) / 988396365154817975990929)
def q11EdgeS005G036082P07LogP2 : Rat := ((123087657518005733146872479718875489376142881 : Rat) / 976927374651256274436151598836097868279490283041)
def q11EdgeS005G036082P07LogP3 : Rat := ((1365594503423473586717352954974777194676917443813515019086759588529 : Rat) / 965591466125540763169774158928581349887255296362448590133911488658535089)
def q11EdgeS005G036082P07LogP4 : Rat := ((15150571433269873279561480385781667374254626757856337521080052007132914166971084926980161 : Rat) / 954387095342996040396000559226157100235068566496893440741020138957116782668708131490338292207681)
def q11EdgeS005G036082P07LogP5 : Rat := ((168087828545859624517640992171805269661359597722346664580026560961591943133691959271283992036287406264672612049 : Rat) / 943312735987681992949664540685367618783112064094972229250805357553516476557863893818913665754867911973705885425040125649)
def q11EdgeS005G036082P07LogP6 : Rat := ((1864848347780403413553151898695983934457444782885848334197793576280254625811625821129724500636204093177296440322730460303721388383841 : Rat) / 932366879454471335119482557234781033803765548046501589241826951503833167132258062000332222446603166120028669150269043741893991770073327444237921)
theorem q11EdgeS005G036082P07LogH6_exact : hsum (q11EdgeS005G036082P07LogY ^ 2) 6 0 = q11EdgeS005G036082P07LogH6 := by
  have hBridge1 : q11EdgeS005G036082P07LogY = N3.frac (-105330374103) (994181253673) := by simp only [q11EdgeS005G036082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-105330374103 : Int) * (-105330374103 : Int) * (988396365154817975990929 : Int) = (11094487708677933054609 : Int) * 994181253673 * 994181253673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) = N3.frac (11094487708677933054609) (988396365154817975990929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P07LogY ^ 2) = (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) := pow_two q11EdgeS005G036082P07LogY
  have hBridge8 : (q11EdgeS005G036082P07LogY ^ 2) = N3.frac (11094487708677933054609) (988396365154817975990929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G036082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G036082P07LogH5_exact : hsum (q11EdgeS005G036082P07LogY ^ 2) 5 1 = q11EdgeS005G036082P07LogH5 := by
  have hBridge1 : q11EdgeS005G036082P07LogY = N3.frac (-105330374103) (994181253673) := by simp only [q11EdgeS005G036082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-105330374103 : Int) * (-105330374103 : Int) * (988396365154817975990929 : Int) = (11094487708677933054609 : Int) * 994181253673 * 994181253673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) = N3.frac (11094487708677933054609) (988396365154817975990929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P07LogY ^ 2) = (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) := pow_two q11EdgeS005G036082P07LogY
  have hBridge8 : (q11EdgeS005G036082P07LogY ^ 2) = N3.frac (11094487708677933054609) (988396365154817975990929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11094487708677933054609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 988396365154817975990929 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P07LogY ^ 2) * q11EdgeS005G036082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082P07LogY ^ 2) * q11EdgeS005G036082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082P07LogY ^ 2) * q11EdgeS005G036082P07LogH6)) = q11EdgeS005G036082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P07LogY ^ 2) 5 0 q11EdgeS005G036082P07LogH6 q11EdgeS005G036082P07LogH5 q11EdgeS005G036082P07LogH6_exact hBridge32
theorem q11EdgeS005G036082P07LogH4_exact : hsum (q11EdgeS005G036082P07LogY ^ 2) 4 2 = q11EdgeS005G036082P07LogH4 := by
  have hBridge1 : q11EdgeS005G036082P07LogY = N3.frac (-105330374103) (994181253673) := by simp only [q11EdgeS005G036082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-105330374103 : Int) * (-105330374103 : Int) * (988396365154817975990929 : Int) = (11094487708677933054609 : Int) * 994181253673 * 994181253673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) = N3.frac (11094487708677933054609) (988396365154817975990929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P07LogY ^ 2) = (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) := pow_two q11EdgeS005G036082P07LogY
  have hBridge8 : (q11EdgeS005G036082P07LogY ^ 2) = N3.frac (11094487708677933054609) (988396365154817975990929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P07LogH4 = N3.frac (10972210406081099133391700) (97851240150326979623101971) := by simp only [q11EdgeS005G036082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10872360016702997735900219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11094487708677933054609 : Int) * (1 : Int) * (10872360016702997735900219 : Int) = (11094487708677933054609 : Int) * 988396365154817975990929 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P07LogY ^ 2) * q11EdgeS005G036082P07LogH5) = N3.frac (11094487708677933054609) (10872360016702997735900219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10872360016702997735900219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (97851240150326979623101971 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10872360016702997735900219 + (11094487708677933054609 : Int) * 9) * (97851240150326979623101971 : Int) = (10972210406081099133391700 : Int) * 9 * 10872360016702997735900219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082P07LogY ^ 2) * q11EdgeS005G036082P07LogH5)) = N3.frac (10972210406081099133391700) (97851240150326979623101971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97851240150326979623101971 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (97851240150326979623101971 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10972210406081099133391700 : Int) * 97851240150326979623101971 = (10972210406081099133391700 : Int) * 97851240150326979623101971 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082P07LogY ^ 2) * q11EdgeS005G036082P07LogH5)) = q11EdgeS005G036082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P07LogY ^ 2) 4 1 q11EdgeS005G036082P07LogH5 q11EdgeS005G036082P07LogH4 q11EdgeS005G036082P07LogH5_exact hBridge32
theorem q11EdgeS005G036082P07LogH3_exact : hsum (q11EdgeS005G036082P07LogY ^ 2) 3 3 = q11EdgeS005G036082P07LogH3 := by
  have hBridge1 : q11EdgeS005G036082P07LogY = N3.frac (-105330374103) (994181253673) := by simp only [q11EdgeS005G036082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-105330374103 : Int) * (-105330374103 : Int) * (988396365154817975990929 : Int) = (11094487708677933054609 : Int) * 994181253673 * 994181253673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) = N3.frac (11094487708677933054609) (988396365154817975990929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P07LogY ^ 2) = (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) := pow_two q11EdgeS005G036082P07LogY
  have hBridge8 : (q11EdgeS005G036082P07LogY ^ 2) = N3.frac (11094487708677933054609) (988396365154817975990929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P07LogH3 = N3.frac (10840880829431715026388851607964401867243327715351) (75223407848146733131583673110379535857520751794157) := by simp only [q11EdgeS005G036082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P07LogH4 = N3.frac (10972210406081099133391700) (97851240150326979623101971) := by simp only [q11EdgeS005G036082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (97851240150326979623101971 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10746201121163819018797667587197076551074393113451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11094487708677933054609 : Int) * (10972210406081099133391700 : Int) * (10746201121163819018797667587197076551074393113451 : Int) = (13525672609699429655883431538189330881276371700 : Int) * 988396365154817975990929 * 97851240150326979623101971 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P07LogY ^ 2) * q11EdgeS005G036082P07LogH4) = N3.frac (13525672609699429655883431538189330881276371700) (10746201121163819018797667587197076551074393113451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10746201121163819018797667587197076551074393113451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (75223407848146733131583673110379535857520751794157 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10746201121163819018797667587197076551074393113451 + (13525672609699429655883431538189330881276371700 : Int) * 7) * (75223407848146733131583673110379535857520751794157 : Int) = (10840880829431715026388851607964401867243327715351 : Int) * 7 * 10746201121163819018797667587197076551074393113451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082P07LogY ^ 2) * q11EdgeS005G036082P07LogH4)) = N3.frac (10840880829431715026388851607964401867243327715351) (75223407848146733131583673110379535857520751794157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75223407848146733131583673110379535857520751794157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (75223407848146733131583673110379535857520751794157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10840880829431715026388851607964401867243327715351 : Int) * 75223407848146733131583673110379535857520751794157 = (10840880829431715026388851607964401867243327715351 : Int) * 75223407848146733131583673110379535857520751794157 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082P07LogY ^ 2) * q11EdgeS005G036082P07LogH4)) = q11EdgeS005G036082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P07LogY ^ 2) 3 2 q11EdgeS005G036082P07LogH4 q11EdgeS005G036082P07LogH3 q11EdgeS005G036082P07LogH4_exact hBridge32
theorem q11EdgeS005G036082P07LogH2_exact : hsum (q11EdgeS005G036082P07LogY ^ 2) 2 4 = q11EdgeS005G036082P07LogH2 := by
  have hBridge1 : q11EdgeS005G036082P07LogY = N3.frac (-105330374103) (994181253673) := by simp only [q11EdgeS005G036082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-105330374103 : Int) * (-105330374103 : Int) * (988396365154817975990929 : Int) = (11094487708677933054609 : Int) * 994181253673 * 994181253673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) = N3.frac (11094487708677933054609) (988396365154817975990929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P07LogY ^ 2) = (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) := pow_two q11EdgeS005G036082P07LogY
  have hBridge8 : (q11EdgeS005G036082P07LogY ^ 2) = N3.frac (11094487708677933054609) (988396365154817975990929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P07LogH2 = N3.frac (74951912987233500756277504246851856394473229197375397864620434290160215648) (371752714458333193820363051187503819706593289099542707201555923133536009265) := by simp only [q11EdgeS005G036082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P07LogH3 = N3.frac (10840880829431715026388851607964401867243327715351) (75223407848146733131583673110379535857520751794157) := by simp only [q11EdgeS005G036082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (75223407848146733131583673110379535857520751794157 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (74350542891666638764072610237500763941318657819908541440311184626707201853 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11094487708677933054609 : Int) * (10840880829431715026388851607964401867243327715351 : Int) * (74350542891666638764072610237500763941318657819908541440311184626707201853 : Int) = (120274019113372398440978801870218490630914275493371284861849932690602759 : Int) * 988396365154817975990929 * 75223407848146733131583673110379535857520751794157 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P07LogY ^ 2) * q11EdgeS005G036082P07LogH3) = N3.frac (120274019113372398440978801870218490630914275493371284861849932690602759) (74350542891666638764072610237500763941318657819908541440311184626707201853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (74350542891666638764072610237500763941318657819908541440311184626707201853 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (371752714458333193820363051187503819706593289099542707201555923133536009265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 74350542891666638764072610237500763941318657819908541440311184626707201853 + (120274019113372398440978801870218490630914275493371284861849932690602759 : Int) * 5) * (371752714458333193820363051187503819706593289099542707201555923133536009265 : Int) = (74951912987233500756277504246851856394473229197375397864620434290160215648 : Int) * 5 * 74350542891666638764072610237500763941318657819908541440311184626707201853 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082P07LogY ^ 2) * q11EdgeS005G036082P07LogH3)) = N3.frac (74951912987233500756277504246851856394473229197375397864620434290160215648) (371752714458333193820363051187503819706593289099542707201555923133536009265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (371752714458333193820363051187503819706593289099542707201555923133536009265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (371752714458333193820363051187503819706593289099542707201555923133536009265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (74951912987233500756277504246851856394473229197375397864620434290160215648 : Int) * 371752714458333193820363051187503819706593289099542707201555923133536009265 = (74951912987233500756277504246851856394473229197375397864620434290160215648 : Int) * 371752714458333193820363051187503819706593289099542707201555923133536009265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082P07LogY ^ 2) * q11EdgeS005G036082P07LogH3)) = q11EdgeS005G036082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P07LogY ^ 2) 2 3 q11EdgeS005G036082P07LogH3 q11EdgeS005G036082P07LogH2 q11EdgeS005G036082P07LogH3_exact hBridge32
theorem q11EdgeS005G036082P07LogH1_exact : hsum (q11EdgeS005G036082P07LogY ^ 2) 1 5 = q11EdgeS005G036082P07LogH1 := by
  have hBridge1 : q11EdgeS005G036082P07LogY = N3.frac (-105330374103) (994181253673) := by simp only [q11EdgeS005G036082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-105330374103 : Int) * (-105330374103 : Int) * (988396365154817975990929 : Int) = (11094487708677933054609 : Int) * 994181253673 * 994181253673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) = N3.frac (11094487708677933054609) (988396365154817975990929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P07LogY ^ 2) = (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) := pow_two q11EdgeS005G036082P07LogY
  have hBridge8 : (q11EdgeS005G036082P07LogY ^ 2) = N3.frac (11094487708677933054609) (988396365154817975990929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P07LogH1 = N3.frac (369933690939189755595619873281745449906156209169632241194310434673963460461630791833011006900922081) (1102317095121160426657380645906211450771504194303911924055878260495469883982357891871340727499871555) := by simp only [q11EdgeS005G036082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P07LogH2 = N3.frac (74951912987233500756277504246851856394473229197375397864620434290160215648) (371752714458333193820363051187503819706593289099542707201555923133536009265) := by simp only [q11EdgeS005G036082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (371752714458333193820363051187503819706593289099542707201555923133536009265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (367439031707053475552460215302070483590501398101303974685292753498489961327452630623780242499957185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11094487708677933054609 : Int) * (74951912987233500756277504246851856394473229197375397864620434290160215648 : Int) * (367439031707053475552460215302070483590501398101303974685292753498489961327452630623780242499957185 : Int) = (831553077378760014386552659891655438551603689442755503005893725157833044726053736410254800321632 : Int) * 988396365154817975990929 * 371752714458333193820363051187503819706593289099542707201555923133536009265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P07LogY ^ 2) * q11EdgeS005G036082P07LogH2) = N3.frac (831553077378760014386552659891655438551603689442755503005893725157833044726053736410254800321632) (367439031707053475552460215302070483590501398101303974685292753498489961327452630623780242499957185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (367439031707053475552460215302070483590501398101303974685292753498489961327452630623780242499957185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1102317095121160426657380645906211450771504194303911924055878260495469883982357891871340727499871555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 367439031707053475552460215302070483590501398101303974685292753498489961327452630623780242499957185 + (831553077378760014386552659891655438551603689442755503005893725157833044726053736410254800321632 : Int) * 3) * (1102317095121160426657380645906211450771504194303911924055878260495469883982357891871340727499871555 : Int) = (369933690939189755595619873281745449906156209169632241194310434673963460461630791833011006900922081 : Int) * 3 * 367439031707053475552460215302070483590501398101303974685292753498489961327452630623780242499957185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082P07LogY ^ 2) * q11EdgeS005G036082P07LogH2)) = N3.frac (369933690939189755595619873281745449906156209169632241194310434673963460461630791833011006900922081) (1102317095121160426657380645906211450771504194303911924055878260495469883982357891871340727499871555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1102317095121160426657380645906211450771504194303911924055878260495469883982357891871340727499871555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1102317095121160426657380645906211450771504194303911924055878260495469883982357891871340727499871555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (369933690939189755595619873281745449906156209169632241194310434673963460461630791833011006900922081 : Int) * 1102317095121160426657380645906211450771504194303911924055878260495469883982357891871340727499871555 = (369933690939189755595619873281745449906156209169632241194310434673963460461630791833011006900922081 : Int) * 1102317095121160426657380645906211450771504194303911924055878260495469883982357891871340727499871555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082P07LogY ^ 2) * q11EdgeS005G036082P07LogH2)) = q11EdgeS005G036082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P07LogY ^ 2) 1 4 q11EdgeS005G036082P07LogH2 q11EdgeS005G036082P07LogH1 q11EdgeS005G036082P07LogH2_exact hBridge32
theorem q11EdgeS005G036082P07LogH0_exact : hsum (q11EdgeS005G036082P07LogY ^ 2) 0 6 = q11EdgeS005G036082P07LogH0 := by
  have hBridge1 : q11EdgeS005G036082P07LogY = N3.frac (-105330374103) (994181253673) := by simp only [q11EdgeS005G036082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-105330374103 : Int) * (-105330374103 : Int) * (988396365154817975990929 : Int) = (11094487708677933054609 : Int) * 994181253673 * 994181253673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) = N3.frac (11094487708677933054609) (988396365154817975990929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P07LogY ^ 2) = (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) := pow_two q11EdgeS005G036082P07LogY
  have hBridge8 : (q11EdgeS005G036082P07LogY ^ 2) = N3.frac (11094487708677933054609) (988396365154817975990929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P07LogH0 = N3.frac (364543478284307801284299620017147620313379311014662451347589079017350661513118475594740845570504115364433612966304124015308) (363175403355257567285620848163866533231498144676564308261560062658103843474777599120281761315624146109876765888640448374865) := by simp only [q11EdgeS005G036082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P07LogH1 = N3.frac (369933690939189755595619873281745449906156209169632241194310434673963460461630791833011006900922081) (1102317095121160426657380645906211450771504194303911924055878260495469883982357891871340727499871555) := by simp only [q11EdgeS005G036082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1102317095121160426657380645906211450771504194303911924055878260495469883982357891871340727499871555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (363175403355257567285620848163866533231498144676564308261560062658103843474777599120281761315624146109876765888640448374865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11094487708677933054609 : Int) * (369933690939189755595619873281745449906156209169632241194310434673963460461630791833011006900922081 : Int) * (363175403355257567285620848163866533231498144676564308261560062658103843474777599120281761315624146109876765888640448374865 : Int) = (1368074929050233998678771853281087081881166338098143086029016359246818038340876474459084254879969254556847077663675640443 : Int) * 988396365154817975990929 * 1102317095121160426657380645906211450771504194303911924055878260495469883982357891871340727499871555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P07LogY ^ 2) * q11EdgeS005G036082P07LogH1) = N3.frac (1368074929050233998678771853281087081881166338098143086029016359246818038340876474459084254879969254556847077663675640443) (363175403355257567285620848163866533231498144676564308261560062658103843474777599120281761315624146109876765888640448374865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (363175403355257567285620848163866533231498144676564308261560062658103843474777599120281761315624146109876765888640448374865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (363175403355257567285620848163866533231498144676564308261560062658103843474777599120281761315624146109876765888640448374865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 363175403355257567285620848163866533231498144676564308261560062658103843474777599120281761315624146109876765888640448374865 + (1368074929050233998678771853281087081881166338098143086029016359246818038340876474459084254879969254556847077663675640443 : Int) * 1) * (363175403355257567285620848163866533231498144676564308261560062658103843474777599120281761315624146109876765888640448374865 : Int) = (364543478284307801284299620017147620313379311014662451347589079017350661513118475594740845570504115364433612966304124015308 : Int) * 1 * 363175403355257567285620848163866533231498144676564308261560062658103843474777599120281761315624146109876765888640448374865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082P07LogY ^ 2) * q11EdgeS005G036082P07LogH1)) = N3.frac (364543478284307801284299620017147620313379311014662451347589079017350661513118475594740845570504115364433612966304124015308) (363175403355257567285620848163866533231498144676564308261560062658103843474777599120281761315624146109876765888640448374865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363175403355257567285620848163866533231498144676564308261560062658103843474777599120281761315624146109876765888640448374865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (363175403355257567285620848163866533231498144676564308261560062658103843474777599120281761315624146109876765888640448374865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (364543478284307801284299620017147620313379311014662451347589079017350661513118475594740845570504115364433612966304124015308 : Int) * 363175403355257567285620848163866533231498144676564308261560062658103843474777599120281761315624146109876765888640448374865 = (364543478284307801284299620017147620313379311014662451347589079017350661513118475594740845570504115364433612966304124015308 : Int) * 363175403355257567285620848163866533231498144676564308261560062658103843474777599120281761315624146109876765888640448374865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082P07LogY ^ 2) * q11EdgeS005G036082P07LogH1)) = q11EdgeS005G036082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P07LogY ^ 2) 0 5 q11EdgeS005G036082P07LogH1 q11EdgeS005G036082P07LogH0 q11EdgeS005G036082P07LogH1_exact hBridge32
theorem q11EdgeS005G036082P07LogP0_exact : (q11EdgeS005G036082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G036082P07LogP0 := by
  have hBridge1 : q11EdgeS005G036082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G036082P07LogP1_exact : (q11EdgeS005G036082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G036082P07LogP1 := by
  have hBridge1 : q11EdgeS005G036082P07LogP1 = N3.frac (11094487708677933054609) (988396365154817975990929) := by simp only [q11EdgeS005G036082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P07LogY = N3.frac (-105330374103) (994181253673) := by simp only [q11EdgeS005G036082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-105330374103 : Int) * (-105330374103 : Int) * (988396365154817975990929 : Int) = (11094487708677933054609 : Int) * 994181253673 * 994181253673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) = N3.frac (11094487708677933054609) (988396365154817975990929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P07LogY ^ 2) = (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) := pow_two q11EdgeS005G036082P07LogY
  have hBridge10 : (q11EdgeS005G036082P07LogY ^ 2) = N3.frac (11094487708677933054609) (988396365154817975990929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (11094487708677933054609 : Int) * (988396365154817975990929 : Int) = (11094487708677933054609 : Int) * 1 * 988396365154817975990929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P07LogP0 * (q11EdgeS005G036082P07LogY ^ 2)) = N3.frac (11094487708677933054609) (988396365154817975990929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11094487708677933054609 : Int) * 988396365154817975990929 = (11094487708677933054609 : Int) * 988396365154817975990929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P07LogP0 * (q11EdgeS005G036082P07LogY ^ 2)) = q11EdgeS005G036082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P07LogY ^ 2) 0 q11EdgeS005G036082P07LogP0 q11EdgeS005G036082P07LogP1 q11EdgeS005G036082P07LogP0_exact hBridge19
theorem q11EdgeS005G036082P07LogP2_exact : (q11EdgeS005G036082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G036082P07LogP2 := by
  have hBridge1 : q11EdgeS005G036082P07LogP2 = N3.frac (123087657518005733146872479718875489376142881) (976927374651256274436151598836097868279490283041) := by simp only [q11EdgeS005G036082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P07LogP1 = N3.frac (11094487708677933054609) (988396365154817975990929) := by simp only [q11EdgeS005G036082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P07LogY = N3.frac (-105330374103) (994181253673) := by simp only [q11EdgeS005G036082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-105330374103 : Int) * (-105330374103 : Int) * (988396365154817975990929 : Int) = (11094487708677933054609 : Int) * 994181253673 * 994181253673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) = N3.frac (11094487708677933054609) (988396365154817975990929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P07LogY ^ 2) = (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) := pow_two q11EdgeS005G036082P07LogY
  have hBridge10 : (q11EdgeS005G036082P07LogY ^ 2) = N3.frac (11094487708677933054609) (988396365154817975990929) := hBridge9.trans hBridge8
  have hInt11 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (976927374651256274436151598836097868279490283041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11094487708677933054609 : Int) * (11094487708677933054609 : Int) * (976927374651256274436151598836097868279490283041 : Int) = (123087657518005733146872479718875489376142881 : Int) * 988396365154817975990929 * 988396365154817975990929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P07LogP1 * (q11EdgeS005G036082P07LogY ^ 2)) = N3.frac (123087657518005733146872479718875489376142881) (976927374651256274436151598836097868279490283041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (976927374651256274436151598836097868279490283041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (976927374651256274436151598836097868279490283041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (123087657518005733146872479718875489376142881 : Int) * 976927374651256274436151598836097868279490283041 = (123087657518005733146872479718875489376142881 : Int) * 976927374651256274436151598836097868279490283041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P07LogP1 * (q11EdgeS005G036082P07LogY ^ 2)) = q11EdgeS005G036082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P07LogY ^ 2) 1 q11EdgeS005G036082P07LogP1 q11EdgeS005G036082P07LogP2 q11EdgeS005G036082P07LogP1_exact hBridge19
theorem q11EdgeS005G036082P07LogP3_exact : (q11EdgeS005G036082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G036082P07LogP3 := by
  have hBridge1 : q11EdgeS005G036082P07LogP3 = N3.frac (1365594503423473586717352954974777194676917443813515019086759588529) (965591466125540763169774158928581349887255296362448590133911488658535089) := by simp only [q11EdgeS005G036082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P07LogP2 = N3.frac (123087657518005733146872479718875489376142881) (976927374651256274436151598836097868279490283041) := by simp only [q11EdgeS005G036082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P07LogY = N3.frac (-105330374103) (994181253673) := by simp only [q11EdgeS005G036082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-105330374103 : Int) * (-105330374103 : Int) * (988396365154817975990929 : Int) = (11094487708677933054609 : Int) * 994181253673 * 994181253673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) = N3.frac (11094487708677933054609) (988396365154817975990929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P07LogY ^ 2) = (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) := pow_two q11EdgeS005G036082P07LogY
  have hBridge10 : (q11EdgeS005G036082P07LogY ^ 2) = N3.frac (11094487708677933054609) (988396365154817975990929) := hBridge9.trans hBridge8
  have hInt11 : (976927374651256274436151598836097868279490283041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (965591466125540763169774158928581349887255296362448590133911488658535089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (123087657518005733146872479718875489376142881 : Int) * (11094487708677933054609 : Int) * (965591466125540763169774158928581349887255296362448590133911488658535089 : Int) = (1365594503423473586717352954974777194676917443813515019086759588529 : Int) * 976927374651256274436151598836097868279490283041 * 988396365154817975990929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P07LogP2 * (q11EdgeS005G036082P07LogY ^ 2)) = N3.frac (1365594503423473586717352954974777194676917443813515019086759588529) (965591466125540763169774158928581349887255296362448590133911488658535089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (965591466125540763169774158928581349887255296362448590133911488658535089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (965591466125540763169774158928581349887255296362448590133911488658535089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1365594503423473586717352954974777194676917443813515019086759588529 : Int) * 965591466125540763169774158928581349887255296362448590133911488658535089 = (1365594503423473586717352954974777194676917443813515019086759588529 : Int) * 965591466125540763169774158928581349887255296362448590133911488658535089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P07LogP2 * (q11EdgeS005G036082P07LogY ^ 2)) = q11EdgeS005G036082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P07LogY ^ 2) 2 q11EdgeS005G036082P07LogP2 q11EdgeS005G036082P07LogP3 q11EdgeS005G036082P07LogP2_exact hBridge19
theorem q11EdgeS005G036082P07LogP4_exact : (q11EdgeS005G036082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G036082P07LogP4 := by
  have hBridge1 : q11EdgeS005G036082P07LogP4 = N3.frac (15150571433269873279561480385781667374254626757856337521080052007132914166971084926980161) (954387095342996040396000559226157100235068566496893440741020138957116782668708131490338292207681) := by simp only [q11EdgeS005G036082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P07LogP3 = N3.frac (1365594503423473586717352954974777194676917443813515019086759588529) (965591466125540763169774158928581349887255296362448590133911488658535089) := by simp only [q11EdgeS005G036082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P07LogY = N3.frac (-105330374103) (994181253673) := by simp only [q11EdgeS005G036082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-105330374103 : Int) * (-105330374103 : Int) * (988396365154817975990929 : Int) = (11094487708677933054609 : Int) * 994181253673 * 994181253673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) = N3.frac (11094487708677933054609) (988396365154817975990929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P07LogY ^ 2) = (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) := pow_two q11EdgeS005G036082P07LogY
  have hBridge10 : (q11EdgeS005G036082P07LogY ^ 2) = N3.frac (11094487708677933054609) (988396365154817975990929) := hBridge9.trans hBridge8
  have hInt11 : (965591466125540763169774158928581349887255296362448590133911488658535089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (954387095342996040396000559226157100235068566496893440741020138957116782668708131490338292207681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1365594503423473586717352954974777194676917443813515019086759588529 : Int) * (11094487708677933054609 : Int) * (954387095342996040396000559226157100235068566496893440741020138957116782668708131490338292207681 : Int) = (15150571433269873279561480385781667374254626757856337521080052007132914166971084926980161 : Int) * 965591466125540763169774158928581349887255296362448590133911488658535089 * 988396365154817975990929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P07LogP3 * (q11EdgeS005G036082P07LogY ^ 2)) = N3.frac (15150571433269873279561480385781667374254626757856337521080052007132914166971084926980161) (954387095342996040396000559226157100235068566496893440741020138957116782668708131490338292207681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (954387095342996040396000559226157100235068566496893440741020138957116782668708131490338292207681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (954387095342996040396000559226157100235068566496893440741020138957116782668708131490338292207681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15150571433269873279561480385781667374254626757856337521080052007132914166971084926980161 : Int) * 954387095342996040396000559226157100235068566496893440741020138957116782668708131490338292207681 = (15150571433269873279561480385781667374254626757856337521080052007132914166971084926980161 : Int) * 954387095342996040396000559226157100235068566496893440741020138957116782668708131490338292207681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P07LogP3 * (q11EdgeS005G036082P07LogY ^ 2)) = q11EdgeS005G036082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P07LogY ^ 2) 3 q11EdgeS005G036082P07LogP3 q11EdgeS005G036082P07LogP4 q11EdgeS005G036082P07LogP3_exact hBridge19
theorem q11EdgeS005G036082P07LogP5_exact : (q11EdgeS005G036082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G036082P07LogP5 := by
  have hBridge1 : q11EdgeS005G036082P07LogP5 = N3.frac (168087828545859624517640992171805269661359597722346664580026560961591943133691959271283992036287406264672612049) (943312735987681992949664540685367618783112064094972229250805357553516476557863893818913665754867911973705885425040125649) := by simp only [q11EdgeS005G036082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P07LogP4 = N3.frac (15150571433269873279561480385781667374254626757856337521080052007132914166971084926980161) (954387095342996040396000559226157100235068566496893440741020138957116782668708131490338292207681) := by simp only [q11EdgeS005G036082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P07LogY = N3.frac (-105330374103) (994181253673) := by simp only [q11EdgeS005G036082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-105330374103 : Int) * (-105330374103 : Int) * (988396365154817975990929 : Int) = (11094487708677933054609 : Int) * 994181253673 * 994181253673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) = N3.frac (11094487708677933054609) (988396365154817975990929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P07LogY ^ 2) = (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) := pow_two q11EdgeS005G036082P07LogY
  have hBridge10 : (q11EdgeS005G036082P07LogY ^ 2) = N3.frac (11094487708677933054609) (988396365154817975990929) := hBridge9.trans hBridge8
  have hInt11 : (954387095342996040396000559226157100235068566496893440741020138957116782668708131490338292207681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (943312735987681992949664540685367618783112064094972229250805357553516476557863893818913665754867911973705885425040125649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15150571433269873279561480385781667374254626757856337521080052007132914166971084926980161 : Int) * (11094487708677933054609 : Int) * (943312735987681992949664540685367618783112064094972229250805357553516476557863893818913665754867911973705885425040125649 : Int) = (168087828545859624517640992171805269661359597722346664580026560961591943133691959271283992036287406264672612049 : Int) * 954387095342996040396000559226157100235068566496893440741020138957116782668708131490338292207681 * 988396365154817975990929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P07LogP4 * (q11EdgeS005G036082P07LogY ^ 2)) = N3.frac (168087828545859624517640992171805269661359597722346664580026560961591943133691959271283992036287406264672612049) (943312735987681992949664540685367618783112064094972229250805357553516476557863893818913665754867911973705885425040125649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (943312735987681992949664540685367618783112064094972229250805357553516476557863893818913665754867911973705885425040125649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (943312735987681992949664540685367618783112064094972229250805357553516476557863893818913665754867911973705885425040125649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (168087828545859624517640992171805269661359597722346664580026560961591943133691959271283992036287406264672612049 : Int) * 943312735987681992949664540685367618783112064094972229250805357553516476557863893818913665754867911973705885425040125649 = (168087828545859624517640992171805269661359597722346664580026560961591943133691959271283992036287406264672612049 : Int) * 943312735987681992949664540685367618783112064094972229250805357553516476557863893818913665754867911973705885425040125649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P07LogP4 * (q11EdgeS005G036082P07LogY ^ 2)) = q11EdgeS005G036082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P07LogY ^ 2) 4 q11EdgeS005G036082P07LogP4 q11EdgeS005G036082P07LogP5 q11EdgeS005G036082P07LogP4_exact hBridge19
theorem q11EdgeS005G036082P07LogP6_exact : (q11EdgeS005G036082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G036082P07LogP6 := by
  have hBridge1 : q11EdgeS005G036082P07LogP6 = N3.frac (1864848347780403413553151898695983934457444782885848334197793576280254625811625821129724500636204093177296440322730460303721388383841) (932366879454471335119482557234781033803765548046501589241826951503833167132258062000332222446603166120028669150269043741893991770073327444237921) := by simp only [q11EdgeS005G036082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P07LogP5 = N3.frac (168087828545859624517640992171805269661359597722346664580026560961591943133691959271283992036287406264672612049) (943312735987681992949664540685367618783112064094972229250805357553516476557863893818913665754867911973705885425040125649) := by simp only [q11EdgeS005G036082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P07LogY = N3.frac (-105330374103) (994181253673) := by simp only [q11EdgeS005G036082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-105330374103 : Int) * (-105330374103 : Int) * (988396365154817975990929 : Int) = (11094487708677933054609 : Int) * 994181253673 * 994181253673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) = N3.frac (11094487708677933054609) (988396365154817975990929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P07LogY ^ 2) = (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) := pow_two q11EdgeS005G036082P07LogY
  have hBridge10 : (q11EdgeS005G036082P07LogY ^ 2) = N3.frac (11094487708677933054609) (988396365154817975990929) := hBridge9.trans hBridge8
  have hInt11 : (943312735987681992949664540685367618783112064094972229250805357553516476557863893818913665754867911973705885425040125649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (932366879454471335119482557234781033803765548046501589241826951503833167132258062000332222446603166120028669150269043741893991770073327444237921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (168087828545859624517640992171805269661359597722346664580026560961591943133691959271283992036287406264672612049 : Int) * (11094487708677933054609 : Int) * (932366879454471335119482557234781033803765548046501589241826951503833167132258062000332222446603166120028669150269043741893991770073327444237921 : Int) = (1864848347780403413553151898695983934457444782885848334197793576280254625811625821129724500636204093177296440322730460303721388383841 : Int) * 943312735987681992949664540685367618783112064094972229250805357553516476557863893818913665754867911973705885425040125649 * 988396365154817975990929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P07LogP5 * (q11EdgeS005G036082P07LogY ^ 2)) = N3.frac (1864848347780403413553151898695983934457444782885848334197793576280254625811625821129724500636204093177296440322730460303721388383841) (932366879454471335119482557234781033803765548046501589241826951503833167132258062000332222446603166120028669150269043741893991770073327444237921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (932366879454471335119482557234781033803765548046501589241826951503833167132258062000332222446603166120028669150269043741893991770073327444237921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (932366879454471335119482557234781033803765548046501589241826951503833167132258062000332222446603166120028669150269043741893991770073327444237921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1864848347780403413553151898695983934457444782885848334197793576280254625811625821129724500636204093177296440322730460303721388383841 : Int) * 932366879454471335119482557234781033803765548046501589241826951503833167132258062000332222446603166120028669150269043741893991770073327444237921 = (1864848347780403413553151898695983934457444782885848334197793576280254625811625821129724500636204093177296440322730460303721388383841 : Int) * 932366879454471335119482557234781033803765548046501589241826951503833167132258062000332222446603166120028669150269043741893991770073327444237921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P07LogP5 * (q11EdgeS005G036082P07LogY ^ 2)) = q11EdgeS005G036082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P07LogY ^ 2) 5 q11EdgeS005G036082P07LogP5 q11EdgeS005G036082P07LogP6 q11EdgeS005G036082P07LogP5_exact hBridge19
def q11EdgeS005G036082P07LogPositive : QI := ⟨((528266163727 : Rat) / 1099511627776), ((264133081865 : Rat) / 549755813888)⟩
theorem q11EdgeS005G036082P07LogPositive_exact : logPos q11EdgeS005G036082P07LogArgument q11EdgeS005G036082P07LogK = q11EdgeS005G036082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G036082P07LogArgument q11EdgeS005G036082P07LogK q11EdgeS005G036082P07LogDown q11EdgeS005G036082P07LogUp q11EdgeS005G036082P07LogY q11EdgeS005G036082P07LogH0 q11EdgeS005G036082P07LogP6 q11EdgeS005G036082P07LogPositive
    q11EdgeS005G036082P07LogDown_exact q11EdgeS005G036082P07LogUp_exact q11EdgeS005G036082P07LogY_exact q11EdgeS005G036082P07LogH0_exact q11EdgeS005G036082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P07LogDown = N3.frac (444425439785) (549755813888) := by simp only [q11EdgeS005G036082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082P07LogUp = N3.frac (888850879571) (1099511627776) := by simp only [q11EdgeS005G036082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082P07LogY = N3.frac (-105330374103) (994181253673) := by simp only [q11EdgeS005G036082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G036082P07LogH0 = N3.frac (364543478284307801284299620017147620313379311014662451347589079017350661513118475594740845570504115364433612966304124015308) (363175403355257567285620848163866533231498144676564308261560062658103843474777599120281761315624146109876765888640448374865) := by simp only [q11EdgeS005G036082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082P07LogP6 = N3.frac (1864848347780403413553151898695983934457444782885848334197793576280254625811625821129724500636204093177296440322730460303721388383841) (932366879454471335119482557234781033803765548046501589241826951503833167132258062000332222446603166120028669150269043741893991770073327444237921) := by simp only [q11EdgeS005G036082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (444425439785 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G036082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (994181253673 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-105330374103 : Int) * 1 < (0 : Int) * 994181253673 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G036082P07LogY) = N3.frac (105330374103) (994181253673) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-105330374103) (994181253673))
  have hInt18 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (363175403355257567285620848163866533231498144676564308261560062658103843474777599120281761315624146109876765888640448374865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (361062177810927418839838686493698410147139141406520235089883814288222111878774154048258743385763767421987409118703282874860121162129145 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-105330374103 : Int) * (364543478284307801284299620017147620313379311014662451347589079017350661513118475594740845570504115364433612966304124015308 : Int) * (361062177810927418839838686493698410147139141406520235089883814288222111878774154048258743385763767421987409118703282874860121162129145 : Int) = (-38397500944494997303676662836746906122584444925314784518708594180014772805111293076555128683275748933636862634448724915804098138768724 : Int) * 994181253673 * 363175403355257567285620848163866533231498144676564308261560062658103843474777599120281761315624146109876765888640448374865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogH0) = N3.frac (-38397500944494997303676662836746906122584444925314784518708594180014772805111293076555128683275748933636862634448724915804098138768724) (361062177810927418839838686493698410147139141406520235089883814288222111878774154048258743385763767421987409118703282874860121162129145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (361062177810927418839838686493698410147139141406520235089883814288222111878774154048258743385763767421987409118703282874860121162129145 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (361062177810927418839838686493698410147139141406520235089883814288222111878774154048258743385763767421987409118703282874860121162129145 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-38397500944494997303676662836746906122584444925314784518708594180014772805111293076555128683275748933636862634448724915804098138768724 : Int) * (361062177810927418839838686493698410147139141406520235089883814288222111878774154048258743385763767421987409118703282874860121162129145 : Int) = (-76795001888989994607353325673493812245168889850629569037417188360029545610222586153110257366551497867273725268897449831608196277537448 : Int) * 1 * 361062177810927418839838686493698410147139141406520235089883814288222111878774154048258743385763767421987409118703282874860121162129145 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogH0)) = N3.frac (-76795001888989994607353325673493812245168889850629569037417188360029545610222586153110257366551497867273725268897449831608196277537448) (361062177810927418839838686493698410147139141406520235089883814288222111878774154048258743385763767421987409118703282874860121162129145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (932366879454471335119482557234781033803765548046501589241826951503833167132258062000332222446603166120028669150269043741893991770073327444237921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (926941673099229178274529281998730584386670624425036866094226408215000630764586458278851651054462246993541181490516217532559043769437845041651093299867133833 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (105330374103 : Int) * (1864848347780403413553151898695983934457444782885848334197793576280254625811625821129724500636204093177296440322730460303721388383841 : Int) * (926941673099229178274529281998730584386670624425036866094226408215000630764586458278851651054462246993541181490516217532559043769437845041651093299867133833 : Int) = (196425174117071341241811709964432745680080491314832016985572965786769486908834827746248443745336238640224503965323413438224364841552531090069623 : Int) * 994181253673 * 932366879454471335119482557234781033803765548046501589241826951503833167132258062000332222446603166120028669150269043741893991770073327444237921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G036082P07LogY) * q11EdgeS005G036082P07LogP6) = N3.frac (196425174117071341241811709964432745680080491314832016985572965786769486908834827746248443745336238640224503965323413438224364841552531090069623) (926941673099229178274529281998730584386670624425036866094226408215000630764586458278851651054462246993541181490516217532559043769437845041651093299867133833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (994181253673 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-105330374103 : Int) * (-105330374103 : Int) * (988396365154817975990929 : Int) = (11094487708677933054609 : Int) * 994181253673 * 994181253673 := by decide +kernel
  have hBridge37 : (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) = N3.frac (11094487708677933054609) (988396365154817975990929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G036082P07LogY ^ 2) = (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogY) := pow_two q11EdgeS005G036082P07LogY
  have hBridge39 : (q11EdgeS005G036082P07LogY ^ 2) = N3.frac (11094487708677933054609) (988396365154817975990929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 988396365154817975990929 - (11094487708677933054609 : Int) * 1) * (988396365154817975990929 : Int) = (977301877446140042936320 : Int) * 1 * 988396365154817975990929 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G036082P07LogY ^ 2)) = N3.frac (977301877446140042936320) (988396365154817975990929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (926941673099229178274529281998730584386670624425036866094226408215000630764586458278851651054462246993541181490516217532559043769437845041651093299867133833 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (988396365154817975990929 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (916536998050419254686202274585950100213912024553034347812319254686759880865084683905775444889627809609239589633136777402357062435190825313484621314932080640 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (977301877446140042936320 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (196425174117071341241811709964432745680080491314832016985572965786769486908834827746248443745336238640224503965323413438224364841552531090069623 : Int) * 988396365154817975990929 * (916536998050419254686202274585950100213912024553034347812319254686759880865084683905775444889627809609239589633136777402357062435190825313484621314932080640 : Int) = (196425174117071341241811709964432745680080491314832016985572965786769486908834827746248443745336238640224503965323413438224364841552531090069623 : Int) * 926941673099229178274529281998730584386670624425036866094226408215000630764586458278851651054462246993541181490516217532559043769437845041651093299867133833 * (977301877446140042936320 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G036082P07LogY) * q11EdgeS005G036082P07LogP6) / ((1 : Rat) - (q11EdgeS005G036082P07LogY ^ 2))) = N3.frac (196425174117071341241811709964432745680080491314832016985572965786769486908834827746248443745336238640224503965323413438224364841552531090069623) (916536998050419254686202274585950100213912024553034347812319254686759880865084683905775444889627809609239589633136777402357062435190825313484621314932080640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (916536998050419254686202274585950100213912024553034347812319254686759880865084683905775444889627809609239589633136777402357062435190825313484621314932080640 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (458268499025209627343101137292975050106956012276517173906159627343379940432542341952887722444813904804619794816568388701178531217595412656742310657466040320 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (196425174117071341241811709964432745680080491314832016985572965786769486908834827746248443745336238640224503965323413438224364841552531090069623 : Int) * (458268499025209627343101137292975050106956012276517173906159627343379940432542341952887722444813904804619794816568388701178531217595412656742310657466040320 : Int) = (196425174117071341241811709964432745680080491314832016985572965786769486908834827746248443745336238640224503965323413438224364841552531090069623 : Int) * 1 * 916536998050419254686202274585950100213912024553034347812319254686759880865084683905775444889627809609239589633136777402357062435190825313484621314932080640 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G036082P07LogY) * q11EdgeS005G036082P07LogP6) / ((1 : Rat) - (q11EdgeS005G036082P07LogY ^ 2)))) = N3.frac (196425174117071341241811709964432745680080491314832016985572965786769486908834827746248443745336238640224503965323413438224364841552531090069623) (458268499025209627343101137292975050106956012276517173906159627343379940432542341952887722444813904804619794816568388701178531217595412656742310657466040320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G036082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G036082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G036082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G036082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((888850879571 : Int) * 549755813888 - (444425439785 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G036082P07LogUp - q11EdgeS005G036082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (888850879570 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (444425439785 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (888850879570 : Int) = (1 : Int) * 1099511627776 * (444425439785 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082P07LogUp - q11EdgeS005G036082P07LogDown) / q11EdgeS005G036082P07LogDown) = N3.frac (1) (888850879570) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (361062177810927418839838686493698410147139141406520235089883814288222111878774154048258743385763767421987409118703282874860121162129145 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (458268499025209627343101137292975050106956012276517173906159627343379940432542341952887722444813904804619794816568388701178531217595412656742310657466040320 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (35286674424941141305418787571559078858235612945291822390774291305440255413305760330372354628250670669955724200875765929990746903754846774569157920624885104640 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-76795001888989994607353325673493812245168889850629569037417188360029545610222586153110257366551497867273725268897449831608196277537448 : Int) * 458268499025209627343101137292975050106956012276517173906159627343379940432542341952887722444813904804619794816568388701178531217595412656742310657466040320 - (196425174117071341241811709964432745680080491314832016985572965786769486908834827746248443745336238640224503965323413438224364841552531090069623 : Int) * 361062177810927418839838686493698410147139141406520235089883814288222111878774154048258743385763767421987409118703282874860121162129145) * (35286674424941141305418787571559078858235612945291822390774291305440255413305760330372354628250670669955724200875765929990746903754846774569157920624885104640 : Int) = (-7505189952474104018810519981605748484733102702360567852673110667113499995156341074519715109110930770355630831294668900904542718430982747025407849481603292107 : Int) * 361062177810927418839838686493698410147139141406520235089883814288222111878774154048258743385763767421987409118703282874860121162129145 * 458268499025209627343101137292975050106956012276517173906159627343379940432542341952887722444813904804619794816568388701178531217595412656742310657466040320 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P07LogY) * q11EdgeS005G036082P07LogP6) / ((1 : Rat) - (q11EdgeS005G036082P07LogY ^ 2))))) = N3.frac (-7505189952474104018810519981605748484733102702360567852673110667113499995156341074519715109110930770355630831294668900904542718430982747025407849481603292107) (35286674424941141305418787571559078858235612945291822390774291305440255413305760330372354628250670669955724200875765929990746903754846774569157920624885104640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G036082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (35286674424941141305418787571559078858235612945291822390774291305440255413305760330372354628250670669955724200875765929990746903754846774569157920624885104640 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (3365199511045564775983694798618228803466378492860014189793995981735253850298477204358325445962016169543812198722435563086580934882626225907245437681664000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-7505189952474104018810519981605748484733102702360567852673110667113499995156341074519715109110930770355630831294668900904542718430982747025407849481603292107 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 35286674424941141305418787571559078858235612945291822390774291305440255413305760330372354628250670669955724200875765929990746903754846774569157920624885104640) * (3365199511045564775983694798618228803466378492860014189793995981735253850298477204358325445962016169543812198722435563086580934882626225907245437681664000000000000000000000 : Int) = (1616827863360460049838317799846202615239350760136623047246268038722310155323974404243922618717170924451023475754379888263541864399524330241131026694655536148801663504383013 : Int) * 35286674424941141305418787571559078858235612945291822390774291305440255413305760330372354628250670669955724200875765929990746903754846774569157920624885104640 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P07LogY) * q11EdgeS005G036082P07LogP6) / ((1 : Rat) - (q11EdgeS005G036082P07LogY ^ 2))))) + ((q11EdgeS005G036082P07LogK : Rat) * L2.lo)) = N3.frac (1616827863360460049838317799846202615239350760136623047246268038722310155323974404243922618717170924451023475754379888263541864399524330241131026694655536148801663504383013) (3365199511045564775983694798618228803466378492860014189793995981735253850298477204358325445962016169543812198722435563086580934882626225907245437681664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (361062177810927418839838686493698410147139141406520235089883814288222111878774154048258743385763767421987409118703282874860121162129145 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (458268499025209627343101137292975050106956012276517173906159627343379940432542341952887722444813904804619794816568388701178531217595412656742310657466040320 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (7057334884988228261083757514311815771647122589058364478154858261088051082661152066074470925650134133991144840175153185998149380750969354913831584124977020928 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-76795001888989994607353325673493812245168889850629569037417188360029545610222586153110257366551497867273725268897449831608196277537448 : Int) * 458268499025209627343101137292975050106956012276517173906159627343379940432542341952887722444813904804619794816568388701178531217595412656742310657466040320 + (196425174117071341241811709964432745680080491314832016985572965786769486908834827746248443745336238640224503965323413438224364841552531090069623 : Int) * 361062177810927418839838686493698410147139141406520235089883814288222111878774154048258743385763767421987409118703282874860121162129145) * (7057334884988228261083757514311815771647122589058364478154858261088051082661152066074470925650134133991144840175153185998149380750969354913831584124977020928 : Int) = (-1501037990488770908399298199010901896279716011905167091402125307299544351685035714707150909127601702003769810108814865458776582552299238967961751938746514033 : Int) * 361062177810927418839838686493698410147139141406520235089883814288222111878774154048258743385763767421987409118703282874860121162129145 * 458268499025209627343101137292975050106956012276517173906159627343379940432542341952887722444813904804619794816568388701178531217595412656742310657466040320 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P07LogY) * q11EdgeS005G036082P07LogP6) / ((1 : Rat) - (q11EdgeS005G036082P07LogY ^ 2))))) = N3.frac (-1501037990488770908399298199010901896279716011905167091402125307299544351685035714707150909127601702003769810108814865458776582552299238967961751938746514033) (7057334884988228261083757514311815771647122589058364478154858261088051082661152066074470925650134133991144840175153185998149380750969354913831584124977020928) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7057334884988228261083757514311815771647122589058364478154858261088051082661152066074470925650134133991144840175153185998149380750969354913831584124977020928 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (888850879570 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (35286674424941141305418787571559078858235612945291822390774291305440255413305760330372354628250670669955724200875765929990746903754846774569157920624885104640 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1501037990488770908399298199010901896279716011905167091402125307299544351685035714707150909127601702003769810108814865458776582552299238967961751938746514033 : Int) * 888850879570 + (1 : Int) * 7057334884988228261083757514311815771647122589058364478154858261088051082661152066074470925650134133991144840175153185998149380750969354913831584124977020928) * (35286674424941141305418787571559078858235612945291822390774291305440255413305760330372354628250670669955724200875765929990746903754846774569157920624885104640 : Int) = (-7505189952404155335711166959589631365036185651035105033706881925915365723793302695430067810067900674918998511201759161764574681545486951167080639591244457013 : Int) * 7057334884988228261083757514311815771647122589058364478154858261088051082661152066074470925650134133991144840175153185998149380750969354913831584124977020928 * 888850879570 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P07LogY) * q11EdgeS005G036082P07LogP6) / ((1 : Rat) - (q11EdgeS005G036082P07LogY ^ 2))))) + ((q11EdgeS005G036082P07LogUp - q11EdgeS005G036082P07LogDown) / q11EdgeS005G036082P07LogDown)) = N3.frac (-7505189952404155335711166959589631365036185651035105033706881925915365723793302695430067810067900674918998511201759161764574681545486951167080639591244457013) (35286674424941141305418787571559078858235612945291822390774291305440255413305760330372354628250670669955724200875765929990746903754846774569157920624885104640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G036082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (35286674424941141305418787571559078858235612945291822390774291305440255413305760330372354628250670669955724200875765929990746903754846774569157920624885104640 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (3365199511045564775983694798618228803466378492860014189793995981735253850298477204358325445962016169543812198722435563086580934882626225907245437681664000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-7505189952404155335711166959589631365036185651035105033706881925915365723793302695430067810067900674918998511201759161764574681545486951167080639591244457013 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 35286674424941141305418787571559078858235612945291822390774291305440255413305760330372354628250670669955724200875765929990746903754846774569157920624885104640) * (3365199511045564775983694798618228803466378492860014189793995981735253850298477204358325445962016169543812198722435563086580934882626225907245437681664000000000000000000000 : Int) = (1616827863367130876095512289939534740045023962546083295985936346421840384296773006385788115777597241262299403748264967629264879334671764646297457815920344981787461188158427 : Int) * 35286674424941141305418787571559078858235612945291822390774291305440255413305760330372354628250670669955724200875765929990746903754846774569157920624885104640 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P07LogY) * q11EdgeS005G036082P07LogP6) / ((1 : Rat) - (q11EdgeS005G036082P07LogY ^ 2))))) + ((q11EdgeS005G036082P07LogUp - q11EdgeS005G036082P07LogDown) / q11EdgeS005G036082P07LogDown)) + ((q11EdgeS005G036082P07LogK : Rat) * L2.hi)) = N3.frac (1616827863367130876095512289939534740045023962546083295985936346421840384296773006385788115777597241262299403748264967629264879334671764646297457815920344981787461188158427) (3365199511045564775983694798618228803466378492860014189793995981735253850298477204358325445962016169543812198722435563086580934882626225907245437681664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3365199511045564775983694798618228803466378492860014189793995981735253850298477204358325445962016169543812198722435563086580934882626225907245437681664000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (528266163727 : Int) * 3365199511045564775983694798618228803466378492860014189793995981735253850298477204358325445962016169543812198722435563086580934882626225907245437681664000000000000000000000 ≤ (1616827863360460049838317799846202615239350760136623047246268038722310155323974404243922618717170924451023475754379888263541864399524330241131026694655536148801663504383013 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1616827863360460049838317799846202615239350760136623047246268038722310155323974404243922618717170924451023475754379888263541864399524330241131026694655536148801663504383013 : Int) * 1099511627776 < ((528266163727 : Int)+1) * 3365199511045564775983694798618228803466378492860014189793995981735253850298477204358325445962016169543812198722435563086580934882626225907245437681664000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P07LogY) * q11EdgeS005G036082P07LogP6) / ((1 : Rat) - (q11EdgeS005G036082P07LogY ^ 2))))) + ((q11EdgeS005G036082P07LogK : Rat) * L2.lo))) = N3.frac (528266163727) 1099511627776 := root129_rdn_cert (528266163727 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3365199511045564775983694798618228803466378492860014189793995981735253850298477204358325445962016169543812198722435563086580934882626225907245437681664000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((528266163730 : Int)-1) * 3365199511045564775983694798618228803466378492860014189793995981735253850298477204358325445962016169543812198722435563086580934882626225907245437681664000000000000000000000 < (1616827863367130876095512289939534740045023962546083295985936346421840384296773006385788115777597241262299403748264967629264879334671764646297457815920344981787461188158427 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1616827863367130876095512289939534740045023962546083295985936346421840384296773006385788115777597241262299403748264967629264879334671764646297457815920344981787461188158427 : Int) * 1099511627776 ≤ (528266163730 : Int) * 3365199511045564775983694798618228803466378492860014189793995981735253850298477204358325445962016169543812198722435563086580934882626225907245437681664000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P07LogY) * q11EdgeS005G036082P07LogP6) / ((1 : Rat) - (q11EdgeS005G036082P07LogY ^ 2))))) + ((q11EdgeS005G036082P07LogUp - q11EdgeS005G036082P07LogDown) / q11EdgeS005G036082P07LogDown)) + ((q11EdgeS005G036082P07LogK : Rat) * L2.hi))) = N3.frac (528266163730) 1099511627776 := root129_rup_cert (528266163730 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G036082P07LogPositive.lo = N3.frac (528266163727) (1099511627776) := by simp only [q11EdgeS005G036082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G036082P07LogPositive.hi = N3.frac (264133081865) (549755813888) := by simp only [q11EdgeS005G036082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (528266163727 : Int) * 1099511627776 = (528266163727 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P07LogY) * q11EdgeS005G036082P07LogP6) / ((1 : Rat) - (q11EdgeS005G036082P07LogY ^ 2))))) + ((q11EdgeS005G036082P07LogK : Rat) * L2.lo))) = q11EdgeS005G036082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (528266163730 : Int) * 549755813888 = (264133081865 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G036082P07LogY * q11EdgeS005G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P07LogY) * q11EdgeS005G036082P07LogP6) / ((1 : Rat) - (q11EdgeS005G036082P07LogY ^ 2))))) + ((q11EdgeS005G036082P07LogUp - q11EdgeS005G036082P07LogDown) / q11EdgeS005G036082P07LogDown)) + ((q11EdgeS005G036082P07LogK : Rat) * L2.hi))) = q11EdgeS005G036082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G036082P07LogValue : QI := ⟨((528266163727 : Rat) / 1099511627776), ((264133081865 : Rat) / 549755813888)⟩
theorem q11EdgeS005G036082P07LogValue_exact : logI q11EdgeS005G036082P07LogArgument = q11EdgeS005G036082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G036082P07LogArgument q11EdgeS005G036082P07LogK q11EdgeS005G036082P07LogPositive q11EdgeS005G036082P07LogValue q11EdgeS005G036082P07LogK_exact q11EdgeS005G036082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P07LogArgument = N3.frac (11655324683327009101918237973070546841750836569) (7208838574260676185806901545371070069156640625) := by simp only [q11EdgeS005G036082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (7208838574260676185806901545371070069156640625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 7208838574260676185806901545371070069156640625 < (11655324683327009101918237973070546841750836569 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G036082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082P07LogPositive.lo = N3.frac (528266163727) (1099511627776) := by simp only [q11EdgeS005G036082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G036082P07LogPositive.hi = N3.frac (264133081865) (549755813888) := by simp only [q11EdgeS005G036082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G036082P07LogValue.lo = N3.frac (528266163727) (1099511627776) := by simp only [q11EdgeS005G036082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G036082P07LogValue.hi = N3.frac (264133081865) (549755813888) := by simp only [q11EdgeS005G036082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (528266163727 : Int) * 1099511627776 = (528266163727 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082P07LogPositive.lo = q11EdgeS005G036082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (264133081865 : Int) * 549755813888 = (264133081865 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G036082P07LogPositive.hi = q11EdgeS005G036082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G036082P07AtanMagnitude : Rat := ((106672827423642415564837 : Rat) / 16620245869806250000000)
def q11EdgeS005G036082P07AtanReduced : Rat := ((16620245869806250000000 : Rat) / 106672827423642415564837)
def q11EdgeS005G036082P07AtanRatio : Rat := ((-40191843944417415564837 : Rat) / 443311555564375912259348)
def q11EdgeS005G036082P07AtanDown : Rat := ((-99684745873 : Rat) / 1099511627776)
def q11EdgeS005G036082P07AtanUp : Rat := ((-6230296617 : Rat) / 68719476736)
def q11EdgeS005G036082P07AtanIndex : Nat := 1
theorem q11EdgeS005G036082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G036082P07AtanArgument = q11EdgeS005G036082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G036082P07AtanArgument = N3.frac (-106672827423642415564837) (16620245869806250000000) := by simp only [q11EdgeS005G036082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (16620245869806250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-106672827423642415564837 : Int) * 1 < (0 : Int) * 16620245869806250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G036082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G036082P07AtanArgument) = N3.frac (106672827423642415564837) (16620245869806250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-106672827423642415564837) (16620245869806250000000))
  have hBridge8 : q11EdgeS005G036082P07AtanMagnitude = N3.frac (106672827423642415564837) (16620245869806250000000) := by simp only [q11EdgeS005G036082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16620245869806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16620245869806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (106672827423642415564837 : Int) * 16620245869806250000000 = (106672827423642415564837 : Int) * 16620245869806250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G036082P07AtanArgument) = q11EdgeS005G036082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G036082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G036082P07AtanMagnitude = q11EdgeS005G036082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G036082P07AtanMagnitude = N3.frac (106672827423642415564837) (16620245869806250000000) := by simp only [q11EdgeS005G036082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (16620245869806250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 16620245869806250000000 < (106672827423642415564837 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G036082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (16620245869806250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (106672827423642415564837 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (106672827423642415564837 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 16620245869806250000000 * (106672827423642415564837 : Int) = (16620245869806250000000 : Int) * 1 * (106672827423642415564837 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G036082P07AtanMagnitude) = N3.frac (16620245869806250000000) (106672827423642415564837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G036082P07AtanReduced = N3.frac (16620245869806250000000) (106672827423642415564837) := by simp only [q11EdgeS005G036082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (106672827423642415564837 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (106672827423642415564837 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (16620245869806250000000 : Int) * 106672827423642415564837 = (16620245869806250000000 : Int) * 106672827423642415564837 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G036082P07AtanMagnitude) = q11EdgeS005G036082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G036082P07AtanIndex_exact : atIdx q11EdgeS005G036082P07AtanReduced = q11EdgeS005G036082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G036082P07AtanReduced = N3.frac (16620245869806250000000) (106672827423642415564837) := by simp only [q11EdgeS005G036082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (106672827423642415564837 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 106672827423642415564837 ≤ (16620245869806250000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G036082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (106672827423642415564837 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (16620245869806250000000 : Int) * 8 < (3 : Int) * 106672827423642415564837 := by decide +kernel
  have hBridge25 : q11EdgeS005G036082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G036082P07AtanIndex]
theorem q11EdgeS005G036082P07AtanRatio_exact : (q11EdgeS005G036082P07AtanReduced - (q11EdgeS005G036082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G036082P07AtanReduced * ((q11EdgeS005G036082P07AtanIndex : Rat) / 4)) = q11EdgeS005G036082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G036082P07AtanReduced = N3.frac (16620245869806250000000) (106672827423642415564837) := by simp only [q11EdgeS005G036082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G036082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G036082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G036082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G036082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (106672827423642415564837 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (426691309694569662259348 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((16620245869806250000000 : Int) * 4 - (1 : Int) * 106672827423642415564837) * (426691309694569662259348 : Int) = (-40191843944417415564837 : Int) * 106672827423642415564837 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082P07AtanReduced - ((q11EdgeS005G036082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-40191843944417415564837) (426691309694569662259348) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (106672827423642415564837 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (106672827423642415564837 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16620245869806250000000 : Int) * (1 : Int) * (106672827423642415564837 : Int) = (4155061467451562500000 : Int) * 106672827423642415564837 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P07AtanReduced * ((q11EdgeS005G036082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (4155061467451562500000) (106672827423642415564837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (106672827423642415564837 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (106672827423642415564837 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 106672827423642415564837 + (4155061467451562500000 : Int) * 1) * (106672827423642415564837 : Int) = (110827888891093978064837 : Int) * 1 * 106672827423642415564837 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G036082P07AtanReduced * ((q11EdgeS005G036082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (110827888891093978064837) (106672827423642415564837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (426691309694569662259348 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (106672827423642415564837 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (443311555564375912259348 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (110827888891093978064837 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-40191843944417415564837 : Int) * 106672827423642415564837 * (443311555564375912259348 : Int) = (-40191843944417415564837 : Int) * 426691309694569662259348 * (110827888891093978064837 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G036082P07AtanReduced - ((q11EdgeS005G036082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082P07AtanReduced * ((q11EdgeS005G036082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-40191843944417415564837) (443311555564375912259348) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G036082P07AtanRatio = N3.frac (-40191843944417415564837) (443311555564375912259348) := by simp only [q11EdgeS005G036082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (443311555564375912259348 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (443311555564375912259348 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-40191843944417415564837 : Int) * 443311555564375912259348 = (-40191843944417415564837 : Int) * 443311555564375912259348 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G036082P07AtanReduced - ((q11EdgeS005G036082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082P07AtanReduced * ((q11EdgeS005G036082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G036082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G036082P07AtanDown_exact : rdn q11EdgeS005G036082P07AtanRatio = q11EdgeS005G036082P07AtanDown := by
  have hBridge1 : q11EdgeS005G036082P07AtanRatio = N3.frac (-40191843944417415564837) (443311555564375912259348) := by simp only [q11EdgeS005G036082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (443311555564375912259348 : Nat) := by decide +kernel
  have hInt3 : (-99684745873 : Int) * 443311555564375912259348 ≤ (-40191843944417415564837 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-40191843944417415564837 : Int) * 1099511627776 < ((-99684745873 : Int)+1) * 443311555564375912259348 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G036082P07AtanRatio) = N3.frac (-99684745873) 1099511627776 := root129_rdn_cert (-99684745873 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082P07AtanDown = N3.frac (-99684745873) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-99684745873 : Int) * 1099511627776 = (-99684745873 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G036082P07AtanRatio) = q11EdgeS005G036082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G036082P07AtanUp_exact : rup q11EdgeS005G036082P07AtanRatio = q11EdgeS005G036082P07AtanUp := by
  have hBridge1 : q11EdgeS005G036082P07AtanRatio = N3.frac (-40191843944417415564837) (443311555564375912259348) := by simp only [q11EdgeS005G036082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (443311555564375912259348 : Nat) := by decide +kernel
  have hInt3 : ((-99684745872 : Int)-1) * 443311555564375912259348 < (-40191843944417415564837 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-40191843944417415564837 : Int) * 1099511627776 ≤ (-99684745872 : Int) * 443311555564375912259348 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G036082P07AtanRatio) = N3.frac (-99684745872) 1099511627776 := root129_rup_cert (-99684745872 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082P07AtanUp = N3.frac (-6230296617) (68719476736) := by simp only [q11EdgeS005G036082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-99684745872 : Int) * 68719476736 = (-6230296617 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G036082P07AtanRatio) = q11EdgeS005G036082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G036082P07AtanH0 : Rat := ((8923100683011450439293206078161668158626087580604154664244881067454195907753679978760662231771656771794700065183362619156453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G036082P07AtanH1 : Rat := ((2454968838379687536963863048053767342105234617199721021336359220620589127533211713313599714192355003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G036082P07AtanH2 : Rat := ((1217281774987136407561825451282646259998646752380964282782164598595285749413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G036082P07AtanH3 : Rat := ((143769870124357262525222184302801786658742511820799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G036082P07AtanH4 : Rat := ((13208750578723039606978775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G036082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082P07AtanP1 : Rat := ((9937048559764590532129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G036082P07AtanP2 : Rat := ((98744934079119522972619643986043307381272641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G036082P07AtanP3 : Rat := ((981233204974964089436434452384032557217076747875060681071419182689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G036082P07AtanP4 : Rat := ((9750562006289660154345520020425574202971773713249743402901929981573246745896400775114881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G036082P07AtanP5 : Rat := ((96891808141496003766284688409397212124532650223813005405506975308008822016673456379676958016257413924896511649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G036082P07AtanP6 : Rat := ((962818602545439891475865239788155166860950473477417562500312116399284977657844172592373081464721108806229663651700202073964757270721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G036082P07AtanH6_exact : hsum (-q11EdgeS005G036082P07AtanDown ^ 2) 6 0 = q11EdgeS005G036082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G036082P07AtanDown = N3.frac (-99684745873) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99684745873 : Int) * (-99684745873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9937048559764590532129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P07AtanDown ^ 2) = (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) := pow_two q11EdgeS005G036082P07AtanDown
  have hBridge8 : (q11EdgeS005G036082P07AtanDown ^ 2) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P07AtanDown ^ 2)) = N3.frac (-9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G036082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G036082P07AtanH5_exact : hsum (-q11EdgeS005G036082P07AtanDown ^ 2) 5 1 = q11EdgeS005G036082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G036082P07AtanDown = N3.frac (-99684745873) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99684745873 : Int) * (-99684745873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9937048559764590532129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P07AtanDown ^ 2) = (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) := pow_two q11EdgeS005G036082P07AtanDown
  have hBridge8 : (q11EdgeS005G036082P07AtanDown ^ 2) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P07AtanDown ^ 2)) = N3.frac (-9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-9937048559764590532129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P07AtanDown ^ 2)) * q11EdgeS005G036082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082P07AtanDown ^ 2)) * q11EdgeS005G036082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082P07AtanDown ^ 2)) * q11EdgeS005G036082P07AtanH6)) = q11EdgeS005G036082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P07AtanDown ^ 2) 5 0 q11EdgeS005G036082P07AtanH6 q11EdgeS005G036082P07AtanH5 q11EdgeS005G036082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_988606998eacebbb : q11EdgeS005G036082P07AtanH4 = N3.frac (13208750578723039606978775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P07AtanH4_exact : hsum (-q11EdgeS005G036082P07AtanDown ^ 2) 4 2 = q11EdgeS005G036082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G036082P07AtanDown = N3.frac (-99684745873) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99684745873 : Int) * (-99684745873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9937048559764590532129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P07AtanDown ^ 2) = (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) := pow_two q11EdgeS005G036082P07AtanDown
  have hBridge8 : (q11EdgeS005G036082P07AtanDown ^ 2) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P07AtanDown ^ 2)) = N3.frac (-9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P07AtanH4 = N3.frac (13208750578723039606978775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_988606998eacebbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9937048559764590532129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9937048559764590532129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P07AtanDown ^ 2)) * q11EdgeS005G036082P07AtanH5) = N3.frac (-9937048559764590532129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9937048559764590532129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13208750578723039606978775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082P07AtanDown ^ 2)) * q11EdgeS005G036082P07AtanH5)) = N3.frac (13208750578723039606978775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13208750578723039606978775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13208750578723039606978775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082P07AtanDown ^ 2)) * q11EdgeS005G036082P07AtanH5)) = q11EdgeS005G036082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P07AtanDown ^ 2) 4 1 q11EdgeS005G036082P07AtanH5 q11EdgeS005G036082P07AtanH4 q11EdgeS005G036082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3bfd1e8df02bf972 : q11EdgeS005G036082P07AtanH3 = N3.frac (143769870124357262525222184302801786658742511820799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P07AtanH3_exact : hsum (-q11EdgeS005G036082P07AtanDown ^ 2) 3 3 = q11EdgeS005G036082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G036082P07AtanDown = N3.frac (-99684745873) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99684745873 : Int) * (-99684745873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9937048559764590532129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P07AtanDown ^ 2) = (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) := pow_two q11EdgeS005G036082P07AtanDown
  have hBridge8 : (q11EdgeS005G036082P07AtanDown ^ 2) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P07AtanDown ^ 2)) = N3.frac (-9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P07AtanH3 = N3.frac (143769870124357262525222184302801786658742511820799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3bfd1e8df02bf972
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P07AtanH4 = N3.frac (13208750578723039606978775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_988606998eacebbb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9937048559764590532129 : Int) * (13208750578723039606978775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-131255995914589482420373448015747469599258561975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P07AtanDown ^ 2)) * q11EdgeS005G036082P07AtanH4) = N3.frac (-131255995914589482420373448015747469599258561975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-131255995914589482420373448015747469599258561975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143769870124357262525222184302801786658742511820799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082P07AtanDown ^ 2)) * q11EdgeS005G036082P07AtanH4)) = N3.frac (143769870124357262525222184302801786658742511820799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143769870124357262525222184302801786658742511820799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143769870124357262525222184302801786658742511820799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082P07AtanDown ^ 2)) * q11EdgeS005G036082P07AtanH4)) = q11EdgeS005G036082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P07AtanDown ^ 2) 3 2 q11EdgeS005G036082P07AtanH4 q11EdgeS005G036082P07AtanH3 q11EdgeS005G036082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_636d732c7eca9686 : q11EdgeS005G036082P07AtanH2 = N3.frac (1217281774987136407561825451282646259998646752380964282782164598595285749413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P07AtanH2_exact : hsum (-q11EdgeS005G036082P07AtanDown ^ 2) 2 4 = q11EdgeS005G036082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G036082P07AtanDown = N3.frac (-99684745873) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99684745873 : Int) * (-99684745873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9937048559764590532129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P07AtanDown ^ 2) = (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) := pow_two q11EdgeS005G036082P07AtanDown
  have hBridge8 : (q11EdgeS005G036082P07AtanDown ^ 2) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P07AtanDown ^ 2)) = N3.frac (-9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P07AtanH2 = N3.frac (1217281774987136407561825451282646259998646752380964282782164598595285749413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_636d732c7eca9686
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P07AtanH3 = N3.frac (143769870124357262525222184302801786658742511820799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3bfd1e8df02bf972
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9937048559764590532129 : Int) * (143769870124357262525222184302801786658742511820799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1428648180856786567879943346439254293959917630767931039221699780099951071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P07AtanDown ^ 2)) * q11EdgeS005G036082P07AtanH3) = N3.frac (-1428648180856786567879943346439254293959917630767931039221699780099951071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1428648180856786567879943346439254293959917630767931039221699780099951071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217281774987136407561825451282646259998646752380964282782164598595285749413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082P07AtanDown ^ 2)) * q11EdgeS005G036082P07AtanH3)) = N3.frac (1217281774987136407561825451282646259998646752380964282782164598595285749413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217281774987136407561825451282646259998646752380964282782164598595285749413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217281774987136407561825451282646259998646752380964282782164598595285749413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082P07AtanDown ^ 2)) * q11EdgeS005G036082P07AtanH3)) = q11EdgeS005G036082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P07AtanDown ^ 2) 2 3 q11EdgeS005G036082P07AtanH3 q11EdgeS005G036082P07AtanH2 q11EdgeS005G036082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0201603891f1293c : q11EdgeS005G036082P07AtanH1 = N3.frac (2454968838379687536963863048053767342105234617199721021336359220620589127533211713313599714192355003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P07AtanH1_exact : hsum (-q11EdgeS005G036082P07AtanDown ^ 2) 1 5 = q11EdgeS005G036082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G036082P07AtanDown = N3.frac (-99684745873) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99684745873 : Int) * (-99684745873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9937048559764590532129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P07AtanDown ^ 2) = (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) := pow_two q11EdgeS005G036082P07AtanDown
  have hBridge8 : (q11EdgeS005G036082P07AtanDown ^ 2) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P07AtanDown ^ 2)) = N3.frac (-9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P07AtanH1 = N3.frac (2454968838379687536963863048053767342105234617199721021336359220620589127533211713313599714192355003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0201603891f1293c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P07AtanH2 = N3.frac (1217281774987136407561825451282646259998646752380964282782164598595285749413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_636d732c7eca9686
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9937048559764590532129 : Int) * (1217281774987136407561825451282646259998646752380964282782164598595285749413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12096188108963608202387022572065350260889106122212927952473836414074655743428121962921496219390277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P07AtanDown ^ 2)) * q11EdgeS005G036082P07AtanH2) = N3.frac (-12096188108963608202387022572065350260889106122212927952473836414074655743428121962921496219390277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12096188108963608202387022572065350260889106122212927952473836414074655743428121962921496219390277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454968838379687536963863048053767342105234617199721021336359220620589127533211713313599714192355003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082P07AtanDown ^ 2)) * q11EdgeS005G036082P07AtanH2)) = N3.frac (2454968838379687536963863048053767342105234617199721021336359220620589127533211713313599714192355003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454968838379687536963863048053767342105234617199721021336359220620589127533211713313599714192355003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454968838379687536963863048053767342105234617199721021336359220620589127533211713313599714192355003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082P07AtanDown ^ 2)) * q11EdgeS005G036082P07AtanH2)) = q11EdgeS005G036082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P07AtanDown ^ 2) 1 4 q11EdgeS005G036082P07AtanH2 q11EdgeS005G036082P07AtanH1 q11EdgeS005G036082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6c3db7a2d2873f21 : q11EdgeS005G036082P07AtanH0 = N3.frac (8923100683011450439293206078161668158626087580604154664244881067454195907753679978760662231771656771794700065183362619156453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P07AtanH0_exact : hsum (-q11EdgeS005G036082P07AtanDown ^ 2) 0 6 = q11EdgeS005G036082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G036082P07AtanDown = N3.frac (-99684745873) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99684745873 : Int) * (-99684745873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9937048559764590532129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P07AtanDown ^ 2) = (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) := pow_two q11EdgeS005G036082P07AtanDown
  have hBridge8 : (q11EdgeS005G036082P07AtanDown ^ 2) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P07AtanDown ^ 2)) = N3.frac (-9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P07AtanH0 = N3.frac (8923100683011450439293206078161668158626087580604154664244881067454195907753679978760662231771656771794700065183362619156453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c3db7a2d2873f21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P07AtanH1 = N3.frac (2454968838379687536963863048053767342105234617199721021336359220620589127533211713313599714192355003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0201603891f1293c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9937048559764590532129 : Int) * (2454968838379687536963863048053767342105234617199721021336359220620589127533211713313599714192355003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-24395144559687823864553852828767985926342991549104807713353602959148102534674760631058917344020814130704425702207445391387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P07AtanDown ^ 2)) * q11EdgeS005G036082P07AtanH1) = N3.frac (-24395144559687823864553852828767985926342991549104807713353602959148102534674760631058917344020814130704425702207445391387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-24395144559687823864553852828767985926342991549104807713353602959148102534674760631058917344020814130704425702207445391387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8923100683011450439293206078161668158626087580604154664244881067454195907753679978760662231771656771794700065183362619156453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082P07AtanDown ^ 2)) * q11EdgeS005G036082P07AtanH1)) = N3.frac (8923100683011450439293206078161668158626087580604154664244881067454195907753679978760662231771656771794700065183362619156453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8923100683011450439293206078161668158626087580604154664244881067454195907753679978760662231771656771794700065183362619156453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8923100683011450439293206078161668158626087580604154664244881067454195907753679978760662231771656771794700065183362619156453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082P07AtanDown ^ 2)) * q11EdgeS005G036082P07AtanH1)) = q11EdgeS005G036082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P07AtanDown ^ 2) 0 5 q11EdgeS005G036082P07AtanH1 q11EdgeS005G036082P07AtanH0 q11EdgeS005G036082P07AtanH1_exact hBridge33
theorem q11EdgeS005G036082P07AtanP0_exact : (q11EdgeS005G036082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G036082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G036082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fdfe03bdcab82e43 : q11EdgeS005G036082P07AtanP1 = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P07AtanP1_exact : (q11EdgeS005G036082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G036082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G036082P07AtanP1 = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fdfe03bdcab82e43
  have hBridge2 : q11EdgeS005G036082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P07AtanDown = N3.frac (-99684745873) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99684745873 : Int) * (-99684745873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9937048559764590532129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P07AtanDown ^ 2) = (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) := pow_two q11EdgeS005G036082P07AtanDown
  have hBridge10 : (q11EdgeS005G036082P07AtanDown ^ 2) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9937048559764590532129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9937048559764590532129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P07AtanP0 * (q11EdgeS005G036082P07AtanDown ^ 2)) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9937048559764590532129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9937048559764590532129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P07AtanP0 * (q11EdgeS005G036082P07AtanDown ^ 2)) = q11EdgeS005G036082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P07AtanDown ^ 2) 0 q11EdgeS005G036082P07AtanP0 q11EdgeS005G036082P07AtanP1 q11EdgeS005G036082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ad8bc93656803e9b : q11EdgeS005G036082P07AtanP2 = N3.frac (98744934079119522972619643986043307381272641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P07AtanP2_exact : (q11EdgeS005G036082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G036082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G036082P07AtanP2 = N3.frac (98744934079119522972619643986043307381272641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ad8bc93656803e9b
  have hBridge2 : q11EdgeS005G036082P07AtanP1 = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fdfe03bdcab82e43
  have hBridge3 : q11EdgeS005G036082P07AtanDown = N3.frac (-99684745873) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99684745873 : Int) * (-99684745873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9937048559764590532129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P07AtanDown ^ 2) = (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) := pow_two q11EdgeS005G036082P07AtanDown
  have hBridge10 : (q11EdgeS005G036082P07AtanDown ^ 2) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9937048559764590532129 : Int) * (9937048559764590532129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (98744934079119522972619643986043307381272641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P07AtanP1 * (q11EdgeS005G036082P07AtanDown ^ 2)) = N3.frac (98744934079119522972619643986043307381272641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98744934079119522972619643986043307381272641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (98744934079119522972619643986043307381272641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P07AtanP1 * (q11EdgeS005G036082P07AtanDown ^ 2)) = q11EdgeS005G036082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P07AtanDown ^ 2) 1 q11EdgeS005G036082P07AtanP1 q11EdgeS005G036082P07AtanP2 q11EdgeS005G036082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_136458606dd0d5e4 : q11EdgeS005G036082P07AtanP3 = N3.frac (981233204974964089436434452384032557217076747875060681071419182689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P07AtanP3_exact : (q11EdgeS005G036082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G036082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G036082P07AtanP3 = N3.frac (981233204974964089436434452384032557217076747875060681071419182689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_136458606dd0d5e4
  have hBridge2 : q11EdgeS005G036082P07AtanP2 = N3.frac (98744934079119522972619643986043307381272641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ad8bc93656803e9b
  have hBridge3 : q11EdgeS005G036082P07AtanDown = N3.frac (-99684745873) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99684745873 : Int) * (-99684745873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9937048559764590532129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P07AtanDown ^ 2) = (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) := pow_two q11EdgeS005G036082P07AtanDown
  have hBridge10 : (q11EdgeS005G036082P07AtanDown ^ 2) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98744934079119522972619643986043307381272641 : Int) * (9937048559764590532129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (981233204974964089436434452384032557217076747875060681071419182689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P07AtanP2 * (q11EdgeS005G036082P07AtanDown ^ 2)) = N3.frac (981233204974964089436434452384032557217076747875060681071419182689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (981233204974964089436434452384032557217076747875060681071419182689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (981233204974964089436434452384032557217076747875060681071419182689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P07AtanP2 * (q11EdgeS005G036082P07AtanDown ^ 2)) = q11EdgeS005G036082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P07AtanDown ^ 2) 2 q11EdgeS005G036082P07AtanP2 q11EdgeS005G036082P07AtanP3 q11EdgeS005G036082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_54a4e65bc45af115 : q11EdgeS005G036082P07AtanP4 = N3.frac (9750562006289660154345520020425574202971773713249743402901929981573246745896400775114881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P07AtanP4_exact : (q11EdgeS005G036082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G036082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G036082P07AtanP4 = N3.frac (9750562006289660154345520020425574202971773713249743402901929981573246745896400775114881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_54a4e65bc45af115
  have hBridge2 : q11EdgeS005G036082P07AtanP3 = N3.frac (981233204974964089436434452384032557217076747875060681071419182689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_136458606dd0d5e4
  have hBridge3 : q11EdgeS005G036082P07AtanDown = N3.frac (-99684745873) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99684745873 : Int) * (-99684745873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9937048559764590532129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P07AtanDown ^ 2) = (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) := pow_two q11EdgeS005G036082P07AtanDown
  have hBridge10 : (q11EdgeS005G036082P07AtanDown ^ 2) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (981233204974964089436434452384032557217076747875060681071419182689 : Int) * (9937048559764590532129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9750562006289660154345520020425574202971773713249743402901929981573246745896400775114881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P07AtanP3 * (q11EdgeS005G036082P07AtanDown ^ 2)) = N3.frac (9750562006289660154345520020425574202971773713249743402901929981573246745896400775114881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9750562006289660154345520020425574202971773713249743402901929981573246745896400775114881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9750562006289660154345520020425574202971773713249743402901929981573246745896400775114881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P07AtanP3 * (q11EdgeS005G036082P07AtanDown ^ 2)) = q11EdgeS005G036082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P07AtanDown ^ 2) 3 q11EdgeS005G036082P07AtanP3 q11EdgeS005G036082P07AtanP4 q11EdgeS005G036082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_883b2d68f372dad1 : q11EdgeS005G036082P07AtanP5 = N3.frac (96891808141496003766284688409397212124532650223813005405506975308008822016673456379676958016257413924896511649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P07AtanP5_exact : (q11EdgeS005G036082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G036082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G036082P07AtanP5 = N3.frac (96891808141496003766284688409397212124532650223813005405506975308008822016673456379676958016257413924896511649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_883b2d68f372dad1
  have hBridge2 : q11EdgeS005G036082P07AtanP4 = N3.frac (9750562006289660154345520020425574202971773713249743402901929981573246745896400775114881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_54a4e65bc45af115
  have hBridge3 : q11EdgeS005G036082P07AtanDown = N3.frac (-99684745873) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99684745873 : Int) * (-99684745873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9937048559764590532129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P07AtanDown ^ 2) = (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) := pow_two q11EdgeS005G036082P07AtanDown
  have hBridge10 : (q11EdgeS005G036082P07AtanDown ^ 2) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9750562006289660154345520020425574202971773713249743402901929981573246745896400775114881 : Int) * (9937048559764590532129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (96891808141496003766284688409397212124532650223813005405506975308008822016673456379676958016257413924896511649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P07AtanP4 * (q11EdgeS005G036082P07AtanDown ^ 2)) = N3.frac (96891808141496003766284688409397212124532650223813005405506975308008822016673456379676958016257413924896511649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96891808141496003766284688409397212124532650223813005405506975308008822016673456379676958016257413924896511649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (96891808141496003766284688409397212124532650223813005405506975308008822016673456379676958016257413924896511649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P07AtanP4 * (q11EdgeS005G036082P07AtanDown ^ 2)) = q11EdgeS005G036082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P07AtanDown ^ 2) 4 q11EdgeS005G036082P07AtanP4 q11EdgeS005G036082P07AtanP5 q11EdgeS005G036082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9bd251df5e160a94 : q11EdgeS005G036082P07AtanP6 = N3.frac (962818602545439891475865239788155166860950473477417562500312116399284977657844172592373081464721108806229663651700202073964757270721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G036082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P07AtanP6_exact : (q11EdgeS005G036082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G036082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G036082P07AtanP6 = N3.frac (962818602545439891475865239788155166860950473477417562500312116399284977657844172592373081464721108806229663651700202073964757270721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9bd251df5e160a94
  have hBridge2 : q11EdgeS005G036082P07AtanP5 = N3.frac (96891808141496003766284688409397212124532650223813005405506975308008822016673456379676958016257413924896511649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_883b2d68f372dad1
  have hBridge3 : q11EdgeS005G036082P07AtanDown = N3.frac (-99684745873) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99684745873 : Int) * (-99684745873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9937048559764590532129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P07AtanDown ^ 2) = (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanDown) := pow_two q11EdgeS005G036082P07AtanDown
  have hBridge10 : (q11EdgeS005G036082P07AtanDown ^ 2) = N3.frac (9937048559764590532129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96891808141496003766284688409397212124532650223813005405506975308008822016673456379676958016257413924896511649 : Int) * (9937048559764590532129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (962818602545439891475865239788155166860950473477417562500312116399284977657844172592373081464721108806229663651700202073964757270721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P07AtanP5 * (q11EdgeS005G036082P07AtanDown ^ 2)) = N3.frac (962818602545439891475865239788155166860950473477417562500312116399284977657844172592373081464721108806229663651700202073964757270721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (962818602545439891475865239788155166860950473477417562500312116399284977657844172592373081464721108806229663651700202073964757270721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (962818602545439891475865239788155166860950473477417562500312116399284977657844172592373081464721108806229663651700202073964757270721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P07AtanP5 * (q11EdgeS005G036082P07AtanDown ^ 2)) = q11EdgeS005G036082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P07AtanDown ^ 2) 5 q11EdgeS005G036082P07AtanP5 q11EdgeS005G036082P07AtanP6 q11EdgeS005G036082P07AtanP5_exact hBridge19
def q11EdgeS005G036082P07AtanSeries : QI := ⟨((-13979366943959220171037187775163624747103761942592480469732760675069181116421863587302174032226387148121476229469215735811621183140847194105054794904252645699417 : Rat) / (45045 * 2 ^ 520)), ((-13979366943817935877777128288677079495393115106508818167886021510282217886770440049881776360121974920399631584241422388939364091393712827384641090725627807600807 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G036082P07AtanShifted : QI := ⟨((2279031125005256230228652723859013191258842659917164667626431912192287963032719394799811129289008841472268289518266971695675110506218601058490419215321096588159822626508753399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2279031125018730150437515438348676178617127281878594612553517872378475556666141973987148095307738971151920059560818829386601605495018995304658161384517423255864156609393473033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G036082P07AtanPositive : QI := ⟨((20882341853441766779535453189516722278312305532053331945334264454294141597518559678621457852392148380334756766437034265023627609964713100102445610594097520887620763122752539127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20882341853455240699818040843972726120937962218961561492167149734962334117873119687646739991840402792676766987133996299093984950296776466047918448423848551320368688868268979721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G036082P07AtanValue : QI := ⟨((-1557164895187 : Rat) / 1099511627776), ((-1557164895185 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_88615112fd3da4e4 : q11EdgeS005G036082P07AtanSeries.lo = N3.frac (-13979366943959220171037187775163624747103761942592480469732760675069181116421863587302174032226387148121476229469215735811621183140847194105054794904252645699417) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14e7931065fd7a61 : q11EdgeS005G036082P07AtanSeries.hi = N3.frac (-13979366943817935877777128288677079495393115106508818167886021510282217886770440049881776360121974920399631584241422388939364091393712827384641090725627807600807) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P07AtanSeries_exact : atser q11EdgeS005G036082P07AtanRatio = q11EdgeS005G036082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G036082P07AtanRatio q11EdgeS005G036082P07AtanDown q11EdgeS005G036082P07AtanUp q11EdgeS005G036082P07AtanH0 q11EdgeS005G036082P07AtanP6 q11EdgeS005G036082P07AtanSeries
    q11EdgeS005G036082P07AtanDown_exact q11EdgeS005G036082P07AtanUp_exact q11EdgeS005G036082P07AtanH0_exact q11EdgeS005G036082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P07AtanDown = N3.frac (-99684745873) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082P07AtanUp = N3.frac (-6230296617) (68719476736) := by simp only [q11EdgeS005G036082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082P07AtanH0 = N3.frac (8923100683011450439293206078161668158626087580604154664244881067454195907753679978760662231771656771794700065183362619156453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c3db7a2d2873f21
  have hBridge7 : q11EdgeS005G036082P07AtanP6 = N3.frac (962818602545439891475865239788155166860950473477417562500312116399284977657844172592373081464721108806229663651700202073964757270721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9bd251df5e160a94
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-99684745873 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G036082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-99684745873 : Int) * (8923100683011450439293206078161668158626087580604154664244881067454195907753679978760662231771656771794700065183362619156453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-889497023985189165390077461636964865402397393300766561513238608650280490131982138963324652063346631860534230126060037838218698933068469 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanH0) = N3.frac (-889497023985189165390077461636964865402397393300766561513238608650280490131982138963324652063346631860534230126060037838218698933068469) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G036082P07AtanDown) = N3.frac (99684745873) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-99684745873) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (99684745873 : Int) * (962818602545439891475865239788155166860950473477417562500312116399284977657844172592373081464721108806229663651700202073964757270721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (95978327716539166516768325341076456164025759075835396322150707806445518796728679089904662243816650346167786420393999828125924378089951948484433 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G036082P07AtanDown) * q11EdgeS005G036082P07AtanP6) = N3.frac (95978327716539166516768325341076456164025759075835396322150707806445518796728679089904662243816650346167786420393999828125924378089951948484433) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (95978327716539166516768325341076456164025759075835396322150707806445518796728679089904662243816650346167786420393999828125924378089951948484433 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (95978327716539166516768325341076456164025759075835396322150707806445518796728679089904662243816650346167786420393999828125924378089951948484433 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G036082P07AtanDown) * q11EdgeS005G036082P07AtanP6) / (13 : Rat)) = N3.frac (95978327716539166516768325341076456164025759075835396322150707806445518796728679089904662243816650346167786420393999828125924378089951948484433) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-889497023985189165390077461636964865402397393300766561513238608650280490131982138963324652063346631860534230126060037838218698933068469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (95978327716539166516768325341076456164025759075835396322150707806445518796728679089904662243816650346167786420393999828125924378089951948484433 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13979366943959220171037187775163624747103761942592480469732760675069181116421863587302174032226387148121476229469215735811621183140847194105054794904252645699417 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanH0) - (((-q11EdgeS005G036082P07AtanDown) * q11EdgeS005G036082P07AtanP6) / (13 : Rat))) = N3.frac (-13979366943959220171037187775163624747103761942592480469732760675069181116421863587302174032226387148121476229469215735811621183140847194105054794904252645699417) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-889497023985189165390077461636964865402397393300766561513238608650280490131982138963324652063346631860534230126060037838218698933068469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (95978327716539166516768325341076456164025759075835396322150707806445518796728679089904662243816650346167786420393999828125924378089951948484433 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13979366943958555041226112158739663542609148282751263771222365135772668612016764919856912702480294108812126580082316793051727852722038281449114631537249648578727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanH0) + (((-q11EdgeS005G036082P07AtanDown) * q11EdgeS005G036082P07AtanP6) / (13 : Rat))) = N3.frac (-13979366943958555041226112158739663542609148282751263771222365135772668612016764919856912702480294108812126580082316793051727852722038281449114631537249648578727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-6230296617 : Int) * 1099511627776 - (-99684745873 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G036082P07AtanUp - q11EdgeS005G036082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-13979366943958555041226112158739663542609148282751263771222365135772668612016764919856912702480294108812126580082316793051727852722038281449114631537249648578727 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13979366943817935877777128288677079495393115106508818167886021510282217886770440049881776360121974920399631584241422388939364091393712827384641090725627807600807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanH0) + (((-q11EdgeS005G036082P07AtanDown) * q11EdgeS005G036082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G036082P07AtanUp - q11EdgeS005G036082P07AtanDown)) = N3.frac (-13979366943817935877777128288677079495393115106508818167886021510282217886770440049881776360121974920399631584241422388939364091393712827384641090725627807600807) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G036082P07AtanSeries.lo = N3.frac (-13979366943959220171037187775163624747103761942592480469732760675069181116421863587302174032226387148121476229469215735811621183140847194105054794904252645699417) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88615112fd3da4e4
  have hBridge53 : q11EdgeS005G036082P07AtanSeries.hi = N3.frac (-13979366943817935877777128288677079495393115106508818167886021510282217886770440049881776360121974920399631584241422388939364091393712827384641090725627807600807) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14e7931065fd7a61
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-13979366943959220171037187775163624747103761942592480469732760675069181116421863587302174032226387148121476229469215735811621183140847194105054794904252645699417 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13979366943959220171037187775163624747103761942592480469732760675069181116421863587302174032226387148121476229469215735811621183140847194105054794904252645699417 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanH0) - (((-q11EdgeS005G036082P07AtanDown) * q11EdgeS005G036082P07AtanP6) / (13 : Rat))) = q11EdgeS005G036082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-13979366943817935877777128288677079495393115106508818167886021510282217886770440049881776360121974920399631584241422388939364091393712827384641090725627807600807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13979366943817935877777128288677079495393115106508818167886021510282217886770440049881776360121974920399631584241422388939364091393712827384641090725627807600807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G036082P07AtanDown * q11EdgeS005G036082P07AtanH0) + (((-q11EdgeS005G036082P07AtanDown) * q11EdgeS005G036082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G036082P07AtanUp - q11EdgeS005G036082P07AtanDown)) = q11EdgeS005G036082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_86edd397af7e8d65 : q11EdgeS005G036082P07AtanShifted.lo = N3.frac (2279031125005256230228652723859013191258842659917164667626431912192287963032719394799811129289008841472268289518266971695675110506218601058490419215321096588159822626508753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c299660eb2732e51 : q11EdgeS005G036082P07AtanShifted.hi = N3.frac (2279031125018730150437515438348676178617127281878594612553517872378475556666141973987148095307738971151920059560818829386601605495018995304658161384517423255864156609393473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P07AtanShifted_exact : atanS q11EdgeS005G036082P07AtanReduced = q11EdgeS005G036082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G036082P07AtanReduced q11EdgeS005G036082P07AtanRatio q11EdgeS005G036082P07AtanIndex q11EdgeS005G036082P07AtanSeries q11EdgeS005G036082P07AtanShifted
    q11EdgeS005G036082P07AtanIndex_exact q11EdgeS005G036082P07AtanRatio_exact q11EdgeS005G036082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082P07AtanSeries.lo = N3.frac (-13979366943959220171037187775163624747103761942592480469732760675069181116421863587302174032226387148121476229469215735811621183140847194105054794904252645699417) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88615112fd3da4e4
  have hBridge9 : q11EdgeS005G036082P07AtanSeries.hi = N3.frac (-13979366943817935877777128288677079495393115106508818167886021510282217886770440049881776360121974920399631584241422388939364091393712827384641090725627807600807) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14e7931065fd7a61
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13979366943959220171037187775163624747103761942592480469732760675069181116421863587302174032226387148121476229469215735811621183140847194105054794904252645699417 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2279031125005256230228652723859013191258842659917164667626431912192287963032719394799811129289008841472268289518266971695675110506218601058490419215321096588159822626508753399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G036082P07AtanSeries.lo) = N3.frac (2279031125005256230228652723859013191258842659917164667626431912192287963032719394799811129289008841472268289518266971695675110506218601058490419215321096588159822626508753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13979366943817935877777128288677079495393115106508818167886021510282217886770440049881776360121974920399631584241422388939364091393712827384641090725627807600807 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2279031125018730150437515438348676178617127281878594612553517872378475556666141973987148095307738971151920059560818829386601605495018995304658161384517423255864156609393473033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G036082P07AtanSeries.hi) = N3.frac (2279031125018730150437515438348676178617127281878594612553517872378475556666141973987148095307738971151920059560818829386601605495018995304658161384517423255864156609393473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G036082P07AtanShifted.lo = N3.frac (2279031125005256230228652723859013191258842659917164667626431912192287963032719394799811129289008841472268289518266971695675110506218601058490419215321096588159822626508753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86edd397af7e8d65
  have hBridge21 : q11EdgeS005G036082P07AtanShifted.hi = N3.frac (2279031125018730150437515438348676178617127281878594612553517872378475556666141973987148095307738971151920059560818829386601605495018995304658161384517423255864156609393473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c299660eb2732e51
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2279031125005256230228652723859013191258842659917164667626431912192287963032719394799811129289008841472268289518266971695675110506218601058490419215321096588159822626508753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2279031125005256230228652723859013191258842659917164667626431912192287963032719394799811129289008841472268289518266971695675110506218601058490419215321096588159822626508753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G036082P07AtanSeries.lo) = q11EdgeS005G036082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2279031125018730150437515438348676178617127281878594612553517872378475556666141973987148095307738971151920059560818829386601605495018995304658161384517423255864156609393473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2279031125018730150437515438348676178617127281878594612553517872378475556666141973987148095307738971151920059560818829386601605495018995304658161384517423255864156609393473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G036082P07AtanSeries.hi) = q11EdgeS005G036082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G036082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1357c6fdf2db9eb4 : q11EdgeS005G036082P07AtanPositive.lo = N3.frac (20882341853441766779535453189516722278312305532053331945334264454294141597518559678621457852392148380334756766437034265023627609964713100102445610594097520887620763122752539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8a0d68077a1f8cc : q11EdgeS005G036082P07AtanPositive.hi = N3.frac (20882341853455240699818040843972726120937962218961561492167149734962334117873119687646739991840402792676766987133996299093984950296776466047918448423848551320368688868268979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P07AtanPositive_exact : atanP q11EdgeS005G036082P07AtanMagnitude = q11EdgeS005G036082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G036082P07AtanMagnitude q11EdgeS005G036082P07AtanReduced q11EdgeS005G036082P07AtanShifted q11EdgeS005G036082P07AtanPositive
    q11EdgeS005G036082P07AtanReduced_exact q11EdgeS005G036082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P07AtanMagnitude = N3.frac (106672827423642415564837) (16620245869806250000000) := by simp only [q11EdgeS005G036082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (16620245869806250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 16620245869806250000000 < (106672827423642415564837 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G036082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G036082P07AtanShifted.lo = N3.frac (2279031125005256230228652723859013191258842659917164667626431912192287963032719394799811129289008841472268289518266971695675110506218601058490419215321096588159822626508753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86edd397af7e8d65
  have hBridge24 : q11EdgeS005G036082P07AtanShifted.hi = N3.frac (2279031125018730150437515438348676178617127281878594612553517872378475556666141973987148095307738971151920059560818829386601605495018995304658161384517423255864156609393473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c299660eb2732e51
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2279031125018730150437515438348676178617127281878594612553517872378475556666141973987148095307738971151920059560818829386601605495018995304658161384517423255864156609393473033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20882341853441766779535453189516722278312305532053331945334264454294141597518559678621457852392148380334756766437034265023627609964713100102445610594097520887620763122752539127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082P07AtanShifted.hi) = N3.frac (20882341853441766779535453189516722278312305532053331945334264454294141597518559678621457852392148380334756766437034265023627609964713100102445610594097520887620763122752539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2279031125005256230228652723859013191258842659917164667626431912192287963032719394799811129289008841472268289518266971695675110506218601058490419215321096588159822626508753399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20882341853455240699818040843972726120937962218961561492167149734962334117873119687646739991840402792676766987133996299093984950296776466047918448423848551320368688868268979721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082P07AtanShifted.lo) = N3.frac (20882341853455240699818040843972726120937962218961561492167149734962334117873119687646739991840402792676766987133996299093984950296776466047918448423848551320368688868268979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G036082P07AtanPositive.lo = N3.frac (20882341853441766779535453189516722278312305532053331945334264454294141597518559678621457852392148380334756766437034265023627609964713100102445610594097520887620763122752539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1357c6fdf2db9eb4
  have hBridge46 : q11EdgeS005G036082P07AtanPositive.hi = N3.frac (20882341853455240699818040843972726120937962218961561492167149734962334117873119687646739991840402792676766987133996299093984950296776466047918448423848551320368688868268979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8a0d68077a1f8cc
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20882341853441766779535453189516722278312305532053331945334264454294141597518559678621457852392148380334756766437034265023627609964713100102445610594097520887620763122752539127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20882341853441766779535453189516722278312305532053331945334264454294141597518559678621457852392148380334756766437034265023627609964713100102445610594097520887620763122752539127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082P07AtanShifted.hi) = q11EdgeS005G036082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20882341853455240699818040843972726120937962218961561492167149734962334117873119687646739991840402792676766987133996299093984950296776466047918448423848551320368688868268979721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20882341853455240699818040843972726120937962218961561492167149734962334117873119687646739991840402792676766987133996299093984950296776466047918448423848551320368688868268979721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082P07AtanShifted.lo) = q11EdgeS005G036082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G036082P07AtanValue_exact : atanI q11EdgeS005G036082P07AtanArgument = q11EdgeS005G036082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G036082P07AtanArgument q11EdgeS005G036082P07AtanMagnitude q11EdgeS005G036082P07AtanPositive q11EdgeS005G036082P07AtanValue
    q11EdgeS005G036082P07AtanMagnitude_exact q11EdgeS005G036082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P07AtanArgument = N3.frac (-106672827423642415564837) (16620245869806250000000) := by simp only [q11EdgeS005G036082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (16620245869806250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-106672827423642415564837 : Int) * 1 < (0 : Int) * 16620245869806250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G036082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082P07AtanPositive.lo = N3.frac (20882341853441766779535453189516722278312305532053331945334264454294141597518559678621457852392148380334756766437034265023627609964713100102445610594097520887620763122752539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1357c6fdf2db9eb4
  have hBridge10 : q11EdgeS005G036082P07AtanPositive.hi = N3.frac (20882341853455240699818040843972726120937962218961561492167149734962334117873119687646739991840402792676766987133996299093984950296776466047918448423848551320368688868268979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8a0d68077a1f8cc
  have hBridge11 : (-q11EdgeS005G036082P07AtanPositive.hi) = N3.frac (-20882341853455240699818040843972726120937962218961561492167149734962334117873119687646739991840402792676766987133996299093984950296776466047918448423848551320368688868268979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (20882341853455240699818040843972726120937962218961561492167149734962334117873119687646739991840402792676766987133996299093984950296776466047918448423848551320368688868268979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1557164895187 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-20882341853455240699818040843972726120937962218961561492167149734962334117873119687646739991840402792676766987133996299093984950296776466047918448423848551320368688868268979721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3540488251852199395286830766731789880589398840094023242529511776488505840811857411388539656994764090618952700526166289279617244832157465882048151208152741986682871556555669504 rfl
  have hInt14 : (-20882341853455240699818040843972726120937962218961561492167149734962334117873119687646739991840402792676766987133996299093984950296776466047918448423848551320368688868268979721 : Int) * 1099511627776 < ((-1557164895187 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11204499741415971658187582222628130500570465256306962101697974191100528845092999121083150473887271185267216368126428050581401887278783287126670201318191450013317128443444330495 rfl
  have hBridge15 : (rdn (-q11EdgeS005G036082P07AtanPositive.hi)) = N3.frac (-1557164895187) 1099511627776 := root129_rdn_cert (-1557164895187 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G036082P07AtanPositive.lo) = N3.frac (-20882341853441766779535453189516722278312305532053331945334264454294141597518559678621457852392148380334756766437034265023627609964713100102445610594097520887620763122752539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (20882341853441766779535453189516722278312305532053331945334264454294141597518559678621457852392148380334756766437034265023627609964713100102445610594097520887620763122752539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1557164895185 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-20882341853441766779535453189516722278312305532053331945334264454294141597518559678621457852392148380334756766437034265023627609964713100102445610594097520887620763122752539127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3610232281016042202135022558818587142836192512177558292457008811689759342568217161326880962050691001278514930644142127915605968205621893056956430605794083127042802835100008447 rfl
  have hInt19 : (-20882341853441766779535453189516722278312305532053331945334264454294141597518559678621457852392148380334756766437034265023627609964713100102445610594097520887620763122752539127 : Int) * 1099511627776 ≤ (-1557164895185 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11134755712252128851339390430541333238323671584223427051770477155899275343336639371144809168831344274607654138008452211945413163905318859951761921920550108872957197164899991552 rfl
  have hBridge20 : (rup (-q11EdgeS005G036082P07AtanPositive.lo)) = N3.frac (-1557164895185) 1099511627776 := root129_rup_cert (-1557164895185 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G036082P07AtanValue.lo = N3.frac (-1557164895187) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G036082P07AtanValue.hi = N3.frac (-1557164895185) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1557164895187 : Int) * 1099511627776 = (-1557164895187 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G036082P07AtanPositive.hi)) = q11EdgeS005G036082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1557164895185 : Int) * 1099511627776 = (-1557164895185 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G036082P07AtanPositive.lo)) = q11EdgeS005G036082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G036082P07 : EV := ⟨⟨((744736090153 : Rat) / 1099511627776), ((186184022539 : Rat) / 274877906944)⟩, ⟨((528266163727 : Rat) / 2199023255552), ((264133081865 : Rat) / 1099511627776)⟩, ⟨((-1557164895187 : Rat) / 1099511627776), ((-1557164895185 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G036082P07AtU_exact : edge q11EdgeS005G036082P07U q11EdgeS005G036082Y = q11EdgeS005G036082P07 := by
  refine q11Edge082_exact q11EdgeS005G036082P07U q11EdgeS005G036082Y q11EdgeS005G036082P07LogArgument q11EdgeS005G036082P07AtanArgument q11EdgeS005G036082P07LogValue q11EdgeS005G036082P07AtanValue q11EdgeS005G036082P07
    q11EdgeS005G036082P07LogArgument_exact q11EdgeS005G036082P07AtanArgument_exact q11EdgeS005G036082P07LogValue_exact q11EdgeS005G036082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P07U = N3.frac (-106672827423642415564837) (84904879566846310825625) := by simp only [q11EdgeS005G036082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (84904879566846310825625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-106672827423642415564837 : Int) * 1 < (0 : Int) * 84904879566846310825625 := by decide +kernel
  have hBridge19 : q11EdgeS005G036082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (135847807306954097321 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 135847807306954097321 ≤ (26592393391690000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G036082P07LogValue.lo = N3.frac (528266163727) (1099511627776) := by simp only [q11EdgeS005G036082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G036082P07LogValue.hi = N3.frac (264133081865) (549755813888) := by simp only [q11EdgeS005G036082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (528266163727 : Int) * (2199023255552 : Int) = (528266163727 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P07LogValue.lo) = N3.frac (528266163727) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (264133081865 : Int) * (1099511627776 : Int) = (264133081865 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P07LogValue.hi) = N3.frac (264133081865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G036082P07AtanValue.lo = N3.frac (-1557164895187) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G036082P07AtanValue.hi = N3.frac (-1557164895185) (1099511627776) := by simp only [q11EdgeS005G036082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((264133081865 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-835378545911 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P07LogValue.hi) - (1 : Rat)) = N3.frac (-835378545911) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (84904879566846310825625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (93353902338668429018703394242560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-106672827423642415564837 : Int) * (-835378545911 : Int) * (93353902338668429018703394242560000 : Int) = (89112191461377445497777126801731507 : Int) * 84904879566846310825625 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P07LogValue.hi) - (1 : Rat))) = N3.frac (89112191461377445497777126801731507) (93353902338668429018703394242560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (26592393391690000000 : Int) * (-1557164895187 : Int) * (1166923779233355362733792428032 : Int) = (-323505792722987736615593984375 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G036082Y * q11EdgeS005G036082P07AtanValue.lo) = N3.frac (-323505792722987736615593984375) (1166923779233355362733792428032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (93353902338668429018703394242560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (93353902338668429018703394242560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((89112191461377445497777126801731507 : Int) * 1166923779233355362733792428032 + (-323505792722987736615593984375 : Int) * 93353902338668429018703394242560000) * (93353902338668429018703394242560000 : Int) = (63231728043538426568529608051731507 : Int) * 93353902338668429018703394242560000 * 1166923779233355362733792428032 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P07AtanValue.lo)) = N3.frac (63231728043538426568529608051731507) (93353902338668429018703394242560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((528266163727 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1670757091825 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1670757091825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (84904879566846310825625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-106672827423642415564837 : Int) * (-1670757091825 : Int) * (7468312187093474321496271539404800 : Int) = (7128975316922996379113007234006301 : Int) * 84904879566846310825625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P07LogValue.lo) - (1 : Rat))) = N3.frac (7128975316922996379113007234006301) (7468312187093474321496271539404800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (26592393391690000000 : Int) * (-1557164895185 : Int) * (1166923779233355362733792428032 : Int) = (-323505792722572230468848828125 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G036082Y * q11EdgeS005G036082P07AtanValue.hi) = N3.frac (-323505792722572230468848828125) (1166923779233355362733792428032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((7128975316922996379113007234006301 : Int) * 1166923779233355362733792428032 + (-323505792722572230468848828125 : Int) * 7468312187093474321496271539404800) * (7468312187093474321496271539404800 : Int) = (5058538243498534104112374734006301 : Int) * 7468312187093474321496271539404800 * 1166923779233355362733792428032 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P07AtanValue.hi)) = N3.frac (5058538243498534104112374734006301) (7468312187093474321496271539404800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (93353902338668429018703394242560000 : Nat) := by decide +kernel
  have hInt79 : (744736090153 : Int) * 93353902338668429018703394242560000 ≤ (63231728043538426568529608051731507 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (63231728043538426568529608051731507 : Int) * 1099511627776 < ((744736090153 : Int)+1) * 93353902338668429018703394242560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P07AtanValue.lo))) = N3.frac (744736090153) 1099511627776 := root129_rdn_cert (744736090153 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7468312187093474321496271539404800 : Nat) := by decide +kernel
  have hInt83 : ((744736090156 : Int)-1) * 7468312187093474321496271539404800 < (5058538243498534104112374734006301 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5058538243498534104112374734006301 : Int) * 1099511627776 ≤ (744736090156 : Int) * 7468312187093474321496271539404800 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P07AtanValue.hi))) = N3.frac (744736090156) 1099511627776 := root129_rup_cert (744736090156 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G036082P07.g.lo = N3.frac (744736090153) (1099511627776) := by simp only [q11EdgeS005G036082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (744736090153 : Int) * 1099511627776 = (744736090153 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P07AtanValue.lo))) = q11EdgeS005G036082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G036082P07.g.hi = N3.frac (186184022539) (274877906944) := by simp only [q11EdgeS005G036082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (744736090156 : Int) * 274877906944 = (186184022539 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P07AtanValue.hi))) = q11EdgeS005G036082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G036082P07.l.lo = N3.frac (528266163727) (2199023255552) := by simp only [q11EdgeS005G036082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (528266163727 : Int) * 2199023255552 = (528266163727 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P07LogValue.lo) = q11EdgeS005G036082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G036082P07.l.hi = N3.frac (264133081865) (1099511627776) := by simp only [q11EdgeS005G036082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (264133081865 : Int) * 1099511627776 = (264133081865 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P07LogValue.hi) = q11EdgeS005G036082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G036082P07.a.lo = N3.frac (-1557164895187) (1099511627776) := by simp only [q11EdgeS005G036082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1557164895187 : Int) * 1099511627776 = (-1557164895187 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G036082P07AtanValue.lo = q11EdgeS005G036082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G036082P07.a.hi = N3.frac (-1557164895185) (1099511627776) := by simp only [q11EdgeS005G036082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1557164895185 : Int) * 1099511627776 = (-1557164895185 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G036082P07AtanValue.hi = q11EdgeS005G036082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G036082P07_exact : edge (q11EdgeS005G036082X - pinnedEdge 7) q11EdgeS005G036082Y = q11EdgeS005G036082P07 := by
  rw [q11EdgeS005G036082P07U_exact]
  exact q11EdgeS005G036082P07AtU_exact

end Li2Lean.P0.Q11Data
end
