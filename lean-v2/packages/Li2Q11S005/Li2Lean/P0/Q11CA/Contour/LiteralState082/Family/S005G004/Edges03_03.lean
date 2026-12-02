/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G004.Coordinates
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

def q11EdgeS005G004082P03U : Rat := ((96293775300064948071 : Rat) / 133437306114467301250)
def q11EdgeS005G004082P03LogArgument : Rat := ((31933683700201740036560479735851926621041 : Rat) / 17805514663086052620883628055458251562500)
def q11EdgeS005G004082P03AtanArgument : Rat := ((96293775300064948071 : Rat) / 150536349559375000000)
theorem q11EdgeS005G004082P03U_exact : q11EdgeS005G004082X - pinnedEdge 3 = q11EdgeS005G004082P03U := by
  have hBridge1 : q11EdgeS005G004082X = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (133437306114467301250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((718768366486428045409 : Int) * 32 - (20 : Int) * 533749224457869205000) * (133437306114467301250 : Int) = (96293775300064948071 : Int) * 533749224457869205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082X - pinnedEdge 3) = N3.frac (96293775300064948071) (133437306114467301250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G004082P03U = N3.frac (96293775300064948071) (133437306114467301250) := by simp only [q11EdgeS005G004082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (133437306114467301250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (133437306114467301250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (96293775300064948071 : Int) * 133437306114467301250 = (96293775300064948071 : Int) * 133437306114467301250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G004082X - pinnedEdge 3) = q11EdgeS005G004082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G004082P03LogArgument_exact : q11EdgeS005G004082P03U ^ 2 + q11EdgeS005G004082Y ^ 2 = q11EdgeS005G004082P03LogArgument := by
  have hBridge1 : q11EdgeS005G004082P03U = N3.frac (96293775300064948071) (133437306114467301250) := by simp only [q11EdgeS005G004082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (133437306114467301250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (133437306114467301250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17805514663086052620883628055458251562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (96293775300064948071 : Int) * (96293775300064948071 : Int) * (17805514663086052620883628055458251562500 : Int) = (9272491161539398279910089110851926621041 : Int) * 133437306114467301250 * 133437306114467301250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P03U * q11EdgeS005G004082P03U) = N3.frac (9272491161539398279910089110851926621041) (17805514663086052620883628055458251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P03U ^ 2) = (q11EdgeS005G004082P03U * q11EdgeS005G004082P03U) := pow_two q11EdgeS005G004082P03U
  have hBridge8 : (q11EdgeS005G004082P03U ^ 2) = N3.frac (9272491161539398279910089110851926621041) (17805514663086052620883628055458251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11395529384375073677365521955493281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (120429079647500000 : Int) * (120429079647500000 : Int) * (11395529384375073677365521955493281 : Int) = (14503163224743898724256250000000000 : Int) * 106749844891573841 * 106749844891573841 := by decide +kernel
  have hBridge14 : (q11EdgeS005G004082Y * q11EdgeS005G004082Y) = N3.frac (14503163224743898724256250000000000) (11395529384375073677365521955493281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G004082Y ^ 2) = (q11EdgeS005G004082Y * q11EdgeS005G004082Y) := pow_two q11EdgeS005G004082Y
  have hBridge16 : (q11EdgeS005G004082Y ^ 2) = N3.frac (14503163224743898724256250000000000) (11395529384375073677365521955493281) := hBridge15.trans hBridge14
  have hInt17 : (17805514663086052620883628055458251562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11395529384375073677365521955493281 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (17805514663086052620883628055458251562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((9272491161539398279910089110851926621041 : Int) * 11395529384375073677365521955493281 + (14503163224743898724256250000000000 : Int) * 17805514663086052620883628055458251562500) * (17805514663086052620883628055458251562500 : Int) = (31933683700201740036560479735851926621041 : Int) * 17805514663086052620883628055458251562500 * 11395529384375073677365521955493281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G004082P03U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = N3.frac (31933683700201740036560479735851926621041) (17805514663086052620883628055458251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082P03LogArgument = N3.frac (31933683700201740036560479735851926621041) (17805514663086052620883628055458251562500) := by simp only [q11EdgeS005G004082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (17805514663086052620883628055458251562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (17805514663086052620883628055458251562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31933683700201740036560479735851926621041 : Int) * 17805514663086052620883628055458251562500 = (31933683700201740036560479735851926621041 : Int) * 17805514663086052620883628055458251562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G004082P03U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = q11EdgeS005G004082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G004082P03AtanArgument_exact : q11EdgeS005G004082P03U / q11EdgeS005G004082Y = q11EdgeS005G004082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G004082P03U = N3.frac (96293775300064948071) (133437306114467301250) := by simp only [q11EdgeS005G004082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (133437306114467301250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150536349559375000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (120429079647500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (96293775300064948071 : Int) * 106749844891573841 * (150536349559375000000 : Int) = (96293775300064948071 : Int) * 133437306114467301250 * (120429079647500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P03U / q11EdgeS005G004082Y) = N3.frac (96293775300064948071) (150536349559375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G004082P03AtanArgument = N3.frac (96293775300064948071) (150536349559375000000) := by simp only [q11EdgeS005G004082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (150536349559375000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (150536349559375000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (96293775300064948071 : Int) * 150536349559375000000 = (96293775300064948071 : Int) * 150536349559375000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082P03U / q11EdgeS005G004082Y) = q11EdgeS005G004082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G004082P03LogK : Int := 1
def q11EdgeS005G004082P03LogDown : Rat := ((492985701487 : Rat) / 549755813888)
def q11EdgeS005G004082P03LogUp : Rat := ((985971402975 : Rat) / 1099511627776)
def q11EdgeS005G004082P03LogY : Rat := ((-56770112401 : Rat) / 1042741515375)
theorem q11EdgeS005G004082P03LogK_exact : logRed q11EdgeS005G004082P03LogArgument = q11EdgeS005G004082P03LogK := by
  have hBridge1 : q11EdgeS005G004082P03LogArgument = N3.frac (31933683700201740036560479735851926621041) (17805514663086052620883628055458251562500) := by simp only [q11EdgeS005G004082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17805514663086052620883628055458251562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (3463736148180372497530334847084126919061 : Int) * 31933683700201740036560479735851926621041 + (-6212112183775327899200389583206021020913 : Int) * 17805514663086052620883628055458251562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G004082P03LogArgument.num = (31933683700201740036560479735851926621041 : Int) ∧ q11EdgeS005G004082P03LogArgument.den = (17805514663086052620883628055458251562500 : Nat) := N3.canonical hInt2 (3463736148180372497530334847084126919061) (-6212112183775327899200389583206021020913) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 31933683700201740036560479735851926621041 := by decide +kernel
  have hInt6 : (31933683700201740036560479735851926621041 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 31933683700201740036560479735851926621041 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 17805514663086052620883628055458251562500 := by decide +kernel
  have hInt9 : (17805514663086052620883628055458251562500 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 17805514663086052620883628055458251562500 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (17805514663086052620883628055458251562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (35611029326172105241767256110916503125000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (31933683700201740036560479735851926621041 : Int) * 1 * (35611029326172105241767256110916503125000 : Int) = (31933683700201740036560479735851926621041 : Int) * 17805514663086052620883628055458251562500 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P03LogArgument / pow2z (1 : Int)) = N3.frac (31933683700201740036560479735851926621041) (35611029326172105241767256110916503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (35611029326172105241767256110916503125000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (31933683700201740036560479735851926621041 : Int) * 3 ≤ (4 : Int) * 35611029326172105241767256110916503125000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G004082P03LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (35611029326172105241767256110916503125000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 35611029326172105241767256110916503125000 ≤ (31933683700201740036560479735851926621041 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G004082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 133 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G004082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G004082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 31933683700201740036560479735851926621041 : Int) - (Nat.log2 17805514663086052620883628055458251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G004082P03LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G004082P03LogDown_exact : rdn (q11EdgeS005G004082P03LogArgument / pow2z q11EdgeS005G004082P03LogK) = q11EdgeS005G004082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G004082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G004082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P03LogArgument = N3.frac (31933683700201740036560479735851926621041) (17805514663086052620883628055458251562500) := by simp only [q11EdgeS005G004082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (17805514663086052620883628055458251562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (35611029326172105241767256110916503125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31933683700201740036560479735851926621041 : Int) * 1 * (35611029326172105241767256110916503125000 : Int) = (31933683700201740036560479735851926621041 : Int) * 17805514663086052620883628055458251562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P03LogArgument / pow2z q11EdgeS005G004082P03LogK) = N3.frac (31933683700201740036560479735851926621041) (35611029326172105241767256110916503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (35611029326172105241767256110916503125000 : Nat) := by decide +kernel
  have hInt17 : (985971402974 : Int) * 35611029326172105241767256110916503125000 ≤ (31933683700201740036560479735851926621041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (31933683700201740036560479735851926621041 : Int) * 1099511627776 < ((985971402974 : Int)+1) * 35611029326172105241767256110916503125000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G004082P03LogArgument / pow2z q11EdgeS005G004082P03LogK)) = N3.frac (985971402974) 1099511627776 := root129_rdn_cert (985971402974 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082P03LogDown = N3.frac (492985701487) (549755813888) := by simp only [q11EdgeS005G004082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (985971402974 : Int) * 549755813888 = (492985701487 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G004082P03LogArgument / pow2z q11EdgeS005G004082P03LogK)) = q11EdgeS005G004082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082P03LogUp_exact : rup (q11EdgeS005G004082P03LogArgument / pow2z q11EdgeS005G004082P03LogK) = q11EdgeS005G004082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G004082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G004082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P03LogArgument = N3.frac (31933683700201740036560479735851926621041) (17805514663086052620883628055458251562500) := by simp only [q11EdgeS005G004082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (17805514663086052620883628055458251562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (35611029326172105241767256110916503125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31933683700201740036560479735851926621041 : Int) * 1 * (35611029326172105241767256110916503125000 : Int) = (31933683700201740036560479735851926621041 : Int) * 17805514663086052620883628055458251562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P03LogArgument / pow2z q11EdgeS005G004082P03LogK) = N3.frac (31933683700201740036560479735851926621041) (35611029326172105241767256110916503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (35611029326172105241767256110916503125000 : Nat) := by decide +kernel
  have hInt17 : ((985971402975 : Int)-1) * 35611029326172105241767256110916503125000 < (31933683700201740036560479735851926621041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (31933683700201740036560479735851926621041 : Int) * 1099511627776 ≤ (985971402975 : Int) * 35611029326172105241767256110916503125000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G004082P03LogArgument / pow2z q11EdgeS005G004082P03LogK)) = N3.frac (985971402975) 1099511627776 := root129_rup_cert (985971402975 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082P03LogUp = N3.frac (985971402975) (1099511627776) := by simp only [q11EdgeS005G004082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (985971402975 : Int) * 1099511627776 = (985971402975 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G004082P03LogArgument / pow2z q11EdgeS005G004082P03LogK)) = q11EdgeS005G004082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082P03LogY_exact : logCoordinate q11EdgeS005G004082P03LogDown = q11EdgeS005G004082P03LogY := by
  have hBridge1 : q11EdgeS005G004082P03LogDown = N3.frac (492985701487) (549755813888) := by simp only [q11EdgeS005G004082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((492985701487 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-56770112401 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082P03LogDown - (1 : Rat)) = N3.frac (-56770112401) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((492985701487 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1042741515375 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082P03LogDown + (1 : Rat)) = N3.frac (1042741515375) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-56770112401 : Int) * 549755813888 * (1042741515375 : Int) = (-56770112401 : Int) * 549755813888 * (1042741515375 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G004082P03LogDown - (1 : Rat)) / (q11EdgeS005G004082P03LogDown + (1 : Rat))) = N3.frac (-56770112401) (1042741515375) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G004082P03LogDown = ((q11EdgeS005G004082P03LogDown - (1 : Rat)) / (q11EdgeS005G004082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G004082P03LogDown = N3.frac (-56770112401) (1042741515375) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G004082P03LogY = N3.frac (-56770112401) (1042741515375) := by simp only [q11EdgeS005G004082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-56770112401 : Int) * 1042741515375 = (-56770112401 : Int) * 1042741515375 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G004082P03LogDown = q11EdgeS005G004082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G004082P03LogH0 : Rat := ((16733584286799108825868752837980165379893403730553042147969865821747694369987555371249612038876383627916109656836220495876 : Rat) / 16717038113441072783173055327894324908185269373875389952585219312855885047377452943183749909871400463394820690155029296875)
def q11EdgeS005G004082P03LogH1 : Rat := ((5134025979901919635160992015378640370646848663091030499322924515470610407748874839330892241054201 : Rat) / 15374677088082225487421708649480692510830111453383005023133682156541256062557917296886444091796875)
def q11EdgeS005G004082P03LogH2 : Rat := ((2834022527195294254412053863488259771937535812722992969558388508913183776 : Rat) / 14140106277124674540664962303952213047286114986914037820909801483154296875)
def q11EdgeS005G004082P03LogH3 : Rat := ((1862103370657175462106431958496566785524454259601 : Rat) / 13004670236838167530176513363750526291272216796875)
def q11EdgeS005G004082P03LogH4 : Rat := ((1332157128634473837906676 : Rat) / 11960408546752064975296875)
def q11EdgeS005G004082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082P03LogP1 : Rat := ((3222845662022173984801 : Rat) / 1087309867886551361390625)
def q11EdgeS005G004082P03LogP2 : Rat := ((10386734161215144905450805252125954979009601 : Rat) / 1182242748803469775470592123977320571933837890625)
def q11EdgeS005G004082P03LogP3 : Rat := ((33474841134049753692656339968045429019422245537843031166607074401 : Rat) / 1285464207011334049151360209450201186116919544264912529173618316650390625)
def q11EdgeS005G004082P03LogP4 : Rat := ((107884246535753679799068275364771184841941625946690463038587830435186213028506850179201 : Rat) / 1397697917098384135220155331770972046439101041216636820284880196049205096596174299716949462890625)
def q11EdgeS005G004082P03LogP5 : Rat := ((347694275948284498483915361900118641362351443823045977261755269487700757649704568740620724551659987100324001 : Rat) / 1519730737585552071197550484354029537107751761261399086598656301168716822488859358471249991806490951217710971832275390625)
def q11EdgeS005G004082P03LogP6 : Rat := ((1120564988949869399871004161206363687377731766078205974293551235607403702089665620603851038898009067982769281510616102460349508801 : Rat) / 1652418227507277878009033009894678996488518382114017708612662433933399055595976185286203832289851012415348234313048898489796556532382965087890625)
theorem q11EdgeS005G004082P03LogH6_exact : hsum (q11EdgeS005G004082P03LogY ^ 2) 6 0 = q11EdgeS005G004082P03LogH6 := by
  have hBridge1 : q11EdgeS005G004082P03LogY = N3.frac (-56770112401) (1042741515375) := by simp only [q11EdgeS005G004082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-56770112401 : Int) * (-56770112401 : Int) * (1087309867886551361390625 : Int) = (3222845662022173984801 : Int) * 1042741515375 * 1042741515375 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) = N3.frac (3222845662022173984801) (1087309867886551361390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P03LogY ^ 2) = (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) := pow_two q11EdgeS005G004082P03LogY
  have hBridge8 : (q11EdgeS005G004082P03LogY ^ 2) = N3.frac (3222845662022173984801) (1087309867886551361390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G004082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G004082P03LogH5_exact : hsum (q11EdgeS005G004082P03LogY ^ 2) 5 1 = q11EdgeS005G004082P03LogH5 := by
  have hBridge1 : q11EdgeS005G004082P03LogY = N3.frac (-56770112401) (1042741515375) := by simp only [q11EdgeS005G004082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-56770112401 : Int) * (-56770112401 : Int) * (1087309867886551361390625 : Int) = (3222845662022173984801 : Int) * 1042741515375 * 1042741515375 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) = N3.frac (3222845662022173984801) (1087309867886551361390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P03LogY ^ 2) = (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) := pow_two q11EdgeS005G004082P03LogY
  have hBridge8 : (q11EdgeS005G004082P03LogY ^ 2) = N3.frac (3222845662022173984801) (1087309867886551361390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3222845662022173984801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1087309867886551361390625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P03LogY ^ 2) * q11EdgeS005G004082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082P03LogY ^ 2) * q11EdgeS005G004082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082P03LogY ^ 2) * q11EdgeS005G004082P03LogH6)) = q11EdgeS005G004082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P03LogY ^ 2) 5 0 q11EdgeS005G004082P03LogH6 q11EdgeS005G004082P03LogH5 q11EdgeS005G004082P03LogH6_exact hBridge32
theorem q11EdgeS005G004082P03LogH4_exact : hsum (q11EdgeS005G004082P03LogY ^ 2) 4 2 = q11EdgeS005G004082P03LogH4 := by
  have hBridge1 : q11EdgeS005G004082P03LogY = N3.frac (-56770112401) (1042741515375) := by simp only [q11EdgeS005G004082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-56770112401 : Int) * (-56770112401 : Int) * (1087309867886551361390625 : Int) = (3222845662022173984801 : Int) * 1042741515375 * 1042741515375 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) = N3.frac (3222845662022173984801) (1087309867886551361390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P03LogY ^ 2) = (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) := pow_two q11EdgeS005G004082P03LogY
  have hBridge8 : (q11EdgeS005G004082P03LogY ^ 2) = N3.frac (3222845662022173984801) (1087309867886551361390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P03LogH4 = N3.frac (1332157128634473837906676) (11960408546752064975296875) := by simp only [q11EdgeS005G004082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11960408546752064975296875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3222845662022173984801 : Int) * (1 : Int) * (11960408546752064975296875 : Int) = (3222845662022173984801 : Int) * 1087309867886551361390625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P03LogY ^ 2) * q11EdgeS005G004082P03LogH5) = N3.frac (3222845662022173984801) (11960408546752064975296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11960408546752064975296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11960408546752064975296875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11960408546752064975296875 + (3222845662022173984801 : Int) * 9) * (11960408546752064975296875 : Int) = (1332157128634473837906676 : Int) * 9 * 11960408546752064975296875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082P03LogY ^ 2) * q11EdgeS005G004082P03LogH5)) = N3.frac (1332157128634473837906676) (11960408546752064975296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11960408546752064975296875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11960408546752064975296875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1332157128634473837906676 : Int) * 11960408546752064975296875 = (1332157128634473837906676 : Int) * 11960408546752064975296875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082P03LogY ^ 2) * q11EdgeS005G004082P03LogH5)) = q11EdgeS005G004082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P03LogY ^ 2) 4 1 q11EdgeS005G004082P03LogH5 q11EdgeS005G004082P03LogH4 q11EdgeS005G004082P03LogH5_exact hBridge32
theorem q11EdgeS005G004082P03LogH3_exact : hsum (q11EdgeS005G004082P03LogY ^ 2) 3 3 = q11EdgeS005G004082P03LogH3 := by
  have hBridge1 : q11EdgeS005G004082P03LogY = N3.frac (-56770112401) (1042741515375) := by simp only [q11EdgeS005G004082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-56770112401 : Int) * (-56770112401 : Int) * (1087309867886551361390625 : Int) = (3222845662022173984801 : Int) * 1042741515375 * 1042741515375 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) = N3.frac (3222845662022173984801) (1087309867886551361390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P03LogY ^ 2) = (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) := pow_two q11EdgeS005G004082P03LogY
  have hBridge8 : (q11EdgeS005G004082P03LogY ^ 2) = N3.frac (3222845662022173984801) (1087309867886551361390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P03LogH3 = N3.frac (1862103370657175462106431958496566785524454259601) (13004670236838167530176513363750526291272216796875) := by simp only [q11EdgeS005G004082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P03LogH4 = N3.frac (1332157128634473837906676) (11960408546752064975296875) := by simp only [q11EdgeS005G004082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11960408546752064975296875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13004670236838167530176513363750526291272216796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3222845662022173984801 : Int) * (1332157128634473837906676 : Int) * (13004670236838167530176513363750526291272216796875 : Int) = (4293336823151529224072906532205886771280431476 : Int) * 1087309867886551361390625 * 11960408546752064975296875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P03LogY ^ 2) * q11EdgeS005G004082P03LogH4) = N3.frac (4293336823151529224072906532205886771280431476) (13004670236838167530176513363750526291272216796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13004670236838167530176513363750526291272216796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13004670236838167530176513363750526291272216796875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13004670236838167530176513363750526291272216796875 + (4293336823151529224072906532205886771280431476 : Int) * 7) * (13004670236838167530176513363750526291272216796875 : Int) = (1862103370657175462106431958496566785524454259601 : Int) * 7 * 13004670236838167530176513363750526291272216796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082P03LogY ^ 2) * q11EdgeS005G004082P03LogH4)) = N3.frac (1862103370657175462106431958496566785524454259601) (13004670236838167530176513363750526291272216796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13004670236838167530176513363750526291272216796875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13004670236838167530176513363750526291272216796875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1862103370657175462106431958496566785524454259601 : Int) * 13004670236838167530176513363750526291272216796875 = (1862103370657175462106431958496566785524454259601 : Int) * 13004670236838167530176513363750526291272216796875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082P03LogY ^ 2) * q11EdgeS005G004082P03LogH4)) = q11EdgeS005G004082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P03LogY ^ 2) 3 2 q11EdgeS005G004082P03LogH4 q11EdgeS005G004082P03LogH3 q11EdgeS005G004082P03LogH4_exact hBridge32
theorem q11EdgeS005G004082P03LogH2_exact : hsum (q11EdgeS005G004082P03LogY ^ 2) 2 4 = q11EdgeS005G004082P03LogH2 := by
  have hBridge1 : q11EdgeS005G004082P03LogY = N3.frac (-56770112401) (1042741515375) := by simp only [q11EdgeS005G004082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-56770112401 : Int) * (-56770112401 : Int) * (1087309867886551361390625 : Int) = (3222845662022173984801 : Int) * 1042741515375 * 1042741515375 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) = N3.frac (3222845662022173984801) (1087309867886551361390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P03LogY ^ 2) = (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) := pow_two q11EdgeS005G004082P03LogY
  have hBridge8 : (q11EdgeS005G004082P03LogY ^ 2) = N3.frac (3222845662022173984801) (1087309867886551361390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P03LogH2 = N3.frac (2834022527195294254412053863488259771937535812722992969558388508913183776) (14140106277124674540664962303952213047286114986914037820909801483154296875) := by simp only [q11EdgeS005G004082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P03LogH3 = N3.frac (1862103370657175462106431958496566785524454259601) (13004670236838167530176513363750526291272216796875) := by simp only [q11EdgeS005G004082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13004670236838167530176513363750526291272216796875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14140106277124674540664962303952213047286114986914037820909801483154296875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3222845662022173984801 : Int) * (1862103370657175462106431958496566785524454259601 : Int) * (14140106277124674540664962303952213047286114986914037820909801483154296875 : Int) = (6001271770359346279061402697817162480312815340185405376428212282324401 : Int) * 1087309867886551361390625 * 13004670236838167530176513363750526291272216796875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P03LogY ^ 2) * q11EdgeS005G004082P03LogH3) = N3.frac (6001271770359346279061402697817162480312815340185405376428212282324401) (14140106277124674540664962303952213047286114986914037820909801483154296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14140106277124674540664962303952213047286114986914037820909801483154296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14140106277124674540664962303952213047286114986914037820909801483154296875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14140106277124674540664962303952213047286114986914037820909801483154296875 + (6001271770359346279061402697817162480312815340185405376428212282324401 : Int) * 5) * (14140106277124674540664962303952213047286114986914037820909801483154296875 : Int) = (2834022527195294254412053863488259771937535812722992969558388508913183776 : Int) * 5 * 14140106277124674540664962303952213047286114986914037820909801483154296875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082P03LogY ^ 2) * q11EdgeS005G004082P03LogH3)) = N3.frac (2834022527195294254412053863488259771937535812722992969558388508913183776) (14140106277124674540664962303952213047286114986914037820909801483154296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14140106277124674540664962303952213047286114986914037820909801483154296875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14140106277124674540664962303952213047286114986914037820909801483154296875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2834022527195294254412053863488259771937535812722992969558388508913183776 : Int) * 14140106277124674540664962303952213047286114986914037820909801483154296875 = (2834022527195294254412053863488259771937535812722992969558388508913183776 : Int) * 14140106277124674540664962303952213047286114986914037820909801483154296875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082P03LogY ^ 2) * q11EdgeS005G004082P03LogH3)) = q11EdgeS005G004082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P03LogY ^ 2) 2 3 q11EdgeS005G004082P03LogH3 q11EdgeS005G004082P03LogH2 q11EdgeS005G004082P03LogH3_exact hBridge32
theorem q11EdgeS005G004082P03LogH1_exact : hsum (q11EdgeS005G004082P03LogY ^ 2) 1 5 = q11EdgeS005G004082P03LogH1 := by
  have hBridge1 : q11EdgeS005G004082P03LogY = N3.frac (-56770112401) (1042741515375) := by simp only [q11EdgeS005G004082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-56770112401 : Int) * (-56770112401 : Int) * (1087309867886551361390625 : Int) = (3222845662022173984801 : Int) * 1042741515375 * 1042741515375 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) = N3.frac (3222845662022173984801) (1087309867886551361390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P03LogY ^ 2) = (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) := pow_two q11EdgeS005G004082P03LogY
  have hBridge8 : (q11EdgeS005G004082P03LogY ^ 2) = N3.frac (3222845662022173984801) (1087309867886551361390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P03LogH1 = N3.frac (5134025979901919635160992015378640370646848663091030499322924515470610407748874839330892241054201) (15374677088082225487421708649480692510830111453383005023133682156541256062557917296886444091796875) := by simp only [q11EdgeS005G004082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P03LogH2 = N3.frac (2834022527195294254412053863488259771937535812722992969558388508913183776) (14140106277124674540664962303952213047286114986914037820909801483154296875) := by simp only [q11EdgeS005G004082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14140106277124674540664962303952213047286114986914037820909801483154296875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15374677088082225487421708649480692510830111453383005023133682156541256062557917296886444091796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3222845662022173984801 : Int) * (2834022527195294254412053863488259771937535812722992969558388508913183776 : Int) * (15374677088082225487421708649480692510830111453383005023133682156541256062557917296886444091796875 : Int) = (9133617207844472687089132218409533703478178630028824945030463290191720229569073702077543788576 : Int) * 1087309867886551361390625 * 14140106277124674540664962303952213047286114986914037820909801483154296875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P03LogY ^ 2) * q11EdgeS005G004082P03LogH2) = N3.frac (9133617207844472687089132218409533703478178630028824945030463290191720229569073702077543788576) (15374677088082225487421708649480692510830111453383005023133682156541256062557917296886444091796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15374677088082225487421708649480692510830111453383005023133682156541256062557917296886444091796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15374677088082225487421708649480692510830111453383005023133682156541256062557917296886444091796875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15374677088082225487421708649480692510830111453383005023133682156541256062557917296886444091796875 + (9133617207844472687089132218409533703478178630028824945030463290191720229569073702077543788576 : Int) * 3) * (15374677088082225487421708649480692510830111453383005023133682156541256062557917296886444091796875 : Int) = (5134025979901919635160992015378640370646848663091030499322924515470610407748874839330892241054201 : Int) * 3 * 15374677088082225487421708649480692510830111453383005023133682156541256062557917296886444091796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082P03LogY ^ 2) * q11EdgeS005G004082P03LogH2)) = N3.frac (5134025979901919635160992015378640370646848663091030499322924515470610407748874839330892241054201) (15374677088082225487421708649480692510830111453383005023133682156541256062557917296886444091796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15374677088082225487421708649480692510830111453383005023133682156541256062557917296886444091796875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15374677088082225487421708649480692510830111453383005023133682156541256062557917296886444091796875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5134025979901919635160992015378640370646848663091030499322924515470610407748874839330892241054201 : Int) * 15374677088082225487421708649480692510830111453383005023133682156541256062557917296886444091796875 = (5134025979901919635160992015378640370646848663091030499322924515470610407748874839330892241054201 : Int) * 15374677088082225487421708649480692510830111453383005023133682156541256062557917296886444091796875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082P03LogY ^ 2) * q11EdgeS005G004082P03LogH2)) = q11EdgeS005G004082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P03LogY ^ 2) 1 4 q11EdgeS005G004082P03LogH2 q11EdgeS005G004082P03LogH1 q11EdgeS005G004082P03LogH2_exact hBridge32
theorem q11EdgeS005G004082P03LogH0_exact : hsum (q11EdgeS005G004082P03LogY ^ 2) 0 6 = q11EdgeS005G004082P03LogH0 := by
  have hBridge1 : q11EdgeS005G004082P03LogY = N3.frac (-56770112401) (1042741515375) := by simp only [q11EdgeS005G004082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-56770112401 : Int) * (-56770112401 : Int) * (1087309867886551361390625 : Int) = (3222845662022173984801 : Int) * 1042741515375 * 1042741515375 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) = N3.frac (3222845662022173984801) (1087309867886551361390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P03LogY ^ 2) = (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) := pow_two q11EdgeS005G004082P03LogY
  have hBridge8 : (q11EdgeS005G004082P03LogY ^ 2) = N3.frac (3222845662022173984801) (1087309867886551361390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P03LogH0 = N3.frac (16733584286799108825868752837980165379893403730553042147969865821747694369987555371249612038876383627916109656836220495876) (16717038113441072783173055327894324908185269373875389952585219312855885047377452943183749909871400463394820690155029296875) := by simp only [q11EdgeS005G004082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P03LogH1 = N3.frac (5134025979901919635160992015378640370646848663091030499322924515470610407748874839330892241054201) (15374677088082225487421708649480692510830111453383005023133682156541256062557917296886444091796875) := by simp only [q11EdgeS005G004082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15374677088082225487421708649480692510830111453383005023133682156541256062557917296886444091796875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16717038113441072783173055327894324908185269373875389952585219312855885047377452943183749909871400463394820690155029296875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3222845662022173984801 : Int) * (5134025979901919635160992015378640370646848663091030499322924515470610407748874839330892241054201 : Int) * (16717038113441072783173055327894324908185269373875389952585219312855885047377452943183749909871400463394820690155029296875 : Int) = (16546173358036042695697510085840471708134356677652195384646508891809322610102428065862129004983164521288966681191199001 : Int) * 1087309867886551361390625 * 15374677088082225487421708649480692510830111453383005023133682156541256062557917296886444091796875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P03LogY ^ 2) * q11EdgeS005G004082P03LogH1) = N3.frac (16546173358036042695697510085840471708134356677652195384646508891809322610102428065862129004983164521288966681191199001) (16717038113441072783173055327894324908185269373875389952585219312855885047377452943183749909871400463394820690155029296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16717038113441072783173055327894324908185269373875389952585219312855885047377452943183749909871400463394820690155029296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16717038113441072783173055327894324908185269373875389952585219312855885047377452943183749909871400463394820690155029296875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16717038113441072783173055327894324908185269373875389952585219312855885047377452943183749909871400463394820690155029296875 + (16546173358036042695697510085840471708134356677652195384646508891809322610102428065862129004983164521288966681191199001 : Int) * 1) * (16717038113441072783173055327894324908185269373875389952585219312855885047377452943183749909871400463394820690155029296875 : Int) = (16733584286799108825868752837980165379893403730553042147969865821747694369987555371249612038876383627916109656836220495876 : Int) * 1 * 16717038113441072783173055327894324908185269373875389952585219312855885047377452943183749909871400463394820690155029296875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082P03LogY ^ 2) * q11EdgeS005G004082P03LogH1)) = N3.frac (16733584286799108825868752837980165379893403730553042147969865821747694369987555371249612038876383627916109656836220495876) (16717038113441072783173055327894324908185269373875389952585219312855885047377452943183749909871400463394820690155029296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16717038113441072783173055327894324908185269373875389952585219312855885047377452943183749909871400463394820690155029296875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16717038113441072783173055327894324908185269373875389952585219312855885047377452943183749909871400463394820690155029296875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16733584286799108825868752837980165379893403730553042147969865821747694369987555371249612038876383627916109656836220495876 : Int) * 16717038113441072783173055327894324908185269373875389952585219312855885047377452943183749909871400463394820690155029296875 = (16733584286799108825868752837980165379893403730553042147969865821747694369987555371249612038876383627916109656836220495876 : Int) * 16717038113441072783173055327894324908185269373875389952585219312855885047377452943183749909871400463394820690155029296875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082P03LogY ^ 2) * q11EdgeS005G004082P03LogH1)) = q11EdgeS005G004082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P03LogY ^ 2) 0 5 q11EdgeS005G004082P03LogH1 q11EdgeS005G004082P03LogH0 q11EdgeS005G004082P03LogH1_exact hBridge32
theorem q11EdgeS005G004082P03LogP0_exact : (q11EdgeS005G004082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G004082P03LogP0 := by
  have hBridge1 : q11EdgeS005G004082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G004082P03LogP1_exact : (q11EdgeS005G004082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G004082P03LogP1 := by
  have hBridge1 : q11EdgeS005G004082P03LogP1 = N3.frac (3222845662022173984801) (1087309867886551361390625) := by simp only [q11EdgeS005G004082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P03LogY = N3.frac (-56770112401) (1042741515375) := by simp only [q11EdgeS005G004082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-56770112401 : Int) * (-56770112401 : Int) * (1087309867886551361390625 : Int) = (3222845662022173984801 : Int) * 1042741515375 * 1042741515375 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) = N3.frac (3222845662022173984801) (1087309867886551361390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P03LogY ^ 2) = (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) := pow_two q11EdgeS005G004082P03LogY
  have hBridge10 : (q11EdgeS005G004082P03LogY ^ 2) = N3.frac (3222845662022173984801) (1087309867886551361390625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3222845662022173984801 : Int) * (1087309867886551361390625 : Int) = (3222845662022173984801 : Int) * 1 * 1087309867886551361390625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P03LogP0 * (q11EdgeS005G004082P03LogY ^ 2)) = N3.frac (3222845662022173984801) (1087309867886551361390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3222845662022173984801 : Int) * 1087309867886551361390625 = (3222845662022173984801 : Int) * 1087309867886551361390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P03LogP0 * (q11EdgeS005G004082P03LogY ^ 2)) = q11EdgeS005G004082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P03LogY ^ 2) 0 q11EdgeS005G004082P03LogP0 q11EdgeS005G004082P03LogP1 q11EdgeS005G004082P03LogP0_exact hBridge19
theorem q11EdgeS005G004082P03LogP2_exact : (q11EdgeS005G004082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G004082P03LogP2 := by
  have hBridge1 : q11EdgeS005G004082P03LogP2 = N3.frac (10386734161215144905450805252125954979009601) (1182242748803469775470592123977320571933837890625) := by simp only [q11EdgeS005G004082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P03LogP1 = N3.frac (3222845662022173984801) (1087309867886551361390625) := by simp only [q11EdgeS005G004082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P03LogY = N3.frac (-56770112401) (1042741515375) := by simp only [q11EdgeS005G004082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-56770112401 : Int) * (-56770112401 : Int) * (1087309867886551361390625 : Int) = (3222845662022173984801 : Int) * 1042741515375 * 1042741515375 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) = N3.frac (3222845662022173984801) (1087309867886551361390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P03LogY ^ 2) = (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) := pow_two q11EdgeS005G004082P03LogY
  have hBridge10 : (q11EdgeS005G004082P03LogY ^ 2) = N3.frac (3222845662022173984801) (1087309867886551361390625) := hBridge9.trans hBridge8
  have hInt11 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1182242748803469775470592123977320571933837890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3222845662022173984801 : Int) * (3222845662022173984801 : Int) * (1182242748803469775470592123977320571933837890625 : Int) = (10386734161215144905450805252125954979009601 : Int) * 1087309867886551361390625 * 1087309867886551361390625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P03LogP1 * (q11EdgeS005G004082P03LogY ^ 2)) = N3.frac (10386734161215144905450805252125954979009601) (1182242748803469775470592123977320571933837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1182242748803469775470592123977320571933837890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1182242748803469775470592123977320571933837890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10386734161215144905450805252125954979009601 : Int) * 1182242748803469775470592123977320571933837890625 = (10386734161215144905450805252125954979009601 : Int) * 1182242748803469775470592123977320571933837890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P03LogP1 * (q11EdgeS005G004082P03LogY ^ 2)) = q11EdgeS005G004082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P03LogY ^ 2) 1 q11EdgeS005G004082P03LogP1 q11EdgeS005G004082P03LogP2 q11EdgeS005G004082P03LogP1_exact hBridge19
theorem q11EdgeS005G004082P03LogP3_exact : (q11EdgeS005G004082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G004082P03LogP3 := by
  have hBridge1 : q11EdgeS005G004082P03LogP3 = N3.frac (33474841134049753692656339968045429019422245537843031166607074401) (1285464207011334049151360209450201186116919544264912529173618316650390625) := by simp only [q11EdgeS005G004082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P03LogP2 = N3.frac (10386734161215144905450805252125954979009601) (1182242748803469775470592123977320571933837890625) := by simp only [q11EdgeS005G004082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P03LogY = N3.frac (-56770112401) (1042741515375) := by simp only [q11EdgeS005G004082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-56770112401 : Int) * (-56770112401 : Int) * (1087309867886551361390625 : Int) = (3222845662022173984801 : Int) * 1042741515375 * 1042741515375 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) = N3.frac (3222845662022173984801) (1087309867886551361390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P03LogY ^ 2) = (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) := pow_two q11EdgeS005G004082P03LogY
  have hBridge10 : (q11EdgeS005G004082P03LogY ^ 2) = N3.frac (3222845662022173984801) (1087309867886551361390625) := hBridge9.trans hBridge8
  have hInt11 : (1182242748803469775470592123977320571933837890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1285464207011334049151360209450201186116919544264912529173618316650390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10386734161215144905450805252125954979009601 : Int) * (3222845662022173984801 : Int) * (1285464207011334049151360209450201186116919544264912529173618316650390625 : Int) = (33474841134049753692656339968045429019422245537843031166607074401 : Int) * 1182242748803469775470592123977320571933837890625 * 1087309867886551361390625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P03LogP2 * (q11EdgeS005G004082P03LogY ^ 2)) = N3.frac (33474841134049753692656339968045429019422245537843031166607074401) (1285464207011334049151360209450201186116919544264912529173618316650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1285464207011334049151360209450201186116919544264912529173618316650390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1285464207011334049151360209450201186116919544264912529173618316650390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33474841134049753692656339968045429019422245537843031166607074401 : Int) * 1285464207011334049151360209450201186116919544264912529173618316650390625 = (33474841134049753692656339968045429019422245537843031166607074401 : Int) * 1285464207011334049151360209450201186116919544264912529173618316650390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P03LogP2 * (q11EdgeS005G004082P03LogY ^ 2)) = q11EdgeS005G004082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P03LogY ^ 2) 2 q11EdgeS005G004082P03LogP2 q11EdgeS005G004082P03LogP3 q11EdgeS005G004082P03LogP2_exact hBridge19
theorem q11EdgeS005G004082P03LogP4_exact : (q11EdgeS005G004082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G004082P03LogP4 := by
  have hBridge1 : q11EdgeS005G004082P03LogP4 = N3.frac (107884246535753679799068275364771184841941625946690463038587830435186213028506850179201) (1397697917098384135220155331770972046439101041216636820284880196049205096596174299716949462890625) := by simp only [q11EdgeS005G004082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P03LogP3 = N3.frac (33474841134049753692656339968045429019422245537843031166607074401) (1285464207011334049151360209450201186116919544264912529173618316650390625) := by simp only [q11EdgeS005G004082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P03LogY = N3.frac (-56770112401) (1042741515375) := by simp only [q11EdgeS005G004082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-56770112401 : Int) * (-56770112401 : Int) * (1087309867886551361390625 : Int) = (3222845662022173984801 : Int) * 1042741515375 * 1042741515375 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) = N3.frac (3222845662022173984801) (1087309867886551361390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P03LogY ^ 2) = (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) := pow_two q11EdgeS005G004082P03LogY
  have hBridge10 : (q11EdgeS005G004082P03LogY ^ 2) = N3.frac (3222845662022173984801) (1087309867886551361390625) := hBridge9.trans hBridge8
  have hInt11 : (1285464207011334049151360209450201186116919544264912529173618316650390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1397697917098384135220155331770972046439101041216636820284880196049205096596174299716949462890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33474841134049753692656339968045429019422245537843031166607074401 : Int) * (3222845662022173984801 : Int) * (1397697917098384135220155331770972046439101041216636820284880196049205096596174299716949462890625 : Int) = (107884246535753679799068275364771184841941625946690463038587830435186213028506850179201 : Int) * 1285464207011334049151360209450201186116919544264912529173618316650390625 * 1087309867886551361390625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P03LogP3 * (q11EdgeS005G004082P03LogY ^ 2)) = N3.frac (107884246535753679799068275364771184841941625946690463038587830435186213028506850179201) (1397697917098384135220155331770972046439101041216636820284880196049205096596174299716949462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1397697917098384135220155331770972046439101041216636820284880196049205096596174299716949462890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1397697917098384135220155331770972046439101041216636820284880196049205096596174299716949462890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (107884246535753679799068275364771184841941625946690463038587830435186213028506850179201 : Int) * 1397697917098384135220155331770972046439101041216636820284880196049205096596174299716949462890625 = (107884246535753679799068275364771184841941625946690463038587830435186213028506850179201 : Int) * 1397697917098384135220155331770972046439101041216636820284880196049205096596174299716949462890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P03LogP3 * (q11EdgeS005G004082P03LogY ^ 2)) = q11EdgeS005G004082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P03LogY ^ 2) 3 q11EdgeS005G004082P03LogP3 q11EdgeS005G004082P03LogP4 q11EdgeS005G004082P03LogP3_exact hBridge19
theorem q11EdgeS005G004082P03LogP5_exact : (q11EdgeS005G004082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G004082P03LogP5 := by
  have hBridge1 : q11EdgeS005G004082P03LogP5 = N3.frac (347694275948284498483915361900118641362351443823045977261755269487700757649704568740620724551659987100324001) (1519730737585552071197550484354029537107751761261399086598656301168716822488859358471249991806490951217710971832275390625) := by simp only [q11EdgeS005G004082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P03LogP4 = N3.frac (107884246535753679799068275364771184841941625946690463038587830435186213028506850179201) (1397697917098384135220155331770972046439101041216636820284880196049205096596174299716949462890625) := by simp only [q11EdgeS005G004082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P03LogY = N3.frac (-56770112401) (1042741515375) := by simp only [q11EdgeS005G004082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-56770112401 : Int) * (-56770112401 : Int) * (1087309867886551361390625 : Int) = (3222845662022173984801 : Int) * 1042741515375 * 1042741515375 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) = N3.frac (3222845662022173984801) (1087309867886551361390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P03LogY ^ 2) = (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) := pow_two q11EdgeS005G004082P03LogY
  have hBridge10 : (q11EdgeS005G004082P03LogY ^ 2) = N3.frac (3222845662022173984801) (1087309867886551361390625) := hBridge9.trans hBridge8
  have hInt11 : (1397697917098384135220155331770972046439101041216636820284880196049205096596174299716949462890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1519730737585552071197550484354029537107751761261399086598656301168716822488859358471249991806490951217710971832275390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (107884246535753679799068275364771184841941625946690463038587830435186213028506850179201 : Int) * (3222845662022173984801 : Int) * (1519730737585552071197550484354029537107751761261399086598656301168716822488859358471249991806490951217710971832275390625 : Int) = (347694275948284498483915361900118641362351443823045977261755269487700757649704568740620724551659987100324001 : Int) * 1397697917098384135220155331770972046439101041216636820284880196049205096596174299716949462890625 * 1087309867886551361390625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P03LogP4 * (q11EdgeS005G004082P03LogY ^ 2)) = N3.frac (347694275948284498483915361900118641362351443823045977261755269487700757649704568740620724551659987100324001) (1519730737585552071197550484354029537107751761261399086598656301168716822488859358471249991806490951217710971832275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1519730737585552071197550484354029537107751761261399086598656301168716822488859358471249991806490951217710971832275390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1519730737585552071197550484354029537107751761261399086598656301168716822488859358471249991806490951217710971832275390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (347694275948284498483915361900118641362351443823045977261755269487700757649704568740620724551659987100324001 : Int) * 1519730737585552071197550484354029537107751761261399086598656301168716822488859358471249991806490951217710971832275390625 = (347694275948284498483915361900118641362351443823045977261755269487700757649704568740620724551659987100324001 : Int) * 1519730737585552071197550484354029537107751761261399086598656301168716822488859358471249991806490951217710971832275390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P03LogP4 * (q11EdgeS005G004082P03LogY ^ 2)) = q11EdgeS005G004082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P03LogY ^ 2) 4 q11EdgeS005G004082P03LogP4 q11EdgeS005G004082P03LogP5 q11EdgeS005G004082P03LogP4_exact hBridge19
theorem q11EdgeS005G004082P03LogP6_exact : (q11EdgeS005G004082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G004082P03LogP6 := by
  have hBridge1 : q11EdgeS005G004082P03LogP6 = N3.frac (1120564988949869399871004161206363687377731766078205974293551235607403702089665620603851038898009067982769281510616102460349508801) (1652418227507277878009033009894678996488518382114017708612662433933399055595976185286203832289851012415348234313048898489796556532382965087890625) := by simp only [q11EdgeS005G004082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P03LogP5 = N3.frac (347694275948284498483915361900118641362351443823045977261755269487700757649704568740620724551659987100324001) (1519730737585552071197550484354029537107751761261399086598656301168716822488859358471249991806490951217710971832275390625) := by simp only [q11EdgeS005G004082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P03LogY = N3.frac (-56770112401) (1042741515375) := by simp only [q11EdgeS005G004082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-56770112401 : Int) * (-56770112401 : Int) * (1087309867886551361390625 : Int) = (3222845662022173984801 : Int) * 1042741515375 * 1042741515375 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) = N3.frac (3222845662022173984801) (1087309867886551361390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P03LogY ^ 2) = (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) := pow_two q11EdgeS005G004082P03LogY
  have hBridge10 : (q11EdgeS005G004082P03LogY ^ 2) = N3.frac (3222845662022173984801) (1087309867886551361390625) := hBridge9.trans hBridge8
  have hInt11 : (1519730737585552071197550484354029537107751761261399086598656301168716822488859358471249991806490951217710971832275390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1652418227507277878009033009894678996488518382114017708612662433933399055595976185286203832289851012415348234313048898489796556532382965087890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (347694275948284498483915361900118641362351443823045977261755269487700757649704568740620724551659987100324001 : Int) * (3222845662022173984801 : Int) * (1652418227507277878009033009894678996488518382114017708612662433933399055595976185286203832289851012415348234313048898489796556532382965087890625 : Int) = (1120564988949869399871004161206363687377731766078205974293551235607403702089665620603851038898009067982769281510616102460349508801 : Int) * 1519730737585552071197550484354029537107751761261399086598656301168716822488859358471249991806490951217710971832275390625 * 1087309867886551361390625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P03LogP5 * (q11EdgeS005G004082P03LogY ^ 2)) = N3.frac (1120564988949869399871004161206363687377731766078205974293551235607403702089665620603851038898009067982769281510616102460349508801) (1652418227507277878009033009894678996488518382114017708612662433933399055595976185286203832289851012415348234313048898489796556532382965087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1652418227507277878009033009894678996488518382114017708612662433933399055595976185286203832289851012415348234313048898489796556532382965087890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1652418227507277878009033009894678996488518382114017708612662433933399055595976185286203832289851012415348234313048898489796556532382965087890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1120564988949869399871004161206363687377731766078205974293551235607403702089665620603851038898009067982769281510616102460349508801 : Int) * 1652418227507277878009033009894678996488518382114017708612662433933399055595976185286203832289851012415348234313048898489796556532382965087890625 = (1120564988949869399871004161206363687377731766078205974293551235607403702089665620603851038898009067982769281510616102460349508801 : Int) * 1652418227507277878009033009894678996488518382114017708612662433933399055595976185286203832289851012415348234313048898489796556532382965087890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P03LogP5 * (q11EdgeS005G004082P03LogY ^ 2)) = q11EdgeS005G004082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P03LogY ^ 2) 5 q11EdgeS005G004082P03LogP5 q11EdgeS005G004082P03LogP6 q11EdgeS005G004082P03LogP5_exact hBridge19
def q11EdgeS005G004082P03LogPositive : QI := ⟨((20071349271 : Rat) / 34359738368), ((321141588337 : Rat) / 549755813888)⟩
theorem q11EdgeS005G004082P03LogPositive_exact : logPos q11EdgeS005G004082P03LogArgument q11EdgeS005G004082P03LogK = q11EdgeS005G004082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G004082P03LogArgument q11EdgeS005G004082P03LogK q11EdgeS005G004082P03LogDown q11EdgeS005G004082P03LogUp q11EdgeS005G004082P03LogY q11EdgeS005G004082P03LogH0 q11EdgeS005G004082P03LogP6 q11EdgeS005G004082P03LogPositive
    q11EdgeS005G004082P03LogDown_exact q11EdgeS005G004082P03LogUp_exact q11EdgeS005G004082P03LogY_exact q11EdgeS005G004082P03LogH0_exact q11EdgeS005G004082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P03LogDown = N3.frac (492985701487) (549755813888) := by simp only [q11EdgeS005G004082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082P03LogUp = N3.frac (985971402975) (1099511627776) := by simp only [q11EdgeS005G004082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082P03LogY = N3.frac (-56770112401) (1042741515375) := by simp only [q11EdgeS005G004082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G004082P03LogH0 = N3.frac (16733584286799108825868752837980165379893403730553042147969865821747694369987555371249612038876383627916109656836220495876) (16717038113441072783173055327894324908185269373875389952585219312855885047377452943183749909871400463394820690155029296875) := by simp only [q11EdgeS005G004082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082P03LogP6 = N3.frac (1120564988949869399871004161206363687377731766078205974293551235607403702089665620603851038898009067982769281510616102460349508801) (1652418227507277878009033009894678996488518382114017708612662433933399055595976185286203832289851012415348234313048898489796556532382965087890625) := by simp only [q11EdgeS005G004082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (492985701487 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G004082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1042741515375 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-56770112401 : Int) * 1 < (0 : Int) * 1042741515375 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G004082P03LogY) = N3.frac (56770112401) (1042741515375) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-56770112401) (1042741515375))
  have hInt18 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (16717038113441072783173055327894324908185269373875389952585219312855885047377452943183749909871400463394820690155029296875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17431549654991175389691540513477245862623715528167401555577760985114061793289168951583177158094323790573792543378658592700958251953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-56770112401 : Int) * (16733584286799108825868752837980165379893403730553042147969865821747694369987555371249612038876383627916109656836220495876 : Int) * (17431549654991175389691540513477245862623715528167401555577760985114061793289168951583177158094323790573792543378658592700958251953125 : Int) = (-949967460833192828551200235085821730425117395181968920632739756661504839646788399397051759274655080301193706617233775598900476958276 : Int) * 1042741515375 * 16717038113441072783173055327894324908185269373875389952585219312855885047377452943183749909871400463394820690155029296875 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogH0) = N3.frac (-949967460833192828551200235085821730425117395181968920632739756661504839646788399397051759274655080301193706617233775598900476958276) (17431549654991175389691540513477245862623715528167401555577760985114061793289168951583177158094323790573792543378658592700958251953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (17431549654991175389691540513477245862623715528167401555577760985114061793289168951583177158094323790573792543378658592700958251953125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17431549654991175389691540513477245862623715528167401555577760985114061793289168951583177158094323790573792543378658592700958251953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-949967460833192828551200235085821730425117395181968920632739756661504839646788399397051759274655080301193706617233775598900476958276 : Int) * (17431549654991175389691540513477245862623715528167401555577760985114061793289168951583177158094323790573792543378658592700958251953125 : Int) = (-1899934921666385657102400470171643460850234790363937841265479513323009679293576798794103518549310160602387413234467551197800953916552 : Int) * 1 * 17431549654991175389691540513477245862623715528167401555577760985114061793289168951583177158094323790573792543378658592700958251953125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogH0)) = N3.frac (-1899934921666385657102400470171643460850234790363937841265479513323009679293576798794103518549310160602387413234467551197800953916552) (17431549654991175389691540513477245862623715528167401555577760985114061793289168951583177158094323790573792543378658592700958251953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1652418227507277878009033009894678996488518382114017708612662433933399055595976185286203832289851012415348234313048898489796556532382965087890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1723045086584210443356353468675974945947621961554114121508352815273048353056742081197747962163051600918958156755919180547725010334033868275582790374755859375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (56770112401 : Int) * (1120564988949869399871004161206363687377731766078205974293551235607403702089665620603851038898009067982769281510616102460349508801 : Int) * (1723045086584210443356353468675974945947621961554114121508352815273048353056742081197747962163051600918958156755919180547725010334033868275582790374755859375 : Int) = (63614600375309408784947321132423990288918657304687992117074620214884741675413835862186044971700597964499062442607687211434574260377908741201 : Int) * 1042741515375 * 1652418227507277878009033009894678996488518382114017708612662433933399055595976185286203832289851012415348234313048898489796556532382965087890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G004082P03LogY) * q11EdgeS005G004082P03LogP6) = N3.frac (63614600375309408784947321132423990288918657304687992117074620214884741675413835862186044971700597964499062442607687211434574260377908741201) (1723045086584210443356353468675974945947621961554114121508352815273048353056742081197747962163051600918958156755919180547725010334033868275582790374755859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1042741515375 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-56770112401 : Int) * (-56770112401 : Int) * (1087309867886551361390625 : Int) = (3222845662022173984801 : Int) * 1042741515375 * 1042741515375 := by decide +kernel
  have hBridge37 : (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) = N3.frac (3222845662022173984801) (1087309867886551361390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G004082P03LogY ^ 2) = (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogY) := pow_two q11EdgeS005G004082P03LogY
  have hBridge39 : (q11EdgeS005G004082P03LogY ^ 2) = N3.frac (3222845662022173984801) (1087309867886551361390625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1087309867886551361390625 - (3222845662022173984801 : Int) * 1) * (1087309867886551361390625 : Int) = (1084087022224529187405824 : Int) * 1 * 1087309867886551361390625 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G004082P03LogY ^ 2)) = N3.frac (1084087022224529187405824) (1087309867886551361390625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1723045086584210443356353468675974945947621961554114121508352815273048353056742081197747962163051600918958156755919180547725010334033868275582790374755859375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1087309867886551361390625 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1717937887112582040340893814859716987780759378852869257206961036132682467088145765846779716765572318547097700601448961215744000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1084087022224529187405824 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (63614600375309408784947321132423990288918657304687992117074620214884741675413835862186044971700597964499062442607687211434574260377908741201 : Int) * 1087309867886551361390625 * (1717937887112582040340893814859716987780759378852869257206961036132682467088145765846779716765572318547097700601448961215744000000000000000000000000000000000 : Int) = (63614600375309408784947321132423990288918657304687992117074620214884741675413835862186044971700597964499062442607687211434574260377908741201 : Int) * 1723045086584210443356353468675974945947621961554114121508352815273048353056742081197747962163051600918958156755919180547725010334033868275582790374755859375 * (1084087022224529187405824 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G004082P03LogY) * q11EdgeS005G004082P03LogP6) / ((1 : Rat) - (q11EdgeS005G004082P03LogY ^ 2))) = N3.frac (63614600375309408784947321132423990288918657304687992117074620214884741675413835862186044971700597964499062442607687211434574260377908741201) (1717937887112582040340893814859716987780759378852869257206961036132682467088145765846779716765572318547097700601448961215744000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1717937887112582040340893814859716987780759378852869257206961036132682467088145765846779716765572318547097700601448961215744000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (858968943556291020170446907429858493890379689426434628603480518066341233544072882923389858382786159273548850300724480607872000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (63614600375309408784947321132423990288918657304687992117074620214884741675413835862186044971700597964499062442607687211434574260377908741201 : Int) * (858968943556291020170446907429858493890379689426434628603480518066341233544072882923389858382786159273548850300724480607872000000000000000000000000000000000 : Int) = (63614600375309408784947321132423990288918657304687992117074620214884741675413835862186044971700597964499062442607687211434574260377908741201 : Int) * 1 * 1717937887112582040340893814859716987780759378852869257206961036132682467088145765846779716765572318547097700601448961215744000000000000000000000000000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G004082P03LogY) * q11EdgeS005G004082P03LogP6) / ((1 : Rat) - (q11EdgeS005G004082P03LogY ^ 2)))) = N3.frac (63614600375309408784947321132423990288918657304687992117074620214884741675413835862186044971700597964499062442607687211434574260377908741201) (858968943556291020170446907429858493890379689426434628603480518066341233544072882923389858382786159273548850300724480607872000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G004082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G004082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G004082P03LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G004082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((985971402975 : Int) * 549755813888 - (492985701487 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G004082P03LogUp - q11EdgeS005G004082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (985971402974 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (492985701487 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (985971402974 : Int) = (1 : Int) * 1099511627776 * (492985701487 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082P03LogUp - q11EdgeS005G004082P03LogDown) / q11EdgeS005G004082P03LogDown) = N3.frac (1) (985971402974) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (17431549654991175389691540513477245862623715528167401555577760985114061793289168951583177158094323790573792543378658592700958251953125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (858968943556291020170446907429858493890379689426434628603480518066341233544072882923389858382786159273548850300724480607872000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1889731675823840244374983196345688686558835316738156182927657139745950713796960342431457688442129550401807470661593857337318400000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1899934921666385657102400470171643460850234790363937841265479513323009679293576798794103518549310160602387413234467551197800953916552 : Int) * 858968943556291020170446907429858493890379689426434628603480518066341233544072882923389858382786159273548850300724480607872000000000000000000000000000000000 - (63614600375309408784947321132423990288918657304687992117074620214884741675413835862186044971700597964499062442607687211434574260377908741201 : Int) * 17431549654991175389691540513477245862623715528167401555577760985114061793289168951583177158094323790573792543378658592700958251953125) * (1889731675823840244374983196345688686558835316738156182927657139745950713796960342431457688442129550401807470661593857337318400000000000000000000000000000000 : Int) = (-205969479164970754811856417803477210338395096033972860883667918131870533972948645269702434673317153446230757039944125708190161568606042961678198903944710527 : Int) * 17431549654991175389691540513477245862623715528167401555577760985114061793289168951583177158094323790573792543378658592700958251953125 * 858968943556291020170446907429858493890379689426434628603480518066341233544072882923389858382786159273548850300724480607872000000000000000000000000000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P03LogY) * q11EdgeS005G004082P03LogP6) / ((1 : Rat) - (q11EdgeS005G004082P03LogY ^ 2))))) = N3.frac (-205969479164970754811856417803477210338395096033972860883667918131870533972948645269702434673317153446230757039944125708190161568606042961678198903944710527) (1889731675823840244374983196345688686558835316738156182927657139745950713796960342431457688442129550401807470661593857337318400000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G004082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1889731675823840244374983196345688686558835316738156182927657139745950713796960342431457688442129550401807470661593857337318400000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1889731675823840244374983196345688686558835316738156182927657139745950713796960342431457688442129550401807470661593857337318400000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-205969479164970754811856417803477210338395096033972860883667918131870533972948645269702434673317153446230757039944125708190161568606042961678198903944710527 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1889731675823840244374983196345688686558835316738156182927657139745950713796960342431457688442129550401807470661593857337318400000000000000000000000000000000) * (1889731675823840244374983196345688686558835316738156182927657139745950713796960342431457688442129550401807470661593857337318400000000000000000000000000000000 : Int) = (1103892703947144675281460211312650067559727823136630266118295835309399749756337089868367775216524387078521773950211571646162718298637264267369173896055289473 : Int) * 1889731675823840244374983196345688686558835316738156182927657139745950713796960342431457688442129550401807470661593857337318400000000000000000000000000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P03LogY) * q11EdgeS005G004082P03LogP6) / ((1 : Rat) - (q11EdgeS005G004082P03LogY ^ 2))))) + ((q11EdgeS005G004082P03LogK : Rat) * L2.lo)) = N3.frac (1103892703947144675281460211312650067559727823136630266118295835309399749756337089868367775216524387078521773950211571646162718298637264267369173896055289473) (1889731675823840244374983196345688686558835316738156182927657139745950713796960342431457688442129550401807470661593857337318400000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (17431549654991175389691540513477245862623715528167401555577760985114061793289168951583177158094323790573792543378658592700958251953125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (858968943556291020170446907429858493890379689426434628603480518066341233544072882923389858382786159273548850300724480607872000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (3149552793039733740624971993909481144264725527896926971546095232909917856328267237385762814070215917336345784435989762228864000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1899934921666385657102400470171643460850234790363937841265479513323009679293576798794103518549310160602387413234467551197800953916552 : Int) * 858968943556291020170446907429858493890379689426434628603480518066341233544072882923389858382786159273548850300724480607872000000000000000000000000000000000 + (63614600375309408784947321132423990288918657304687992117074620214884741675413835862186044971700597964499062442607687211434574260377908741201 : Int) * 17431549654991175389691540513477245862623715528167401555577760985114061793289168951583177158094323790573792543378658592700958251953125) * (3149552793039733740624971993909481144264725527896926971546095232909917856328267237385762814070215917336345784435989762228864000000000000000000000000000000000 : Int) = (-343282465274950791512691277403464260950303522280692649402626295841175364741032832961398438087398933046054802595521803187192356824637187749252422068577082071 : Int) * 17431549654991175389691540513477245862623715528167401555577760985114061793289168951583177158094323790573792543378658592700958251953125 * 858968943556291020170446907429858493890379689426434628603480518066341233544072882923389858382786159273548850300724480607872000000000000000000000000000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P03LogY) * q11EdgeS005G004082P03LogP6) / ((1 : Rat) - (q11EdgeS005G004082P03LogY ^ 2))))) = N3.frac (-343282465274950791512691277403464260950303522280692649402626295841175364741032832961398438087398933046054802595521803187192356824637187749252422068577082071) (3149552793039733740624971993909481144264725527896926971546095232909917856328267237385762814070215917336345784435989762228864000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3149552793039733740624971993909481144264725527896926971546095232909917856328267237385762814070215917336345784435989762228864000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (985971402974 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (3149552793039733740624971993909481144264725527896926971546095232909917856328267237385762814070215917336345784435989762228864000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-343282465274950791512691277403464260950303522280692649402626295841175364741032832961398438087398933046054802595521803187192356824637187749252422068577082071 : Int) * 985971402974 + (1 : Int) * 3149552793039733740624971993909481144264725527896926971546095232909917856328267237385762814070215917336345784435989762228864000000000000000000000000000000000) * (3149552793039733740624971993909481144264725527896926971546095232909917856328267237385762814070215917336345784435989762228864000000000000000000000000000000000 : Int) = (-343282465271756426256721690994191718143551786036634188946200211297409774988884795063504034122894683304495790654668504326456356824637187749252422068577082071 : Int) * 3149552793039733740624971993909481144264725527896926971546095232909917856328267237385762814070215917336345784435989762228864000000000000000000000000000000000 * 985971402974 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P03LogY) * q11EdgeS005G004082P03LogP6) / ((1 : Rat) - (q11EdgeS005G004082P03LogY ^ 2))))) + ((q11EdgeS005G004082P03LogUp - q11EdgeS005G004082P03LogDown) / q11EdgeS005G004082P03LogDown)) = N3.frac (-343282465271756426256721690994191718143551786036634188946200211297409774988884795063504034122894683304495790654668504326456356824637187749252422068577082071) (3149552793039733740624971993909481144264725527896926971546095232909917856328267237385762814070215917336345784435989762228864000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G004082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3149552793039733740624971993909481144264725527896926971546095232909917856328267237385762814070215917336345784435989762228864000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (3149552793039733740624971993909481144264725527896926971546095232909917856328267237385762814070215917336345784435989762228864000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-343282465271756426256721690994191718143551786036634188946200211297409774988884795063504034122894683304495790654668504326456356824637187749252422068577082071 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3149552793039733740624971993909481144264725527896926971546095232909917856328267237385762814070215917336345784435989762228864000000000000000000000000000000000) * (3149552793039733740624971993909481144264725527896926971546095232909917856328267237385762814070215917336345784435989762228864000000000000000000000000000000000 : Int) = (1839821173248435957235288910325726812093944717908280503868004103299270958198137525399522900216502818140810857142994540514801455405204314061388729931422917929 : Int) * 3149552793039733740624971993909481144264725527896926971546095232909917856328267237385762814070215917336345784435989762228864000000000000000000000000000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P03LogY) * q11EdgeS005G004082P03LogP6) / ((1 : Rat) - (q11EdgeS005G004082P03LogY ^ 2))))) + ((q11EdgeS005G004082P03LogUp - q11EdgeS005G004082P03LogDown) / q11EdgeS005G004082P03LogDown)) + ((q11EdgeS005G004082P03LogK : Rat) * L2.hi)) = N3.frac (1839821173248435957235288910325726812093944717908280503868004103299270958198137525399522900216502818140810857142994540514801455405204314061388729931422917929) (3149552793039733740624971993909481144264725527896926971546095232909917856328267237385762814070215917336345784435989762228864000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1889731675823840244374983196345688686558835316738156182927657139745950713796960342431457688442129550401807470661593857337318400000000000000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (642283176672 : Int) * 1889731675823840244374983196345688686558835316738156182927657139745950713796960342431457688442129550401807470661593857337318400000000000000000000000000000000 ≤ (1103892703947144675281460211312650067559727823136630266118295835309399749756337089868367775216524387078521773950211571646162718298637264267369173896055289473 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1103892703947144675281460211312650067559727823136630266118295835309399749756337089868367775216524387078521773950211571646162718298637264267369173896055289473 : Int) * 1099511627776 < ((642283176672 : Int)+1) * 1889731675823840244374983196345688686558835316738156182927657139745950713796960342431457688442129550401807470661593857337318400000000000000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P03LogY) * q11EdgeS005G004082P03LogP6) / ((1 : Rat) - (q11EdgeS005G004082P03LogY ^ 2))))) + ((q11EdgeS005G004082P03LogK : Rat) * L2.lo))) = N3.frac (642283176672) 1099511627776 := root129_rdn_cert (642283176672 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3149552793039733740624971993909481144264725527896926971546095232909917856328267237385762814070215917336345784435989762228864000000000000000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((642283176674 : Int)-1) * 3149552793039733740624971993909481144264725527896926971546095232909917856328267237385762814070215917336345784435989762228864000000000000000000000000000000000 < (1839821173248435957235288910325726812093944717908280503868004103299270958198137525399522900216502818140810857142994540514801455405204314061388729931422917929 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1839821173248435957235288910325726812093944717908280503868004103299270958198137525399522900216502818140810857142994540514801455405204314061388729931422917929 : Int) * 1099511627776 ≤ (642283176674 : Int) * 3149552793039733740624971993909481144264725527896926971546095232909917856328267237385762814070215917336345784435989762228864000000000000000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P03LogY) * q11EdgeS005G004082P03LogP6) / ((1 : Rat) - (q11EdgeS005G004082P03LogY ^ 2))))) + ((q11EdgeS005G004082P03LogUp - q11EdgeS005G004082P03LogDown) / q11EdgeS005G004082P03LogDown)) + ((q11EdgeS005G004082P03LogK : Rat) * L2.hi))) = N3.frac (642283176674) 1099511627776 := root129_rup_cert (642283176674 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G004082P03LogPositive.lo = N3.frac (20071349271) (34359738368) := by simp only [q11EdgeS005G004082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G004082P03LogPositive.hi = N3.frac (321141588337) (549755813888) := by simp only [q11EdgeS005G004082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (642283176672 : Int) * 34359738368 = (20071349271 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P03LogY) * q11EdgeS005G004082P03LogP6) / ((1 : Rat) - (q11EdgeS005G004082P03LogY ^ 2))))) + ((q11EdgeS005G004082P03LogK : Rat) * L2.lo))) = q11EdgeS005G004082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (642283176674 : Int) * 549755813888 = (321141588337 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G004082P03LogY * q11EdgeS005G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P03LogY) * q11EdgeS005G004082P03LogP6) / ((1 : Rat) - (q11EdgeS005G004082P03LogY ^ 2))))) + ((q11EdgeS005G004082P03LogUp - q11EdgeS005G004082P03LogDown) / q11EdgeS005G004082P03LogDown)) + ((q11EdgeS005G004082P03LogK : Rat) * L2.hi))) = q11EdgeS005G004082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G004082P03LogValue : QI := ⟨((20071349271 : Rat) / 34359738368), ((321141588337 : Rat) / 549755813888)⟩
theorem q11EdgeS005G004082P03LogValue_exact : logI q11EdgeS005G004082P03LogArgument = q11EdgeS005G004082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G004082P03LogArgument q11EdgeS005G004082P03LogK q11EdgeS005G004082P03LogPositive q11EdgeS005G004082P03LogValue q11EdgeS005G004082P03LogK_exact q11EdgeS005G004082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P03LogArgument = N3.frac (31933683700201740036560479735851926621041) (17805514663086052620883628055458251562500) := by simp only [q11EdgeS005G004082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (17805514663086052620883628055458251562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 17805514663086052620883628055458251562500 < (31933683700201740036560479735851926621041 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G004082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P03LogPositive.lo = N3.frac (20071349271) (34359738368) := by simp only [q11EdgeS005G004082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G004082P03LogPositive.hi = N3.frac (321141588337) (549755813888) := by simp only [q11EdgeS005G004082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G004082P03LogValue.lo = N3.frac (20071349271) (34359738368) := by simp only [q11EdgeS005G004082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G004082P03LogValue.hi = N3.frac (321141588337) (549755813888) := by simp only [q11EdgeS005G004082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (20071349271 : Int) * 34359738368 = (20071349271 : Int) * 34359738368 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082P03LogPositive.lo = q11EdgeS005G004082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (321141588337 : Int) * 549755813888 = (321141588337 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G004082P03LogPositive.hi = q11EdgeS005G004082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G004082P03AtanMagnitude : Rat := ((96293775300064948071 : Rat) / 150536349559375000000)
def q11EdgeS005G004082P03AtanReduced : Rat := ((96293775300064948071 : Rat) / 150536349559375000000)
def q11EdgeS005G004082P03AtanRatio : Rat := ((-66433947477865207716 : Rat) / 891026724137694844213)
def q11EdgeS005G004082P03AtanDown : Rat := ((-20494586681 : Rat) / 274877906944)
def q11EdgeS005G004082P03AtanUp : Rat := ((-81978346723 : Rat) / 1099511627776)
def q11EdgeS005G004082P03AtanIndex : Nat := 3
theorem q11EdgeS005G004082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G004082P03AtanArgument = q11EdgeS005G004082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G004082P03AtanArgument = N3.frac (96293775300064948071) (150536349559375000000) := by simp only [q11EdgeS005G004082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (150536349559375000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 150536349559375000000 ≤ (96293775300064948071 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G004082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082P03AtanMagnitude = N3.frac (96293775300064948071) (150536349559375000000) := by simp only [q11EdgeS005G004082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (150536349559375000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (150536349559375000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (96293775300064948071 : Int) * 150536349559375000000 = (96293775300064948071 : Int) * 150536349559375000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P03AtanArgument = q11EdgeS005G004082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G004082P03AtanMagnitude = q11EdgeS005G004082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G004082P03AtanMagnitude = N3.frac (96293775300064948071) (150536349559375000000) := by simp only [q11EdgeS005G004082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (150536349559375000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (96293775300064948071 : Int) * 1 ≤ (1 : Int) * 150536349559375000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G004082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082P03AtanReduced = N3.frac (96293775300064948071) (150536349559375000000) := by simp only [q11EdgeS005G004082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (150536349559375000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (150536349559375000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (96293775300064948071 : Int) * 150536349559375000000 = (96293775300064948071 : Int) * 150536349559375000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P03AtanMagnitude = q11EdgeS005G004082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082P03AtanIndex_exact : atIdx q11EdgeS005G004082P03AtanReduced = q11EdgeS005G004082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G004082P03AtanReduced = N3.frac (96293775300064948071) (150536349559375000000) := by simp only [q11EdgeS005G004082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (150536349559375000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 150536349559375000000 ≤ (96293775300064948071 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (150536349559375000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 150536349559375000000 ≤ (96293775300064948071 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (150536349559375000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 150536349559375000000 ≤ (96293775300064948071 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G004082P03AtanIndex]
theorem q11EdgeS005G004082P03AtanRatio_exact : (q11EdgeS005G004082P03AtanReduced - (q11EdgeS005G004082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G004082P03AtanReduced * ((q11EdgeS005G004082P03AtanIndex : Rat) / 4)) = q11EdgeS005G004082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G004082P03AtanReduced = N3.frac (96293775300064948071) (150536349559375000000) := by simp only [q11EdgeS005G004082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G004082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G004082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G004082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G004082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (150536349559375000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (150536349559375000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((96293775300064948071 : Int) * 4 - (3 : Int) * 150536349559375000000) * (150536349559375000000 : Int) = (-16608486869466301929 : Int) * 150536349559375000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G004082P03AtanReduced - ((q11EdgeS005G004082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-16608486869466301929) (150536349559375000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (150536349559375000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (96293775300064948071 : Int) * (3 : Int) * (602145398237500000000 : Int) = (288881325900194844213 : Int) * 150536349559375000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P03AtanReduced * ((q11EdgeS005G004082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (288881325900194844213) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 602145398237500000000 + (288881325900194844213 : Int) * 1) * (602145398237500000000 : Int) = (891026724137694844213 : Int) * 1 * 602145398237500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G004082P03AtanReduced * ((q11EdgeS005G004082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (891026724137694844213) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (150536349559375000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (891026724137694844213 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (891026724137694844213 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-16608486869466301929 : Int) * 602145398237500000000 * (891026724137694844213 : Int) = (-66433947477865207716 : Int) * 150536349559375000000 * (891026724137694844213 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G004082P03AtanReduced - ((q11EdgeS005G004082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082P03AtanReduced * ((q11EdgeS005G004082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-66433947477865207716) (891026724137694844213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G004082P03AtanRatio = N3.frac (-66433947477865207716) (891026724137694844213) := by simp only [q11EdgeS005G004082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (891026724137694844213 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (891026724137694844213 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-66433947477865207716 : Int) * 891026724137694844213 = (-66433947477865207716 : Int) * 891026724137694844213 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G004082P03AtanReduced - ((q11EdgeS005G004082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082P03AtanReduced * ((q11EdgeS005G004082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G004082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G004082P03AtanDown_exact : rdn q11EdgeS005G004082P03AtanRatio = q11EdgeS005G004082P03AtanDown := by
  have hBridge1 : q11EdgeS005G004082P03AtanRatio = N3.frac (-66433947477865207716) (891026724137694844213) := by simp only [q11EdgeS005G004082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (891026724137694844213 : Nat) := by decide +kernel
  have hInt3 : (-81978346724 : Int) * 891026724137694844213 ≤ (-66433947477865207716 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-66433947477865207716 : Int) * 1099511627776 < ((-81978346724 : Int)+1) * 891026724137694844213 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G004082P03AtanRatio) = N3.frac (-81978346724) 1099511627776 := root129_rdn_cert (-81978346724 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082P03AtanDown = N3.frac (-20494586681) (274877906944) := by simp only [q11EdgeS005G004082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-81978346724 : Int) * 274877906944 = (-20494586681 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G004082P03AtanRatio) = q11EdgeS005G004082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G004082P03AtanUp_exact : rup q11EdgeS005G004082P03AtanRatio = q11EdgeS005G004082P03AtanUp := by
  have hBridge1 : q11EdgeS005G004082P03AtanRatio = N3.frac (-66433947477865207716) (891026724137694844213) := by simp only [q11EdgeS005G004082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (891026724137694844213 : Nat) := by decide +kernel
  have hInt3 : ((-81978346723 : Int)-1) * 891026724137694844213 < (-66433947477865207716 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-66433947477865207716 : Int) * 1099511627776 ≤ (-81978346723 : Int) * 891026724137694844213 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G004082P03AtanRatio) = N3.frac (-81978346723) 1099511627776 := root129_rup_cert (-81978346723 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082P03AtanUp = N3.frac (-81978346723) (1099511627776) := by simp only [q11EdgeS005G004082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-81978346723 : Int) * 1099511627776 = (-81978346723 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G004082P03AtanRatio) = q11EdgeS005G004082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G004082P03AtanH0 : Rat := ((8517237781423369582136394661221424781275282884262475970593427211904592133311604372836553380666588841811213414469924853 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G004082P03AtanH1 : Rat := ((37519361472949698372540873541437558635653005272992764501214615584018701416668487418974564339067 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G004082P03AtanH2 : Rat := ((297750018882913644521913518212600043847962020744614301905055904975821333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G004082P03AtanH3 : Rat := ((562757496297924326335933911224371893894232365535 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G004082P03AtanH4 : Rat := ((827356248236032354248647 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G004082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082P03AtanP1 : Rat := ((420028083225022595761 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G004082P03AtanP2 : Rat := ((176423590697686508108988680929018415169121 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G004082P03AtanP3 : Rat := ((74102862636425190868252101791426872474399135196168985232696081 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G004082P03AtanP4 : Rat := ((31125283354664817397070252315037856390158208393503902231960164823905271755031912641 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G004082P03AtanP5 : Rat := ((13073493107295564413099791095001482504392490318132494933677075173667401692684667585912094298870408914801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G004082P03AtanP6 : Rat := ((5491234250912900589504514932211235083002082933202877242740828722141607804686264652559083879897123855805603100643036112758561 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G004082P03AtanH6_exact : hsum (-q11EdgeS005G004082P03AtanDown ^ 2) 6 0 = q11EdgeS005G004082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G004082P03AtanDown = N3.frac (-20494586681) (274877906944) := by simp only [q11EdgeS005G004082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20494586681 : Int) * (-20494586681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420028083225022595761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P03AtanDown ^ 2) = (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) := pow_two q11EdgeS005G004082P03AtanDown
  have hBridge8 : (q11EdgeS005G004082P03AtanDown ^ 2) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P03AtanDown ^ 2)) = N3.frac (-420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G004082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G004082P03AtanH5_exact : hsum (-q11EdgeS005G004082P03AtanDown ^ 2) 5 1 = q11EdgeS005G004082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G004082P03AtanDown = N3.frac (-20494586681) (274877906944) := by simp only [q11EdgeS005G004082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20494586681 : Int) * (-20494586681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420028083225022595761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P03AtanDown ^ 2) = (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) := pow_two q11EdgeS005G004082P03AtanDown
  have hBridge8 : (q11EdgeS005G004082P03AtanDown ^ 2) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P03AtanDown ^ 2)) = N3.frac (-420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-420028083225022595761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P03AtanDown ^ 2)) * q11EdgeS005G004082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082P03AtanDown ^ 2)) * q11EdgeS005G004082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082P03AtanDown ^ 2)) * q11EdgeS005G004082P03AtanH6)) = q11EdgeS005G004082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P03AtanDown ^ 2) 5 0 q11EdgeS005G004082P03AtanH6 q11EdgeS005G004082P03AtanH5 q11EdgeS005G004082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8e4331fc2a232ba5 : q11EdgeS005G004082P03AtanH4 = N3.frac (827356248236032354248647) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G004082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P03AtanH4_exact : hsum (-q11EdgeS005G004082P03AtanDown ^ 2) 4 2 = q11EdgeS005G004082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G004082P03AtanDown = N3.frac (-20494586681) (274877906944) := by simp only [q11EdgeS005G004082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20494586681 : Int) * (-20494586681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420028083225022595761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P03AtanDown ^ 2) = (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) := pow_two q11EdgeS005G004082P03AtanDown
  have hBridge8 : (q11EdgeS005G004082P03AtanDown ^ 2) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P03AtanDown ^ 2)) = N3.frac (-420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P03AtanH4 = N3.frac (827356248236032354248647) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8e4331fc2a232ba5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-420028083225022595761 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-420028083225022595761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P03AtanDown ^ 2)) * q11EdgeS005G004082P03AtanH5) = N3.frac (-420028083225022595761) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-420028083225022595761 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827356248236032354248647 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082P03AtanDown ^ 2)) * q11EdgeS005G004082P03AtanH5)) = N3.frac (827356248236032354248647) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827356248236032354248647 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827356248236032354248647 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082P03AtanDown ^ 2)) * q11EdgeS005G004082P03AtanH5)) = q11EdgeS005G004082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P03AtanDown ^ 2) 4 1 q11EdgeS005G004082P03AtanH5 q11EdgeS005G004082P03AtanH4 q11EdgeS005G004082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_67fcf4f932af81a2 : q11EdgeS005G004082P03AtanH3 = N3.frac (562757496297924326335933911224371893894232365535) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G004082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P03AtanH3_exact : hsum (-q11EdgeS005G004082P03AtanDown ^ 2) 3 3 = q11EdgeS005G004082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G004082P03AtanDown = N3.frac (-20494586681) (274877906944) := by simp only [q11EdgeS005G004082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20494586681 : Int) * (-20494586681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420028083225022595761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P03AtanDown ^ 2) = (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) := pow_two q11EdgeS005G004082P03AtanDown
  have hBridge8 : (q11EdgeS005G004082P03AtanDown ^ 2) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P03AtanDown ^ 2)) = N3.frac (-420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P03AtanH3 = N3.frac (562757496297924326335933911224371893894232365535) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_67fcf4f932af81a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P03AtanH4 = N3.frac (827356248236032354248647) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8e4331fc2a232ba5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-420028083225022595761 : Int) * (827356248236032354248647 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-347512859090826651878190382518311444762185367 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P03AtanDown ^ 2)) * q11EdgeS005G004082P03AtanH4) = N3.frac (-347512859090826651878190382518311444762185367) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-347512859090826651878190382518311444762185367 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562757496297924326335933911224371893894232365535 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082P03AtanDown ^ 2)) * q11EdgeS005G004082P03AtanH4)) = N3.frac (562757496297924326335933911224371893894232365535) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562757496297924326335933911224371893894232365535 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562757496297924326335933911224371893894232365535 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082P03AtanDown ^ 2)) * q11EdgeS005G004082P03AtanH4)) = q11EdgeS005G004082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P03AtanDown ^ 2) 3 2 q11EdgeS005G004082P03AtanH4 q11EdgeS005G004082P03AtanH3 q11EdgeS005G004082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1ea0c04ef7438eb5 : q11EdgeS005G004082P03AtanH2 = N3.frac (297750018882913644521913518212600043847962020744614301905055904975821333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G004082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P03AtanH2_exact : hsum (-q11EdgeS005G004082P03AtanDown ^ 2) 2 4 = q11EdgeS005G004082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G004082P03AtanDown = N3.frac (-20494586681) (274877906944) := by simp only [q11EdgeS005G004082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20494586681 : Int) * (-20494586681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420028083225022595761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P03AtanDown ^ 2) = (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) := pow_two q11EdgeS005G004082P03AtanDown
  have hBridge8 : (q11EdgeS005G004082P03AtanDown ^ 2) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P03AtanDown ^ 2)) = N3.frac (-420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P03AtanH2 = N3.frac (297750018882913644521913518212600043847962020744614301905055904975821333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1ea0c04ef7438eb5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P03AtanH3 = N3.frac (562757496297924326335933911224371893894232365535) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_67fcf4f932af81a2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-420028083225022595761 : Int) * (562757496297924326335933911224371893894232365535 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-236373952490529904270869014454724212265327322503113153084185093497135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P03AtanDown ^ 2)) * q11EdgeS005G004082P03AtanH3) = N3.frac (-236373952490529904270869014454724212265327322503113153084185093497135) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-236373952490529904270869014454724212265327322503113153084185093497135 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297750018882913644521913518212600043847962020744614301905055904975821333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082P03AtanDown ^ 2)) * q11EdgeS005G004082P03AtanH3)) = N3.frac (297750018882913644521913518212600043847962020744614301905055904975821333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297750018882913644521913518212600043847962020744614301905055904975821333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297750018882913644521913518212600043847962020744614301905055904975821333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082P03AtanDown ^ 2)) * q11EdgeS005G004082P03AtanH3)) = q11EdgeS005G004082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P03AtanDown ^ 2) 2 3 q11EdgeS005G004082P03AtanH3 q11EdgeS005G004082P03AtanH2 q11EdgeS005G004082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_470965af8cbe7fc9 : q11EdgeS005G004082P03AtanH1 = N3.frac (37519361472949698372540873541437558635653005272992764501214615584018701416668487418974564339067) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G004082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P03AtanH1_exact : hsum (-q11EdgeS005G004082P03AtanDown ^ 2) 1 5 = q11EdgeS005G004082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G004082P03AtanDown = N3.frac (-20494586681) (274877906944) := by simp only [q11EdgeS005G004082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20494586681 : Int) * (-20494586681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420028083225022595761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P03AtanDown ^ 2) = (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) := pow_two q11EdgeS005G004082P03AtanDown
  have hBridge8 : (q11EdgeS005G004082P03AtanDown ^ 2) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P03AtanDown ^ 2)) = N3.frac (-420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P03AtanH1 = N3.frac (37519361472949698372540873541437558635653005272992764501214615584018701416668487418974564339067) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_470965af8cbe7fc9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P03AtanH2 = N3.frac (297750018882913644521913518212600043847962020744614301905055904975821333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1ea0c04ef7438eb5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-420028083225022595761 : Int) * (297750018882913644521913518212600043847962020744614301905055904975821333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-125063369711604501700002780367749780578130641953737410541259920050265002957974911294619169413 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P03AtanDown ^ 2)) * q11EdgeS005G004082P03AtanH2) = N3.frac (-125063369711604501700002780367749780578130641953737410541259920050265002957974911294619169413) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-125063369711604501700002780367749780578130641953737410541259920050265002957974911294619169413 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37519361472949698372540873541437558635653005272992764501214615584018701416668487418974564339067 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082P03AtanDown ^ 2)) * q11EdgeS005G004082P03AtanH2)) = N3.frac (37519361472949698372540873541437558635653005272992764501214615584018701416668487418974564339067) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37519361472949698372540873541437558635653005272992764501214615584018701416668487418974564339067 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37519361472949698372540873541437558635653005272992764501214615584018701416668487418974564339067 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082P03AtanDown ^ 2)) * q11EdgeS005G004082P03AtanH2)) = q11EdgeS005G004082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P03AtanDown ^ 2) 1 4 q11EdgeS005G004082P03AtanH2 q11EdgeS005G004082P03AtanH1 q11EdgeS005G004082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_24e412c74fd0c990 : q11EdgeS005G004082P03AtanH0 = N3.frac (8517237781423369582136394661221424781275282884262475970593427211904592133311604372836553380666588841811213414469924853) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G004082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P03AtanH0_exact : hsum (-q11EdgeS005G004082P03AtanDown ^ 2) 0 6 = q11EdgeS005G004082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G004082P03AtanDown = N3.frac (-20494586681) (274877906944) := by simp only [q11EdgeS005G004082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20494586681 : Int) * (-20494586681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420028083225022595761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P03AtanDown ^ 2) = (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) := pow_two q11EdgeS005G004082P03AtanDown
  have hBridge8 : (q11EdgeS005G004082P03AtanDown ^ 2) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P03AtanDown ^ 2)) = N3.frac (-420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P03AtanH0 = N3.frac (8517237781423369582136394661221424781275282884262475970593427211904592133311604372836553380666588841811213414469924853) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_24e412c74fd0c990
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P03AtanH1 = N3.frac (37519361472949698372540873541437558635653005272992764501214615584018701416668487418974564339067) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_470965af8cbe7fc9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-420028083225022595761 : Int) * (37519361472949698372540873541437558635653005272992764501214615584018701416668487418974564339067 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-15759185483309822272784960465926583387298151497697323434125078452371987828260300197848655156925701650971959680894987 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P03AtanDown ^ 2)) * q11EdgeS005G004082P03AtanH1) = N3.frac (-15759185483309822272784960465926583387298151497697323434125078452371987828260300197848655156925701650971959680894987) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-15759185483309822272784960465926583387298151497697323434125078452371987828260300197848655156925701650971959680894987 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8517237781423369582136394661221424781275282884262475970593427211904592133311604372836553380666588841811213414469924853 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082P03AtanDown ^ 2)) * q11EdgeS005G004082P03AtanH1)) = N3.frac (8517237781423369582136394661221424781275282884262475970593427211904592133311604372836553380666588841811213414469924853) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8517237781423369582136394661221424781275282884262475970593427211904592133311604372836553380666588841811213414469924853 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8517237781423369582136394661221424781275282884262475970593427211904592133311604372836553380666588841811213414469924853 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082P03AtanDown ^ 2)) * q11EdgeS005G004082P03AtanH1)) = q11EdgeS005G004082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P03AtanDown ^ 2) 0 5 q11EdgeS005G004082P03AtanH1 q11EdgeS005G004082P03AtanH0 q11EdgeS005G004082P03AtanH1_exact hBridge33
theorem q11EdgeS005G004082P03AtanP0_exact : (q11EdgeS005G004082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G004082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G004082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_377b0f51f37e010c : q11EdgeS005G004082P03AtanP1 = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G004082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P03AtanP1_exact : (q11EdgeS005G004082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G004082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G004082P03AtanP1 = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_377b0f51f37e010c
  have hBridge2 : q11EdgeS005G004082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P03AtanDown = N3.frac (-20494586681) (274877906944) := by simp only [q11EdgeS005G004082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20494586681 : Int) * (-20494586681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420028083225022595761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P03AtanDown ^ 2) = (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) := pow_two q11EdgeS005G004082P03AtanDown
  have hBridge10 : (q11EdgeS005G004082P03AtanDown ^ 2) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (420028083225022595761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420028083225022595761 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P03AtanP0 * (q11EdgeS005G004082P03AtanDown ^ 2)) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (420028083225022595761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (420028083225022595761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P03AtanP0 * (q11EdgeS005G004082P03AtanDown ^ 2)) = q11EdgeS005G004082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P03AtanDown ^ 2) 0 q11EdgeS005G004082P03AtanP0 q11EdgeS005G004082P03AtanP1 q11EdgeS005G004082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0bf5ee4860e0ee6a : q11EdgeS005G004082P03AtanP2 = N3.frac (176423590697686508108988680929018415169121) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G004082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P03AtanP2_exact : (q11EdgeS005G004082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G004082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G004082P03AtanP2 = N3.frac (176423590697686508108988680929018415169121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0bf5ee4860e0ee6a
  have hBridge2 : q11EdgeS005G004082P03AtanP1 = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_377b0f51f37e010c
  have hBridge3 : q11EdgeS005G004082P03AtanDown = N3.frac (-20494586681) (274877906944) := by simp only [q11EdgeS005G004082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20494586681 : Int) * (-20494586681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420028083225022595761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P03AtanDown ^ 2) = (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) := pow_two q11EdgeS005G004082P03AtanDown
  have hBridge10 : (q11EdgeS005G004082P03AtanDown ^ 2) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (420028083225022595761 : Int) * (420028083225022595761 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (176423590697686508108988680929018415169121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P03AtanP1 * (q11EdgeS005G004082P03AtanDown ^ 2)) = N3.frac (176423590697686508108988680929018415169121) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176423590697686508108988680929018415169121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (176423590697686508108988680929018415169121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P03AtanP1 * (q11EdgeS005G004082P03AtanDown ^ 2)) = q11EdgeS005G004082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P03AtanDown ^ 2) 1 q11EdgeS005G004082P03AtanP1 q11EdgeS005G004082P03AtanP2 q11EdgeS005G004082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_448764897417a149 : q11EdgeS005G004082P03AtanP3 = N3.frac (74102862636425190868252101791426872474399135196168985232696081) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G004082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P03AtanP3_exact : (q11EdgeS005G004082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G004082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G004082P03AtanP3 = N3.frac (74102862636425190868252101791426872474399135196168985232696081) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_448764897417a149
  have hBridge2 : q11EdgeS005G004082P03AtanP2 = N3.frac (176423590697686508108988680929018415169121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0bf5ee4860e0ee6a
  have hBridge3 : q11EdgeS005G004082P03AtanDown = N3.frac (-20494586681) (274877906944) := by simp only [q11EdgeS005G004082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20494586681 : Int) * (-20494586681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420028083225022595761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P03AtanDown ^ 2) = (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) := pow_two q11EdgeS005G004082P03AtanDown
  have hBridge10 : (q11EdgeS005G004082P03AtanDown ^ 2) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176423590697686508108988680929018415169121 : Int) * (420028083225022595761 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (74102862636425190868252101791426872474399135196168985232696081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P03AtanP2 * (q11EdgeS005G004082P03AtanDown ^ 2)) = N3.frac (74102862636425190868252101791426872474399135196168985232696081) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74102862636425190868252101791426872474399135196168985232696081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (74102862636425190868252101791426872474399135196168985232696081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P03AtanP2 * (q11EdgeS005G004082P03AtanDown ^ 2)) = q11EdgeS005G004082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P03AtanDown ^ 2) 2 q11EdgeS005G004082P03AtanP2 q11EdgeS005G004082P03AtanP3 q11EdgeS005G004082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_16a86eeec579dccc : q11EdgeS005G004082P03AtanP4 = N3.frac (31125283354664817397070252315037856390158208393503902231960164823905271755031912641) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G004082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P03AtanP4_exact : (q11EdgeS005G004082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G004082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G004082P03AtanP4 = N3.frac (31125283354664817397070252315037856390158208393503902231960164823905271755031912641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_16a86eeec579dccc
  have hBridge2 : q11EdgeS005G004082P03AtanP3 = N3.frac (74102862636425190868252101791426872474399135196168985232696081) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_448764897417a149
  have hBridge3 : q11EdgeS005G004082P03AtanDown = N3.frac (-20494586681) (274877906944) := by simp only [q11EdgeS005G004082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20494586681 : Int) * (-20494586681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420028083225022595761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P03AtanDown ^ 2) = (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) := pow_two q11EdgeS005G004082P03AtanDown
  have hBridge10 : (q11EdgeS005G004082P03AtanDown ^ 2) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74102862636425190868252101791426872474399135196168985232696081 : Int) * (420028083225022595761 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (31125283354664817397070252315037856390158208393503902231960164823905271755031912641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P03AtanP3 * (q11EdgeS005G004082P03AtanDown ^ 2)) = N3.frac (31125283354664817397070252315037856390158208393503902231960164823905271755031912641) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31125283354664817397070252315037856390158208393503902231960164823905271755031912641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (31125283354664817397070252315037856390158208393503902231960164823905271755031912641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P03AtanP3 * (q11EdgeS005G004082P03AtanDown ^ 2)) = q11EdgeS005G004082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P03AtanDown ^ 2) 3 q11EdgeS005G004082P03AtanP3 q11EdgeS005G004082P03AtanP4 q11EdgeS005G004082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6fc2e3117f344afb : q11EdgeS005G004082P03AtanP5 = N3.frac (13073493107295564413099791095001482504392490318132494933677075173667401692684667585912094298870408914801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G004082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P03AtanP5_exact : (q11EdgeS005G004082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G004082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G004082P03AtanP5 = N3.frac (13073493107295564413099791095001482504392490318132494933677075173667401692684667585912094298870408914801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6fc2e3117f344afb
  have hBridge2 : q11EdgeS005G004082P03AtanP4 = N3.frac (31125283354664817397070252315037856390158208393503902231960164823905271755031912641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_16a86eeec579dccc
  have hBridge3 : q11EdgeS005G004082P03AtanDown = N3.frac (-20494586681) (274877906944) := by simp only [q11EdgeS005G004082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20494586681 : Int) * (-20494586681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420028083225022595761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P03AtanDown ^ 2) = (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) := pow_two q11EdgeS005G004082P03AtanDown
  have hBridge10 : (q11EdgeS005G004082P03AtanDown ^ 2) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31125283354664817397070252315037856390158208393503902231960164823905271755031912641 : Int) * (420028083225022595761 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (13073493107295564413099791095001482504392490318132494933677075173667401692684667585912094298870408914801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P03AtanP4 * (q11EdgeS005G004082P03AtanDown ^ 2)) = N3.frac (13073493107295564413099791095001482504392490318132494933677075173667401692684667585912094298870408914801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13073493107295564413099791095001482504392490318132494933677075173667401692684667585912094298870408914801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (13073493107295564413099791095001482504392490318132494933677075173667401692684667585912094298870408914801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P03AtanP4 * (q11EdgeS005G004082P03AtanDown ^ 2)) = q11EdgeS005G004082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P03AtanDown ^ 2) 4 q11EdgeS005G004082P03AtanP4 q11EdgeS005G004082P03AtanP5 q11EdgeS005G004082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dab666332cc3fd97 : q11EdgeS005G004082P03AtanP6 = N3.frac (5491234250912900589504514932211235083002082933202877242740828722141607804686264652559083879897123855805603100643036112758561) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G004082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P03AtanP6_exact : (q11EdgeS005G004082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G004082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G004082P03AtanP6 = N3.frac (5491234250912900589504514932211235083002082933202877242740828722141607804686264652559083879897123855805603100643036112758561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dab666332cc3fd97
  have hBridge2 : q11EdgeS005G004082P03AtanP5 = N3.frac (13073493107295564413099791095001482504392490318132494933677075173667401692684667585912094298870408914801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6fc2e3117f344afb
  have hBridge3 : q11EdgeS005G004082P03AtanDown = N3.frac (-20494586681) (274877906944) := by simp only [q11EdgeS005G004082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20494586681 : Int) * (-20494586681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420028083225022595761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P03AtanDown ^ 2) = (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanDown) := pow_two q11EdgeS005G004082P03AtanDown
  have hBridge10 : (q11EdgeS005G004082P03AtanDown ^ 2) = N3.frac (420028083225022595761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13073493107295564413099791095001482504392490318132494933677075173667401692684667585912094298870408914801 : Int) * (420028083225022595761 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (5491234250912900589504514932211235083002082933202877242740828722141607804686264652559083879897123855805603100643036112758561 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P03AtanP5 * (q11EdgeS005G004082P03AtanDown ^ 2)) = N3.frac (5491234250912900589504514932211235083002082933202877242740828722141607804686264652559083879897123855805603100643036112758561) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5491234250912900589504514932211235083002082933202877242740828722141607804686264652559083879897123855805603100643036112758561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (5491234250912900589504514932211235083002082933202877242740828722141607804686264652559083879897123855805603100643036112758561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P03AtanP5 * (q11EdgeS005G004082P03AtanDown ^ 2)) = q11EdgeS005G004082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P03AtanDown ^ 2) 5 q11EdgeS005G004082P03AtanP5 q11EdgeS005G004082P03AtanP6 q11EdgeS005G004082P03AtanP5_exact hBridge19
def q11EdgeS005G004082P03AtanSeries : QI := ⟨((-171459265477029790987324502869631427986038440008711358953323444394891984711035187623613899093978075894112754008672743692643041106311291507911514449257889 : Rat) / (45045 * 2 ^ 494)), ((-171459265474933622259633140473931120104333044397078807512305828830960455263068918752576935236810767626874219326099230606271395402552031306292629300304479 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G004082P03AtanShifted : QI := ⟨((125036788340788225984096955776759324920457557516569571007013172715526481018550827914216882147332783617180948393447093545215601559062317549470793666262326717155417142831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((125036788340988132212161995103393585060763150305382212055499295259719194127376684461903721301274886249745229500922739668932800848454429143406013372639903973611564550609 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G004082P03AtanPositive : QI := ⟨((125036788340788225984096955776759324920457557516569571007013172715526481018550827914216882147332783617180948393447093545215601559062317549470793666262326717155417142831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((125036788340988132212161995103393585060763150305382212055499295259719194127376684461903721301274886249745229500922739668932800848454429143406013372639903973611564550609 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G004082P03AtanValue : QI := ⟨((625710006783 : Rat) / 1099511627776), ((625710006785 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_55bf4e2c958fac9a : q11EdgeS005G004082P03AtanSeries.lo = N3.frac (-171459265477029790987324502869631427986038440008711358953323444394891984711035187623613899093978075894112754008672743692643041106311291507911514449257889) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G004082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_06efc4309ec466a2 : q11EdgeS005G004082P03AtanSeries.hi = N3.frac (-171459265474933622259633140473931120104333044397078807512305828830960455263068918752576935236810767626874219326099230606271395402552031306292629300304479) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G004082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P03AtanSeries_exact : atser q11EdgeS005G004082P03AtanRatio = q11EdgeS005G004082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G004082P03AtanRatio q11EdgeS005G004082P03AtanDown q11EdgeS005G004082P03AtanUp q11EdgeS005G004082P03AtanH0 q11EdgeS005G004082P03AtanP6 q11EdgeS005G004082P03AtanSeries
    q11EdgeS005G004082P03AtanDown_exact q11EdgeS005G004082P03AtanUp_exact q11EdgeS005G004082P03AtanH0_exact q11EdgeS005G004082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P03AtanDown = N3.frac (-20494586681) (274877906944) := by simp only [q11EdgeS005G004082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082P03AtanUp = N3.frac (-81978346723) (1099511627776) := by simp only [q11EdgeS005G004082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082P03AtanH0 = N3.frac (8517237781423369582136394661221424781275282884262475970593427211904592133311604372836553380666588841811213414469924853) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_24e412c74fd0c990
  have hBridge7 : q11EdgeS005G004082P03AtanP6 = N3.frac (5491234250912900589504514932211235083002082933202877242740828722141607804686264652559083879897123855805603100643036112758561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dab666332cc3fd97
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-20494586681 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-20494586681 : Int) * (8517237781423369582136394661221424781275282884262475970593427211904592133311604372836553380666588841811213414469924853 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-174557267994069379460193089549228119514167750794313004535006601003242818578105383402277385105354994579087310360643854567364682893 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanH0) = N3.frac (-174557267994069379460193089549228119514167750794313004535006601003242818578105383402277385105354994579087310360643854567364682893) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G004082P03AtanDown) = N3.frac (20494586681) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-20494586681) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (20494586681 : Int) * (5491234250912900589504514932211235083002082933202877242740828722141607804686264652559083879897123855805603100643036112758561 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (112540576341010544512736280119061996410654418378077100609954192263705645109848768931978493050501398225400877831611070451943618439326041 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G004082P03AtanDown) * q11EdgeS005G004082P03AtanP6) = N3.frac (112540576341010544512736280119061996410654418378077100609954192263705645109848768931978493050501398225400877831611070451943618439326041) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (112540576341010544512736280119061996410654418378077100609954192263705645109848768931978493050501398225400877831611070451943618439326041 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (112540576341010544512736280119061996410654418378077100609954192263705645109848768931978493050501398225400877831611070451943618439326041 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G004082P03AtanDown) * q11EdgeS005G004082P03AtanP6) / (13 : Rat)) = N3.frac (112540576341010544512736280119061996410654418378077100609954192263705645109848768931978493050501398225400877831611070451943618439326041) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-174557267994069379460193089549228119514167750794313004535006601003242818578105383402277385105354994579087310360643854567364682893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (112540576341010544512736280119061996410654418378077100609954192263705645109848768931978493050501398225400877831611070451943618439326041 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-171459265477029790987324502869631427986038440008711358953323444394891984711035187623613899093978075894112754008672743692643041106311291507911514449257889 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanH0) - (((-q11EdgeS005G004082P03AtanDown) * q11EdgeS005G004082P03AtanP6) / (13 : Rat))) = N3.frac (-171459265477029790987324502869631427986038440008711358953323444394891984711035187623613899093978075894112754008672743692643041106311291507911514449257889) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-174557267994069379460193089549228119514167750794313004535006601003242818578105383402277385105354994579087310360643854567364682893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (112540576341010544512736280119061996410654418378077100609954192263705645109848768931978493050501398225400877831611070451943618439326041 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-171459265477029011081130459666557954723617214909076233118204084320584757728482800143493287842009377283155914033983041664559668041593059538635729919793759 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanH0) + (((-q11EdgeS005G004082P03AtanDown) * q11EdgeS005G004082P03AtanP6) / (13 : Rat))) = N3.frac (-171459265477029011081130459666557954723617214909076233118204084320584757728482800143493287842009377283155914033983041664559668041593059538635729919793759) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-81978346723 : Int) * 274877906944 - (-20494586681 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G004082P03AtanUp - q11EdgeS005G004082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-171459265477029011081130459666557954723617214909076233118204084320584757728482800143493287842009377283155914033983041664559668041593059538635729919793759 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-171459265474933622259633140473931120104333044397078807512305828830960455263068918752576935236810767626874219326099230606271395402552031306292629300304479 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanH0) + (((-q11EdgeS005G004082P03AtanDown) * q11EdgeS005G004082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G004082P03AtanUp - q11EdgeS005G004082P03AtanDown)) = N3.frac (-171459265474933622259633140473931120104333044397078807512305828830960455263068918752576935236810767626874219326099230606271395402552031306292629300304479) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G004082P03AtanSeries.lo = N3.frac (-171459265477029790987324502869631427986038440008711358953323444394891984711035187623613899093978075894112754008672743692643041106311291507911514449257889) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55bf4e2c958fac9a
  have hBridge53 : q11EdgeS005G004082P03AtanSeries.hi = N3.frac (-171459265474933622259633140473931120104333044397078807512305828830960455263068918752576935236810767626874219326099230606271395402552031306292629300304479) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06efc4309ec466a2
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-171459265477029790987324502869631427986038440008711358953323444394891984711035187623613899093978075894112754008672743692643041106311291507911514449257889 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-171459265477029790987324502869631427986038440008711358953323444394891984711035187623613899093978075894112754008672743692643041106311291507911514449257889 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanH0) - (((-q11EdgeS005G004082P03AtanDown) * q11EdgeS005G004082P03AtanP6) / (13 : Rat))) = q11EdgeS005G004082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-171459265474933622259633140473931120104333044397078807512305828830960455263068918752576935236810767626874219326099230606271395402552031306292629300304479 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-171459265474933622259633140473931120104333044397078807512305828830960455263068918752576935236810767626874219326099230606271395402552031306292629300304479 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G004082P03AtanDown * q11EdgeS005G004082P03AtanH0) + (((-q11EdgeS005G004082P03AtanDown) * q11EdgeS005G004082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G004082P03AtanUp - q11EdgeS005G004082P03AtanDown)) = q11EdgeS005G004082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_edde58190665d217 : q11EdgeS005G004082P03AtanShifted.lo = N3.frac (125036788340788225984096955776759324920457557516569571007013172715526481018550827914216882147332783617180948393447093545215601559062317549470793666262326717155417142831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G004082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_37d5469a7976392b : q11EdgeS005G004082P03AtanShifted.hi = N3.frac (125036788340988132212161995103393585060763150305382212055499295259719194127376684461903721301274886249745229500922739668932800848454429143406013372639903973611564550609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G004082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P03AtanShifted_exact : atanS q11EdgeS005G004082P03AtanReduced = q11EdgeS005G004082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G004082P03AtanReduced q11EdgeS005G004082P03AtanRatio q11EdgeS005G004082P03AtanIndex q11EdgeS005G004082P03AtanSeries q11EdgeS005G004082P03AtanShifted
    q11EdgeS005G004082P03AtanIndex_exact q11EdgeS005G004082P03AtanRatio_exact q11EdgeS005G004082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082P03AtanSeries.lo = N3.frac (-171459265477029790987324502869631427986038440008711358953323444394891984711035187623613899093978075894112754008672743692643041106311291507911514449257889) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55bf4e2c958fac9a
  have hBridge9 : q11EdgeS005G004082P03AtanSeries.hi = N3.frac (-171459265474933622259633140473931120104333044397078807512305828830960455263068918752576935236810767626874219326099230606271395402552031306292629300304479) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06efc4309ec466a2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-171459265477029790987324502869631427986038440008711358953323444394891984711035187623613899093978075894112754008672743692643041106311291507911514449257889 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (125036788340788225984096955776759324920457557516569571007013172715526481018550827914216882147332783617180948393447093545215601559062317549470793666262326717155417142831 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G004082P03AtanSeries.lo) = N3.frac (125036788340788225984096955776759324920457557516569571007013172715526481018550827914216882147332783617180948393447093545215601559062317549470793666262326717155417142831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-171459265474933622259633140473931120104333044397078807512305828830960455263068918752576935236810767626874219326099230606271395402552031306292629300304479 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (125036788340988132212161995103393585060763150305382212055499295259719194127376684461903721301274886249745229500922739668932800848454429143406013372639903973611564550609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G004082P03AtanSeries.hi) = N3.frac (125036788340988132212161995103393585060763150305382212055499295259719194127376684461903721301274886249745229500922739668932800848454429143406013372639903973611564550609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G004082P03AtanShifted.lo = N3.frac (125036788340788225984096955776759324920457557516569571007013172715526481018550827914216882147332783617180948393447093545215601559062317549470793666262326717155417142831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_edde58190665d217
  have hBridge21 : q11EdgeS005G004082P03AtanShifted.hi = N3.frac (125036788340988132212161995103393585060763150305382212055499295259719194127376684461903721301274886249745229500922739668932800848454429143406013372639903973611564550609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_37d5469a7976392b
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (125036788340788225984096955776759324920457557516569571007013172715526481018550827914216882147332783617180948393447093545215601559062317549470793666262326717155417142831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (125036788340788225984096955776759324920457557516569571007013172715526481018550827914216882147332783617180948393447093545215601559062317549470793666262326717155417142831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G004082P03AtanSeries.lo) = q11EdgeS005G004082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (125036788340988132212161995103393585060763150305382212055499295259719194127376684461903721301274886249745229500922739668932800848454429143406013372639903973611564550609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (125036788340988132212161995103393585060763150305382212055499295259719194127376684461903721301274886249745229500922739668932800848454429143406013372639903973611564550609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G004082P03AtanSeries.hi) = q11EdgeS005G004082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G004082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c24c430ce61515c2 : q11EdgeS005G004082P03AtanPositive.lo = N3.frac (125036788340788225984096955776759324920457557516569571007013172715526481018550827914216882147332783617180948393447093545215601559062317549470793666262326717155417142831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G004082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea9330027780c384 : q11EdgeS005G004082P03AtanPositive.hi = N3.frac (125036788340988132212161995103393585060763150305382212055499295259719194127376684461903721301274886249745229500922739668932800848454429143406013372639903973611564550609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G004082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P03AtanPositive_exact : atanP q11EdgeS005G004082P03AtanMagnitude = q11EdgeS005G004082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G004082P03AtanMagnitude q11EdgeS005G004082P03AtanReduced q11EdgeS005G004082P03AtanShifted q11EdgeS005G004082P03AtanPositive
    q11EdgeS005G004082P03AtanReduced_exact q11EdgeS005G004082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P03AtanMagnitude = N3.frac (96293775300064948071) (150536349559375000000) := by simp only [q11EdgeS005G004082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (150536349559375000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (96293775300064948071 : Int) * 1 ≤ (1 : Int) * 150536349559375000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G004082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P03AtanShifted.lo = N3.frac (125036788340788225984096955776759324920457557516569571007013172715526481018550827914216882147332783617180948393447093545215601559062317549470793666262326717155417142831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_edde58190665d217
  have hBridge10 : q11EdgeS005G004082P03AtanShifted.hi = N3.frac (125036788340988132212161995103393585060763150305382212055499295259719194127376684461903721301274886249745229500922739668932800848454429143406013372639903973611564550609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_37d5469a7976392b
  have hBridge11 : q11EdgeS005G004082P03AtanPositive.lo = N3.frac (125036788340788225984096955776759324920457557516569571007013172715526481018550827914216882147332783617180948393447093545215601559062317549470793666262326717155417142831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c24c430ce61515c2
  have hBridge12 : q11EdgeS005G004082P03AtanPositive.hi = N3.frac (125036788340988132212161995103393585060763150305382212055499295259719194127376684461903721301274886249745229500922739668932800848454429143406013372639903973611564550609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ea9330027780c384
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (125036788340788225984096955776759324920457557516569571007013172715526481018550827914216882147332783617180948393447093545215601559062317549470793666262326717155417142831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (125036788340788225984096955776759324920457557516569571007013172715526481018550827914216882147332783617180948393447093545215601559062317549470793666262326717155417142831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G004082P03AtanShifted.lo = q11EdgeS005G004082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (125036788340988132212161995103393585060763150305382212055499295259719194127376684461903721301274886249745229500922739668932800848454429143406013372639903973611564550609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (125036788340988132212161995103393585060763150305382212055499295259719194127376684461903721301274886249745229500922739668932800848454429143406013372639903973611564550609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G004082P03AtanShifted.hi = q11EdgeS005G004082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G004082P03AtanValue_exact : atanI q11EdgeS005G004082P03AtanArgument = q11EdgeS005G004082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G004082P03AtanArgument q11EdgeS005G004082P03AtanMagnitude q11EdgeS005G004082P03AtanPositive q11EdgeS005G004082P03AtanValue
    q11EdgeS005G004082P03AtanMagnitude_exact q11EdgeS005G004082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P03AtanArgument = N3.frac (96293775300064948071) (150536349559375000000) := by simp only [q11EdgeS005G004082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (150536349559375000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 150536349559375000000 ≤ (96293775300064948071 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G004082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P03AtanPositive.lo = N3.frac (125036788340788225984096955776759324920457557516569571007013172715526481018550827914216882147332783617180948393447093545215601559062317549470793666262326717155417142831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c24c430ce61515c2
  have hBridge10 : q11EdgeS005G004082P03AtanPositive.hi = N3.frac (125036788340988132212161995103393585060763150305382212055499295259719194127376684461903721301274886249745229500922739668932800848454429143406013372639903973611564550609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ea9330027780c384
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (625710006783 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (125036788340788225984096955776759324920457557516569571007013172715526481018550827914216882147332783617180948393447093545215601559062317549470793666262326717155417142831 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20298361486885182305133418145306856370651021894920613689620492970996911344141735142643719258943580392790611089409738461130078410503995854486503180687047090407898873856 rfl
  have hInt13 : (125036788340788225984096955776759324920457557516569571007013172715526481018550827914216882147332783617180948393447093545215601559062317549470793666262326717155417142831 : Int) * 1099511627776 < ((625710006783 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 199419081402152114667654155629744981508170233318116301139208765226385697992008799792230012635579850608606895336158638614378443565235911663672623347312952909592101126143 rfl
  have hBridge14 : (rdn q11EdgeS005G004082P03AtanPositive.lo) = N3.frac (625710006783) 1099511627776 := root129_rdn_cert (625710006783 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((625710006785 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (125036788340988132212161995103393585060763150305382212055499295259719194127376684461903721301274886249745229500922739668932800848454429143406013372639903973611564550609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20380140820199570157436162647091491795824128188455637972731720896505266872615485850941900155227694827184776429483831952932664616319437191730114365981888578199522115583 rfl
  have hInt17 : (125036788340988132212161995103393585060763150305382212055499295259719194127376684461903721301274886249745229500922739668932800848454429143406013372639903973611564550609 : Int) * 1099511627776 ≤ (625710006785 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 199337302068837726815351411127960346082997127024581276856097537300877342463535049083931831739295736174212729996084545122575857359420470326429012162018111421800477884416 rfl
  have hBridge18 : (rup q11EdgeS005G004082P03AtanPositive.hi) = N3.frac (625710006785) 1099511627776 := root129_rup_cert (625710006785 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G004082P03AtanValue.lo = N3.frac (625710006783) (1099511627776) := by simp only [q11EdgeS005G004082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G004082P03AtanValue.hi = N3.frac (625710006785) (1099511627776) := by simp only [q11EdgeS005G004082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (625710006783 : Int) * 1099511627776 = (625710006783 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G004082P03AtanPositive.lo) = q11EdgeS005G004082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (625710006785 : Int) * 1099511627776 = (625710006785 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G004082P03AtanPositive.hi) = q11EdgeS005G004082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G004082P03 : EV := ⟨⟨((72093446675 : Rat) / 549755813888), ((72093446677 : Rat) / 549755813888)⟩, ⟨((20071349271 : Rat) / 68719476736), ((321141588337 : Rat) / 1099511627776)⟩, ⟨((625710006783 : Rat) / 1099511627776), ((625710006785 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G004082P03AtU_exact : edge q11EdgeS005G004082P03U q11EdgeS005G004082Y = q11EdgeS005G004082P03 := by
  refine q11Edge082_exact q11EdgeS005G004082P03U q11EdgeS005G004082Y q11EdgeS005G004082P03LogArgument q11EdgeS005G004082P03AtanArgument q11EdgeS005G004082P03LogValue q11EdgeS005G004082P03AtanValue q11EdgeS005G004082P03
    q11EdgeS005G004082P03LogArgument_exact q11EdgeS005G004082P03AtanArgument_exact q11EdgeS005G004082P03LogValue_exact q11EdgeS005G004082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P03U = N3.frac (96293775300064948071) (133437306114467301250) := by simp only [q11EdgeS005G004082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (133437306114467301250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 133437306114467301250 ≤ (96293775300064948071 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G004082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (106749844891573841 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 106749844891573841 ≤ (120429079647500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G004082P03LogValue.lo = N3.frac (20071349271) (34359738368) := by simp only [q11EdgeS005G004082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G004082P03LogValue.hi = N3.frac (321141588337) (549755813888) := by simp only [q11EdgeS005G004082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (20071349271 : Int) * (68719476736 : Int) = (20071349271 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P03LogValue.lo) = N3.frac (20071349271) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (321141588337 : Int) * (1099511627776 : Int) = (321141588337 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P03LogValue.hi) = N3.frac (321141588337) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G004082P03AtanValue.lo = N3.frac (625710006783) (1099511627776) := by simp only [q11EdgeS005G004082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G004082P03AtanValue.hi = N3.frac (625710006785) (1099511627776) := by simp only [q11EdgeS005G004082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((20071349271 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-48648127465 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P03LogValue.lo) - (1 : Rat)) = N3.frac (-48648127465) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (133437306114467301250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1833948370649529252256415744000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (96293775300064948071 : Int) * (-48648127465 : Int) * (1833948370649529252256415744000 : Int) = (-936902370976725643307322774003 : Int) * 133437306114467301250 * 68719476736 := by decide +kernel
  have hBridge47 : (q11EdgeS005G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P03LogValue.lo) - (1 : Rat))) = N3.frac (-936902370976725643307322774003) (1833948370649529252256415744000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (120429079647500000 : Int) * (625710006783 : Int) * (3667896741299058504512831488 : Int) = (2354802507597114757781015625 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G004082Y * q11EdgeS005G004082P03AtanValue.lo) = N3.frac (2354802507597114757781015625) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1833948370649529252256415744000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1833948370649529252256415744000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-936902370976725643307322774003 : Int) * 3667896741299058504512831488 + (2354802507597114757781015625 : Int) * 1833948370649529252256415744000) * (1833948370649529252256415744000 : Int) = (240498882821831735583185038497 : Int) * 1833948370649529252256415744000 * 3667896741299058504512831488 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P03AtanValue.lo)) = N3.frac (240498882821831735583185038497) (1833948370649529252256415744000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((321141588337 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-778370039439 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P03LogValue.hi) - (1 : Rat)) = N3.frac (-778370039439) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (133437306114467301250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (146715869651962340180513259520000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (96293775300064948071 : Int) * (-778370039439 : Int) * (146715869651962340180513259520000 : Int) = (-74952189678041757689285756972169 : Int) * 133437306114467301250 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P03LogValue.hi) - (1 : Rat))) = N3.frac (-74952189678041757689285756972169) (146715869651962340180513259520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (120429079647500000 : Int) * (625710006785 : Int) * (3667896741299058504512831488 : Int) = (2354802507604641575258984375 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G004082Y * q11EdgeS005G004082P03AtanValue.hi) = N3.frac (2354802507604641575258984375) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (146715869651962340180513259520000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (146715869651962340180513259520000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-74952189678041757689285756972169 : Int) * 3667896741299058504512831488 + (2354802507604641575258984375 : Int) * 146715869651962340180513259520000) * (146715869651962340180513259520000 : Int) = (19239910626143905321073618027831 : Int) * 146715869651962340180513259520000 * 3667896741299058504512831488 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P03AtanValue.hi)) = N3.frac (19239910626143905321073618027831) (146715869651962340180513259520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1833948370649529252256415744000 : Nat) := by decide +kernel
  have hInt79 : (144186893350 : Int) * 1833948370649529252256415744000 ≤ (240498882821831735583185038497 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (240498882821831735583185038497 : Int) * 1099511627776 < ((144186893350 : Int)+1) * 1833948370649529252256415744000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P03AtanValue.lo))) = N3.frac (144186893350) 1099511627776 := root129_rdn_cert (144186893350 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (146715869651962340180513259520000 : Nat) := by decide +kernel
  have hInt83 : ((144186893354 : Int)-1) * 146715869651962340180513259520000 < (19239910626143905321073618027831 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (19239910626143905321073618027831 : Int) * 1099511627776 ≤ (144186893354 : Int) * 146715869651962340180513259520000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P03AtanValue.hi))) = N3.frac (144186893354) 1099511627776 := root129_rup_cert (144186893354 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G004082P03.g.lo = N3.frac (72093446675) (549755813888) := by simp only [q11EdgeS005G004082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (144186893350 : Int) * 549755813888 = (72093446675 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P03AtanValue.lo))) = q11EdgeS005G004082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G004082P03.g.hi = N3.frac (72093446677) (549755813888) := by simp only [q11EdgeS005G004082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (144186893354 : Int) * 549755813888 = (72093446677 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P03AtanValue.hi))) = q11EdgeS005G004082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G004082P03.l.lo = N3.frac (20071349271) (68719476736) := by simp only [q11EdgeS005G004082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (20071349271 : Int) * 68719476736 = (20071349271 : Int) * 68719476736 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P03LogValue.lo) = q11EdgeS005G004082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G004082P03.l.hi = N3.frac (321141588337) (1099511627776) := by simp only [q11EdgeS005G004082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (321141588337 : Int) * 1099511627776 = (321141588337 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P03LogValue.hi) = q11EdgeS005G004082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G004082P03.a.lo = N3.frac (625710006783) (1099511627776) := by simp only [q11EdgeS005G004082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (625710006783 : Int) * 1099511627776 = (625710006783 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G004082P03AtanValue.lo = q11EdgeS005G004082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G004082P03.a.hi = N3.frac (625710006785) (1099511627776) := by simp only [q11EdgeS005G004082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (625710006785 : Int) * 1099511627776 = (625710006785 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G004082P03AtanValue.hi = q11EdgeS005G004082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G004082P03_exact : edge (q11EdgeS005G004082X - pinnedEdge 3) q11EdgeS005G004082Y = q11EdgeS005G004082P03 := by
  rw [q11EdgeS005G004082P03U_exact]
  exact q11EdgeS005G004082P03AtU_exact

end Li2Lean.P0.Q11Data
end
