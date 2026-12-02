/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G008.Coordinates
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

def q11EdgeS005G008082P03U : Rat := ((302248132807593728079 : Rat) / 640724157884941011250)
def q11EdgeS005G008082P03LogArgument : Rat := ((629241529524557802698334088988537793030241 : Rat) / 410527446497366816638888125892172626562500)
def q11EdgeS005G008082P03AtanArgument : Rat := ((302248132807593728079 : Rat) / 733408205393750000000)
theorem q11EdgeS005G008082P03U_exact : q11EdgeS005G008082X - pinnedEdge 3 = q11EdgeS005G008082P03U := by
  have hBridge1 : q11EdgeS005G008082X = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (640724157884941011250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2810802925942727440441 : Int) * 32 - (20 : Int) * 2562896631539764045000) * (640724157884941011250 : Int) = (302248132807593728079 : Int) * 2562896631539764045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082X - pinnedEdge 3) = N3.frac (302248132807593728079) (640724157884941011250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G008082P03U = N3.frac (302248132807593728079) (640724157884941011250) := by simp only [q11EdgeS005G008082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (640724157884941011250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (640724157884941011250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (302248132807593728079 : Int) * 640724157884941011250 = (302248132807593728079 : Int) * 640724157884941011250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G008082X - pinnedEdge 3) = q11EdgeS005G008082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G008082P03LogArgument_exact : q11EdgeS005G008082P03U ^ 2 + q11EdgeS005G008082Y ^ 2 = q11EdgeS005G008082P03LogArgument := by
  have hBridge1 : q11EdgeS005G008082P03U = N3.frac (302248132807593728079) (640724157884941011250) := by simp only [q11EdgeS005G008082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640724157884941011250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (640724157884941011250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (410527446497366816638888125892172626562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (302248132807593728079 : Int) * (302248132807593728079 : Int) * (410527446497366816638888125892172626562500 : Int) = (91353933785676816105795026488537793030241 : Int) * 640724157884941011250 * 640724157884941011250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P03U * q11EdgeS005G008082P03U) = N3.frac (91353933785676816105795026488537793030241) (410527446497366816638888125892172626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P03U ^ 2) = (q11EdgeS005G008082P03U * q11EdgeS005G008082P03U) := pow_two q11EdgeS005G008082P03U
  have hBridge8 : (q11EdgeS005G008082P03U ^ 2) = N3.frac (91353933785676816105795026488537793030241) (410527446497366816638888125892172626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (262737565758314762648888400570990481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (586726564315000000 : Int) * (586726564315000000 : Int) * (262737565758314762648888400570990481 : Int) = (344248061272883831419225000000000000 : Int) * 512579326307952809 * 512579326307952809 := by decide +kernel
  have hBridge14 : (q11EdgeS005G008082Y * q11EdgeS005G008082Y) = N3.frac (344248061272883831419225000000000000) (262737565758314762648888400570990481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G008082Y ^ 2) = (q11EdgeS005G008082Y * q11EdgeS005G008082Y) := pow_two q11EdgeS005G008082Y
  have hBridge16 : (q11EdgeS005G008082Y ^ 2) = N3.frac (344248061272883831419225000000000000) (262737565758314762648888400570990481) := hBridge15.trans hBridge14
  have hInt17 : (410527446497366816638888125892172626562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (262737565758314762648888400570990481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (410527446497366816638888125892172626562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((91353933785676816105795026488537793030241 : Int) * 262737565758314762648888400570990481 + (344248061272883831419225000000000000 : Int) * 410527446497366816638888125892172626562500) * (410527446497366816638888125892172626562500 : Int) = (629241529524557802698334088988537793030241 : Int) * 410527446497366816638888125892172626562500 * 262737565758314762648888400570990481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G008082P03U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = N3.frac (629241529524557802698334088988537793030241) (410527446497366816638888125892172626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082P03LogArgument = N3.frac (629241529524557802698334088988537793030241) (410527446497366816638888125892172626562500) := by simp only [q11EdgeS005G008082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (410527446497366816638888125892172626562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (410527446497366816638888125892172626562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (629241529524557802698334088988537793030241 : Int) * 410527446497366816638888125892172626562500 = (629241529524557802698334088988537793030241 : Int) * 410527446497366816638888125892172626562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G008082P03U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = q11EdgeS005G008082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G008082P03AtanArgument_exact : q11EdgeS005G008082P03U / q11EdgeS005G008082Y = q11EdgeS005G008082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G008082P03U = N3.frac (302248132807593728079) (640724157884941011250) := by simp only [q11EdgeS005G008082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (640724157884941011250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (733408205393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (586726564315000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (302248132807593728079 : Int) * 512579326307952809 * (733408205393750000000 : Int) = (302248132807593728079 : Int) * 640724157884941011250 * (586726564315000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P03U / q11EdgeS005G008082Y) = N3.frac (302248132807593728079) (733408205393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G008082P03AtanArgument = N3.frac (302248132807593728079) (733408205393750000000) := by simp only [q11EdgeS005G008082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (733408205393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (733408205393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (302248132807593728079 : Int) * 733408205393750000000 = (302248132807593728079 : Int) * 733408205393750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082P03U / q11EdgeS005G008082Y) = q11EdgeS005G008082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G008082P03LogK : Int := 1
def q11EdgeS005G008082P03LogDown : Rat := ((842645704075 : Rat) / 1099511627776)
def q11EdgeS005G008082P03LogUp : Rat := ((210661426019 : Rat) / 274877906944)
def q11EdgeS005G008082P03LogY : Rat := ((-256865923701 : Rat) / 1942157331851)
theorem q11EdgeS005G008082P03LogK_exact : logRed q11EdgeS005G008082P03LogArgument = q11EdgeS005G008082P03LogK := by
  have hBridge1 : q11EdgeS005G008082P03LogArgument = N3.frac (629241529524557802698334088988537793030241) (410527446497366816638888125892172626562500) := by simp only [q11EdgeS005G008082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (410527446497366816638888125892172626562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (95647474228012754623122713010878139650861 : Int) * 629241529524557802698334088988537793030241 + (-146604967565259992979535541131815144926131 : Int) * 410527446497366816638888125892172626562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G008082P03LogArgument.num = (629241529524557802698334088988537793030241 : Int) ∧ q11EdgeS005G008082P03LogArgument.den = (410527446497366816638888125892172626562500 : Nat) := N3.canonical hInt2 (95647474228012754623122713010878139650861) (-146604967565259992979535541131815144926131) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 629241529524557802698334088988537793030241 := by decide +kernel
  have hInt6 : (629241529524557802698334088988537793030241 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 629241529524557802698334088988537793030241 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 410527446497366816638888125892172626562500 := by decide +kernel
  have hInt9 : (410527446497366816638888125892172626562500 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 410527446497366816638888125892172626562500 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (410527446497366816638888125892172626562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (410527446497366816638888125892172626562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (629241529524557802698334088988537793030241 : Int) * 1 * (410527446497366816638888125892172626562500 : Int) = (629241529524557802698334088988537793030241 : Int) * 410527446497366816638888125892172626562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P03LogArgument / pow2z (0 : Int)) = N3.frac (629241529524557802698334088988537793030241) (410527446497366816638888125892172626562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (410527446497366816638888125892172626562500 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 410527446497366816638888125892172626562500 < (629241529524557802698334088988537793030241 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G008082P03LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G008082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G008082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 629241529524557802698334088988537793030241 : Int) - (Nat.log2 410527446497366816638888125892172626562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G008082P03LogArgument (0) he hBridge42
theorem q11EdgeS005G008082P03LogDown_exact : rdn (q11EdgeS005G008082P03LogArgument / pow2z q11EdgeS005G008082P03LogK) = q11EdgeS005G008082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G008082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G008082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P03LogArgument = N3.frac (629241529524557802698334088988537793030241) (410527446497366816638888125892172626562500) := by simp only [q11EdgeS005G008082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (410527446497366816638888125892172626562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (821054892994733633277776251784345253125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (629241529524557802698334088988537793030241 : Int) * 1 * (821054892994733633277776251784345253125000 : Int) = (629241529524557802698334088988537793030241 : Int) * 410527446497366816638888125892172626562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P03LogArgument / pow2z q11EdgeS005G008082P03LogK) = N3.frac (629241529524557802698334088988537793030241) (821054892994733633277776251784345253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (821054892994733633277776251784345253125000 : Nat) := by decide +kernel
  have hInt17 : (842645704075 : Int) * 821054892994733633277776251784345253125000 ≤ (629241529524557802698334088988537793030241 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (629241529524557802698334088988537793030241 : Int) * 1099511627776 < ((842645704075 : Int)+1) * 821054892994733633277776251784345253125000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G008082P03LogArgument / pow2z q11EdgeS005G008082P03LogK)) = N3.frac (842645704075) 1099511627776 := root129_rdn_cert (842645704075 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082P03LogDown = N3.frac (842645704075) (1099511627776) := by simp only [q11EdgeS005G008082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (842645704075 : Int) * 1099511627776 = (842645704075 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G008082P03LogArgument / pow2z q11EdgeS005G008082P03LogK)) = q11EdgeS005G008082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082P03LogUp_exact : rup (q11EdgeS005G008082P03LogArgument / pow2z q11EdgeS005G008082P03LogK) = q11EdgeS005G008082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G008082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G008082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P03LogArgument = N3.frac (629241529524557802698334088988537793030241) (410527446497366816638888125892172626562500) := by simp only [q11EdgeS005G008082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (410527446497366816638888125892172626562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (821054892994733633277776251784345253125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (629241529524557802698334088988537793030241 : Int) * 1 * (821054892994733633277776251784345253125000 : Int) = (629241529524557802698334088988537793030241 : Int) * 410527446497366816638888125892172626562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P03LogArgument / pow2z q11EdgeS005G008082P03LogK) = N3.frac (629241529524557802698334088988537793030241) (821054892994733633277776251784345253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (821054892994733633277776251784345253125000 : Nat) := by decide +kernel
  have hInt17 : ((842645704076 : Int)-1) * 821054892994733633277776251784345253125000 < (629241529524557802698334088988537793030241 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (629241529524557802698334088988537793030241 : Int) * 1099511627776 ≤ (842645704076 : Int) * 821054892994733633277776251784345253125000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G008082P03LogArgument / pow2z q11EdgeS005G008082P03LogK)) = N3.frac (842645704076) 1099511627776 := root129_rup_cert (842645704076 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082P03LogUp = N3.frac (210661426019) (274877906944) := by simp only [q11EdgeS005G008082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (842645704076 : Int) * 274877906944 = (210661426019 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G008082P03LogArgument / pow2z q11EdgeS005G008082P03LogK)) = q11EdgeS005G008082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082P03LogY_exact : logCoordinate q11EdgeS005G008082P03LogDown = q11EdgeS005G008082P03LogY := by
  have hBridge1 : q11EdgeS005G008082P03LogDown = N3.frac (842645704075) (1099511627776) := by simp only [q11EdgeS005G008082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((842645704075 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-256865923701 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082P03LogDown - (1 : Rat)) = N3.frac (-256865923701) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((842645704075 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1942157331851 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082P03LogDown + (1 : Rat)) = N3.frac (1942157331851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-256865923701 : Int) * 1099511627776 * (1942157331851 : Int) = (-256865923701 : Int) * 1099511627776 * (1942157331851 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G008082P03LogDown - (1 : Rat)) / (q11EdgeS005G008082P03LogDown + (1 : Rat))) = N3.frac (-256865923701) (1942157331851) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G008082P03LogDown = ((q11EdgeS005G008082P03LogDown - (1 : Rat)) / (q11EdgeS005G008082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G008082P03LogDown = N3.frac (-256865923701) (1942157331851) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G008082P03LogY = N3.frac (-256865923701) (1942157331851) := by simp only [q11EdgeS005G008082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-256865923701 : Int) * 1942157331851 = (-256865923701 : Int) * 1942157331851 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G008082P03LogDown = q11EdgeS005G008082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G008082P03LogH0 : Rat := ((295703505325706534243844345759880322469319171816967836247515986057352074310335749639612153877796017758171581290591112839450412 : Rat) / 293971221029898660777662241901917468875630719660083313449957537429140214669284431026563439151298669358807661162416497734935385)
def q11EdgeS005G008082P03LogH1 : Rat := ((78763940493151502827566330066937965227994195467001626502598223589081971181359002168034568232349575681 : Rat) / 233806862272492144201156564768426633651789092263022017906457911591093064540981013268503627462887445155)
def q11EdgeS005G008082P03LogH2 : Rat := ((4184694582256960813763309469082057625410832713182049028958056771669417505632 : Rat) / 20661753764796921881506427004636533589799200010077013566224821377369082761385)
def q11EdgeS005G008082P03LogH3 : Rat := ((158665497957626563082667382877989624459970854555271 : Rat) / 1095540304902316076155863057681084695563411563154877)
def q11EdgeS005G008082P03LogH4 : Rat := ((42085547043117460311784820 : Rat) / 373425535064596938569533899)
def q11EdgeS005G008082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082P03LogP1 : Rat := ((65980102758767953537401 : Rat) / 3771975101662595339086201)
def q11EdgeS005G008082P03LogP2 : Rat := ((4353373960057578513186764905139522709105834801 : Rat) / 14227796167562546443582637112741359682641708612401)
def q11EdgeS005G008082P03LogP3 : Rat := ((287236061231943606828971223587533896908154781137263077707117080892201 : Rat) / 53666892895576420471445264947107879454023896130070165107077458123036578601)
def q11EdgeS005G008082P03LogP4 : Rat := ((18951864836107403199928873194533335117371912893502229890972916155465149207295192823102709601 : Rat) / 202430183785707484156845510622014401430120426201750664854076113931682306961888323176193616850984801)
def q11EdgeS005G008082P03LogP5 : Rat := ((1250445989356647443497079375065010739901986645535102176741619223364963017504213108300057510225937293032435995287001 : Rat) / 763561613064671846175746082862123295780859012104112502467422175140623934205933587081982958834541998334565353668614279831001)
def q11EdgeS005G008082P03LogP6 : Rat := ((82504554872040857053170626640099436929199943152801550501907657592073116022361439283304280760956961069854229671019395214461532582182624401 : Rat) / 2880135393065270872432409140102573994841604709564683416065852862854621187848057044208846151126758596998014395025997189425730500362552189840051117201)
theorem q11EdgeS005G008082P03LogH6_exact : hsum (q11EdgeS005G008082P03LogY ^ 2) 6 0 = q11EdgeS005G008082P03LogH6 := by
  have hBridge1 : q11EdgeS005G008082P03LogY = N3.frac (-256865923701) (1942157331851) := by simp only [q11EdgeS005G008082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-256865923701 : Int) * (-256865923701 : Int) * (3771975101662595339086201 : Int) = (65980102758767953537401 : Int) * 1942157331851 * 1942157331851 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) = N3.frac (65980102758767953537401) (3771975101662595339086201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P03LogY ^ 2) = (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) := pow_two q11EdgeS005G008082P03LogY
  have hBridge8 : (q11EdgeS005G008082P03LogY ^ 2) = N3.frac (65980102758767953537401) (3771975101662595339086201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G008082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G008082P03LogH5_exact : hsum (q11EdgeS005G008082P03LogY ^ 2) 5 1 = q11EdgeS005G008082P03LogH5 := by
  have hBridge1 : q11EdgeS005G008082P03LogY = N3.frac (-256865923701) (1942157331851) := by simp only [q11EdgeS005G008082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-256865923701 : Int) * (-256865923701 : Int) * (3771975101662595339086201 : Int) = (65980102758767953537401 : Int) * 1942157331851 * 1942157331851 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) = N3.frac (65980102758767953537401) (3771975101662595339086201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P03LogY ^ 2) = (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) := pow_two q11EdgeS005G008082P03LogY
  have hBridge8 : (q11EdgeS005G008082P03LogY ^ 2) = N3.frac (65980102758767953537401) (3771975101662595339086201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65980102758767953537401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3771975101662595339086201 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P03LogY ^ 2) * q11EdgeS005G008082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082P03LogY ^ 2) * q11EdgeS005G008082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082P03LogY ^ 2) * q11EdgeS005G008082P03LogH6)) = q11EdgeS005G008082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P03LogY ^ 2) 5 0 q11EdgeS005G008082P03LogH6 q11EdgeS005G008082P03LogH5 q11EdgeS005G008082P03LogH6_exact hBridge32
theorem q11EdgeS005G008082P03LogH4_exact : hsum (q11EdgeS005G008082P03LogY ^ 2) 4 2 = q11EdgeS005G008082P03LogH4 := by
  have hBridge1 : q11EdgeS005G008082P03LogY = N3.frac (-256865923701) (1942157331851) := by simp only [q11EdgeS005G008082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-256865923701 : Int) * (-256865923701 : Int) * (3771975101662595339086201 : Int) = (65980102758767953537401 : Int) * 1942157331851 * 1942157331851 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) = N3.frac (65980102758767953537401) (3771975101662595339086201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P03LogY ^ 2) = (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) := pow_two q11EdgeS005G008082P03LogY
  have hBridge8 : (q11EdgeS005G008082P03LogY ^ 2) = N3.frac (65980102758767953537401) (3771975101662595339086201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P03LogH4 = N3.frac (42085547043117460311784820) (373425535064596938569533899) := by simp only [q11EdgeS005G008082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41491726118288548729948211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65980102758767953537401 : Int) * (1 : Int) * (41491726118288548729948211 : Int) = (65980102758767953537401 : Int) * 3771975101662595339086201 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P03LogY ^ 2) * q11EdgeS005G008082P03LogH5) = N3.frac (65980102758767953537401) (41491726118288548729948211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41491726118288548729948211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (373425535064596938569533899 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41491726118288548729948211 + (65980102758767953537401 : Int) * 9) * (373425535064596938569533899 : Int) = (42085547043117460311784820 : Int) * 9 * 41491726118288548729948211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082P03LogY ^ 2) * q11EdgeS005G008082P03LogH5)) = N3.frac (42085547043117460311784820) (373425535064596938569533899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (373425535064596938569533899 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (373425535064596938569533899 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42085547043117460311784820 : Int) * 373425535064596938569533899 = (42085547043117460311784820 : Int) * 373425535064596938569533899 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082P03LogY ^ 2) * q11EdgeS005G008082P03LogH5)) = q11EdgeS005G008082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P03LogY ^ 2) 4 1 q11EdgeS005G008082P03LogH5 q11EdgeS005G008082P03LogH4 q11EdgeS005G008082P03LogH5_exact hBridge32
theorem q11EdgeS005G008082P03LogH3_exact : hsum (q11EdgeS005G008082P03LogY ^ 2) 3 3 = q11EdgeS005G008082P03LogH3 := by
  have hBridge1 : q11EdgeS005G008082P03LogY = N3.frac (-256865923701) (1942157331851) := by simp only [q11EdgeS005G008082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-256865923701 : Int) * (-256865923701 : Int) * (3771975101662595339086201 : Int) = (65980102758767953537401 : Int) * 1942157331851 * 1942157331851 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) = N3.frac (65980102758767953537401) (3771975101662595339086201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P03LogY ^ 2) = (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) := pow_two q11EdgeS005G008082P03LogY
  have hBridge8 : (q11EdgeS005G008082P03LogY ^ 2) = N3.frac (65980102758767953537401) (3771975101662595339086201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P03LogH3 = N3.frac (158665497957626563082667382877989624459970854555271) (1095540304902316076155863057681084695563411563154877) := by simp only [q11EdgeS005G008082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P03LogH4 = N3.frac (42085547043117460311784820) (373425535064596938569533899) := by simp only [q11EdgeS005G008082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (373425535064596938569533899 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (156505757843188010879409008240154956509058794736411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65980102758767953537401 : Int) * (42085547043117460311784820 : Int) * (156505757843188010879409008240154956509058794736411 : Int) = (308534302062650314751196376833523992987437116980 : Int) * 3771975101662595339086201 * 373425535064596938569533899 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P03LogY ^ 2) * q11EdgeS005G008082P03LogH4) = N3.frac (308534302062650314751196376833523992987437116980) (156505757843188010879409008240154956509058794736411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (156505757843188010879409008240154956509058794736411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1095540304902316076155863057681084695563411563154877 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 156505757843188010879409008240154956509058794736411 + (308534302062650314751196376833523992987437116980 : Int) * 7) * (1095540304902316076155863057681084695563411563154877 : Int) = (158665497957626563082667382877989624459970854555271 : Int) * 7 * 156505757843188010879409008240154956509058794736411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082P03LogY ^ 2) * q11EdgeS005G008082P03LogH4)) = N3.frac (158665497957626563082667382877989624459970854555271) (1095540304902316076155863057681084695563411563154877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1095540304902316076155863057681084695563411563154877 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1095540304902316076155863057681084695563411563154877 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (158665497957626563082667382877989624459970854555271 : Int) * 1095540304902316076155863057681084695563411563154877 = (158665497957626563082667382877989624459970854555271 : Int) * 1095540304902316076155863057681084695563411563154877 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082P03LogY ^ 2) * q11EdgeS005G008082P03LogH4)) = q11EdgeS005G008082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P03LogY ^ 2) 3 2 q11EdgeS005G008082P03LogH4 q11EdgeS005G008082P03LogH3 q11EdgeS005G008082P03LogH4_exact hBridge32
theorem q11EdgeS005G008082P03LogH2_exact : hsum (q11EdgeS005G008082P03LogY ^ 2) 2 4 = q11EdgeS005G008082P03LogH2 := by
  have hBridge1 : q11EdgeS005G008082P03LogY = N3.frac (-256865923701) (1942157331851) := by simp only [q11EdgeS005G008082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-256865923701 : Int) * (-256865923701 : Int) * (3771975101662595339086201 : Int) = (65980102758767953537401 : Int) * 1942157331851 * 1942157331851 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) = N3.frac (65980102758767953537401) (3771975101662595339086201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P03LogY ^ 2) = (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) := pow_two q11EdgeS005G008082P03LogY
  have hBridge8 : (q11EdgeS005G008082P03LogY ^ 2) = N3.frac (65980102758767953537401) (3771975101662595339086201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P03LogH2 = N3.frac (4184694582256960813763309469082057625410832713182049028958056771669417505632) (20661753764796921881506427004636533589799200010077013566224821377369082761385) := by simp only [q11EdgeS005G008082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P03LogH3 = N3.frac (158665497957626563082667382877989624459970854555271) (1095540304902316076155863057681084695563411563154877) := by simp only [q11EdgeS005G008082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1095540304902316076155863057681084695563411563154877 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4132350752959384376301285400927306717959840002015402713244964275473816552277 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65980102758767953537401 : Int) * (158665497957626563082667382877989624459970854555271 : Int) * (4132350752959384376301285400927306717959840002015402713244964275473816552277 : Int) = (10468765859515287492404813630950181490198542233329263142618499239120190671 : Int) * 3771975101662595339086201 * 1095540304902316076155863057681084695563411563154877 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P03LogY ^ 2) * q11EdgeS005G008082P03LogH3) = N3.frac (10468765859515287492404813630950181490198542233329263142618499239120190671) (4132350752959384376301285400927306717959840002015402713244964275473816552277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4132350752959384376301285400927306717959840002015402713244964275473816552277 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20661753764796921881506427004636533589799200010077013566224821377369082761385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4132350752959384376301285400927306717959840002015402713244964275473816552277 + (10468765859515287492404813630950181490198542233329263142618499239120190671 : Int) * 5) * (20661753764796921881506427004636533589799200010077013566224821377369082761385 : Int) = (4184694582256960813763309469082057625410832713182049028958056771669417505632 : Int) * 5 * 4132350752959384376301285400927306717959840002015402713244964275473816552277 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082P03LogY ^ 2) * q11EdgeS005G008082P03LogH3)) = N3.frac (4184694582256960813763309469082057625410832713182049028958056771669417505632) (20661753764796921881506427004636533589799200010077013566224821377369082761385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20661753764796921881506427004636533589799200010077013566224821377369082761385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20661753764796921881506427004636533589799200010077013566224821377369082761385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4184694582256960813763309469082057625410832713182049028958056771669417505632 : Int) * 20661753764796921881506427004636533589799200010077013566224821377369082761385 = (4184694582256960813763309469082057625410832713182049028958056771669417505632 : Int) * 20661753764796921881506427004636533589799200010077013566224821377369082761385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082P03LogY ^ 2) * q11EdgeS005G008082P03LogH3)) = q11EdgeS005G008082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P03LogY ^ 2) 2 3 q11EdgeS005G008082P03LogH3 q11EdgeS005G008082P03LogH2 q11EdgeS005G008082P03LogH3_exact hBridge32
theorem q11EdgeS005G008082P03LogH1_exact : hsum (q11EdgeS005G008082P03LogY ^ 2) 1 5 = q11EdgeS005G008082P03LogH1 := by
  have hBridge1 : q11EdgeS005G008082P03LogY = N3.frac (-256865923701) (1942157331851) := by simp only [q11EdgeS005G008082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-256865923701 : Int) * (-256865923701 : Int) * (3771975101662595339086201 : Int) = (65980102758767953537401 : Int) * 1942157331851 * 1942157331851 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) = N3.frac (65980102758767953537401) (3771975101662595339086201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P03LogY ^ 2) = (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) := pow_two q11EdgeS005G008082P03LogY
  have hBridge8 : (q11EdgeS005G008082P03LogY ^ 2) = N3.frac (65980102758767953537401) (3771975101662595339086201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P03LogH1 = N3.frac (78763940493151502827566330066937965227994195467001626502598223589081971181359002168034568232349575681) (233806862272492144201156564768426633651789092263022017906457911591093064540981013268503627462887445155) := by simp only [q11EdgeS005G008082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P03LogH2 = N3.frac (4184694582256960813763309469082057625410832713182049028958056771669417505632) (20661753764796921881506427004636533589799200010077013566224821377369082761385) := by simp only [q11EdgeS005G008082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20661753764796921881506427004636533589799200010077013566224821377369082761385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77935620757497381400385521589475544550596364087674005968819303863697688180327004422834542487629148385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65980102758767953537401 : Int) * (4184694582256960813763309469082057625410832713182049028958056771669417505632 : Int) * (77935620757497381400385521589475544550596364087674005968819303863697688180327004422834542487629148385 : Int) = (276106578551373809060269492487473559132610459775873511259639908461427667010665915066675248240142432 : Int) * 3771975101662595339086201 * 20661753764796921881506427004636533589799200010077013566224821377369082761385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P03LogY ^ 2) * q11EdgeS005G008082P03LogH2) = N3.frac (276106578551373809060269492487473559132610459775873511259639908461427667010665915066675248240142432) (77935620757497381400385521589475544550596364087674005968819303863697688180327004422834542487629148385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (77935620757497381400385521589475544550596364087674005968819303863697688180327004422834542487629148385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (233806862272492144201156564768426633651789092263022017906457911591093064540981013268503627462887445155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 77935620757497381400385521589475544550596364087674005968819303863697688180327004422834542487629148385 + (276106578551373809060269492487473559132610459775873511259639908461427667010665915066675248240142432 : Int) * 3) * (233806862272492144201156564768426633651789092263022017906457911591093064540981013268503627462887445155 : Int) = (78763940493151502827566330066937965227994195467001626502598223589081971181359002168034568232349575681 : Int) * 3 * 77935620757497381400385521589475544550596364087674005968819303863697688180327004422834542487629148385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082P03LogY ^ 2) * q11EdgeS005G008082P03LogH2)) = N3.frac (78763940493151502827566330066937965227994195467001626502598223589081971181359002168034568232349575681) (233806862272492144201156564768426633651789092263022017906457911591093064540981013268503627462887445155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (233806862272492144201156564768426633651789092263022017906457911591093064540981013268503627462887445155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (233806862272492144201156564768426633651789092263022017906457911591093064540981013268503627462887445155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (78763940493151502827566330066937965227994195467001626502598223589081971181359002168034568232349575681 : Int) * 233806862272492144201156564768426633651789092263022017906457911591093064540981013268503627462887445155 = (78763940493151502827566330066937965227994195467001626502598223589081971181359002168034568232349575681 : Int) * 233806862272492144201156564768426633651789092263022017906457911591093064540981013268503627462887445155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082P03LogY ^ 2) * q11EdgeS005G008082P03LogH2)) = q11EdgeS005G008082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P03LogY ^ 2) 1 4 q11EdgeS005G008082P03LogH2 q11EdgeS005G008082P03LogH1 q11EdgeS005G008082P03LogH2_exact hBridge32
theorem q11EdgeS005G008082P03LogH0_exact : hsum (q11EdgeS005G008082P03LogY ^ 2) 0 6 = q11EdgeS005G008082P03LogH0 := by
  have hBridge1 : q11EdgeS005G008082P03LogY = N3.frac (-256865923701) (1942157331851) := by simp only [q11EdgeS005G008082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-256865923701 : Int) * (-256865923701 : Int) * (3771975101662595339086201 : Int) = (65980102758767953537401 : Int) * 1942157331851 * 1942157331851 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) = N3.frac (65980102758767953537401) (3771975101662595339086201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P03LogY ^ 2) = (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) := pow_two q11EdgeS005G008082P03LogY
  have hBridge8 : (q11EdgeS005G008082P03LogY ^ 2) = N3.frac (65980102758767953537401) (3771975101662595339086201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P03LogH0 = N3.frac (295703505325706534243844345759880322469319171816967836247515986057352074310335749639612153877796017758171581290591112839450412) (293971221029898660777662241901917468875630719660083313449957537429140214669284431026563439151298669358807661162416497734935385) := by simp only [q11EdgeS005G008082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P03LogH1 = N3.frac (78763940493151502827566330066937965227994195467001626502598223589081971181359002168034568232349575681) (233806862272492144201156564768426633651789092263022017906457911591093064540981013268503627462887445155) := by simp only [q11EdgeS005G008082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (233806862272492144201156564768426633651789092263022017906457911591093064540981013268503627462887445155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (293971221029898660777662241901917468875630719660083313449957537429140214669284431026563439151298669358807661162416497734935385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (65980102758767953537401 : Int) * (78763940493151502827566330066937965227994195467001626502598223589081971181359002168034568232349575681 : Int) * (293971221029898660777662241901917468875630719660083313449957537429140214669284431026563439151298669358807661162416497734935385 : Int) = (1732284295807873466182103857962853593688452156884522797558448628211859641051318613048714726497348399363920128174615104515027 : Int) * 3771975101662595339086201 * 233806862272492144201156564768426633651789092263022017906457911591093064540981013268503627462887445155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P03LogY ^ 2) * q11EdgeS005G008082P03LogH1) = N3.frac (1732284295807873466182103857962853593688452156884522797558448628211859641051318613048714726497348399363920128174615104515027) (293971221029898660777662241901917468875630719660083313449957537429140214669284431026563439151298669358807661162416497734935385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (293971221029898660777662241901917468875630719660083313449957537429140214669284431026563439151298669358807661162416497734935385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (293971221029898660777662241901917468875630719660083313449957537429140214669284431026563439151298669358807661162416497734935385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 293971221029898660777662241901917468875630719660083313449957537429140214669284431026563439151298669358807661162416497734935385 + (1732284295807873466182103857962853593688452156884522797558448628211859641051318613048714726497348399363920128174615104515027 : Int) * 1) * (293971221029898660777662241901917468875630719660083313449957537429140214669284431026563439151298669358807661162416497734935385 : Int) = (295703505325706534243844345759880322469319171816967836247515986057352074310335749639612153877796017758171581290591112839450412 : Int) * 1 * 293971221029898660777662241901917468875630719660083313449957537429140214669284431026563439151298669358807661162416497734935385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082P03LogY ^ 2) * q11EdgeS005G008082P03LogH1)) = N3.frac (295703505325706534243844345759880322469319171816967836247515986057352074310335749639612153877796017758171581290591112839450412) (293971221029898660777662241901917468875630719660083313449957537429140214669284431026563439151298669358807661162416497734935385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (293971221029898660777662241901917468875630719660083313449957537429140214669284431026563439151298669358807661162416497734935385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (293971221029898660777662241901917468875630719660083313449957537429140214669284431026563439151298669358807661162416497734935385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (295703505325706534243844345759880322469319171816967836247515986057352074310335749639612153877796017758171581290591112839450412 : Int) * 293971221029898660777662241901917468875630719660083313449957537429140214669284431026563439151298669358807661162416497734935385 = (295703505325706534243844345759880322469319171816967836247515986057352074310335749639612153877796017758171581290591112839450412 : Int) * 293971221029898660777662241901917468875630719660083313449957537429140214669284431026563439151298669358807661162416497734935385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082P03LogY ^ 2) * q11EdgeS005G008082P03LogH1)) = q11EdgeS005G008082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P03LogY ^ 2) 0 5 q11EdgeS005G008082P03LogH1 q11EdgeS005G008082P03LogH0 q11EdgeS005G008082P03LogH1_exact hBridge32
theorem q11EdgeS005G008082P03LogP0_exact : (q11EdgeS005G008082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G008082P03LogP0 := by
  have hBridge1 : q11EdgeS005G008082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G008082P03LogP1_exact : (q11EdgeS005G008082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G008082P03LogP1 := by
  have hBridge1 : q11EdgeS005G008082P03LogP1 = N3.frac (65980102758767953537401) (3771975101662595339086201) := by simp only [q11EdgeS005G008082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P03LogY = N3.frac (-256865923701) (1942157331851) := by simp only [q11EdgeS005G008082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-256865923701 : Int) * (-256865923701 : Int) * (3771975101662595339086201 : Int) = (65980102758767953537401 : Int) * 1942157331851 * 1942157331851 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) = N3.frac (65980102758767953537401) (3771975101662595339086201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P03LogY ^ 2) = (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) := pow_two q11EdgeS005G008082P03LogY
  have hBridge10 : (q11EdgeS005G008082P03LogY ^ 2) = N3.frac (65980102758767953537401) (3771975101662595339086201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (65980102758767953537401 : Int) * (3771975101662595339086201 : Int) = (65980102758767953537401 : Int) * 1 * 3771975101662595339086201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P03LogP0 * (q11EdgeS005G008082P03LogY ^ 2)) = N3.frac (65980102758767953537401) (3771975101662595339086201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (65980102758767953537401 : Int) * 3771975101662595339086201 = (65980102758767953537401 : Int) * 3771975101662595339086201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P03LogP0 * (q11EdgeS005G008082P03LogY ^ 2)) = q11EdgeS005G008082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P03LogY ^ 2) 0 q11EdgeS005G008082P03LogP0 q11EdgeS005G008082P03LogP1 q11EdgeS005G008082P03LogP0_exact hBridge19
theorem q11EdgeS005G008082P03LogP2_exact : (q11EdgeS005G008082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G008082P03LogP2 := by
  have hBridge1 : q11EdgeS005G008082P03LogP2 = N3.frac (4353373960057578513186764905139522709105834801) (14227796167562546443582637112741359682641708612401) := by simp only [q11EdgeS005G008082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P03LogP1 = N3.frac (65980102758767953537401) (3771975101662595339086201) := by simp only [q11EdgeS005G008082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P03LogY = N3.frac (-256865923701) (1942157331851) := by simp only [q11EdgeS005G008082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-256865923701 : Int) * (-256865923701 : Int) * (3771975101662595339086201 : Int) = (65980102758767953537401 : Int) * 1942157331851 * 1942157331851 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) = N3.frac (65980102758767953537401) (3771975101662595339086201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P03LogY ^ 2) = (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) := pow_two q11EdgeS005G008082P03LogY
  have hBridge10 : (q11EdgeS005G008082P03LogY ^ 2) = N3.frac (65980102758767953537401) (3771975101662595339086201) := hBridge9.trans hBridge8
  have hInt11 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14227796167562546443582637112741359682641708612401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (65980102758767953537401 : Int) * (65980102758767953537401 : Int) * (14227796167562546443582637112741359682641708612401 : Int) = (4353373960057578513186764905139522709105834801 : Int) * 3771975101662595339086201 * 3771975101662595339086201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P03LogP1 * (q11EdgeS005G008082P03LogY ^ 2)) = N3.frac (4353373960057578513186764905139522709105834801) (14227796167562546443582637112741359682641708612401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14227796167562546443582637112741359682641708612401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14227796167562546443582637112741359682641708612401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4353373960057578513186764905139522709105834801 : Int) * 14227796167562546443582637112741359682641708612401 = (4353373960057578513186764905139522709105834801 : Int) * 14227796167562546443582637112741359682641708612401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P03LogP1 * (q11EdgeS005G008082P03LogY ^ 2)) = q11EdgeS005G008082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P03LogY ^ 2) 1 q11EdgeS005G008082P03LogP1 q11EdgeS005G008082P03LogP2 q11EdgeS005G008082P03LogP1_exact hBridge19
theorem q11EdgeS005G008082P03LogP3_exact : (q11EdgeS005G008082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G008082P03LogP3 := by
  have hBridge1 : q11EdgeS005G008082P03LogP3 = N3.frac (287236061231943606828971223587533896908154781137263077707117080892201) (53666892895576420471445264947107879454023896130070165107077458123036578601) := by simp only [q11EdgeS005G008082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P03LogP2 = N3.frac (4353373960057578513186764905139522709105834801) (14227796167562546443582637112741359682641708612401) := by simp only [q11EdgeS005G008082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P03LogY = N3.frac (-256865923701) (1942157331851) := by simp only [q11EdgeS005G008082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-256865923701 : Int) * (-256865923701 : Int) * (3771975101662595339086201 : Int) = (65980102758767953537401 : Int) * 1942157331851 * 1942157331851 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) = N3.frac (65980102758767953537401) (3771975101662595339086201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P03LogY ^ 2) = (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) := pow_two q11EdgeS005G008082P03LogY
  have hBridge10 : (q11EdgeS005G008082P03LogY ^ 2) = N3.frac (65980102758767953537401) (3771975101662595339086201) := hBridge9.trans hBridge8
  have hInt11 : (14227796167562546443582637112741359682641708612401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (53666892895576420471445264947107879454023896130070165107077458123036578601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4353373960057578513186764905139522709105834801 : Int) * (65980102758767953537401 : Int) * (53666892895576420471445264947107879454023896130070165107077458123036578601 : Int) = (287236061231943606828971223587533896908154781137263077707117080892201 : Int) * 14227796167562546443582637112741359682641708612401 * 3771975101662595339086201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P03LogP2 * (q11EdgeS005G008082P03LogY ^ 2)) = N3.frac (287236061231943606828971223587533896908154781137263077707117080892201) (53666892895576420471445264947107879454023896130070165107077458123036578601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53666892895576420471445264947107879454023896130070165107077458123036578601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (53666892895576420471445264947107879454023896130070165107077458123036578601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (287236061231943606828971223587533896908154781137263077707117080892201 : Int) * 53666892895576420471445264947107879454023896130070165107077458123036578601 = (287236061231943606828971223587533896908154781137263077707117080892201 : Int) * 53666892895576420471445264947107879454023896130070165107077458123036578601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P03LogP2 * (q11EdgeS005G008082P03LogY ^ 2)) = q11EdgeS005G008082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P03LogY ^ 2) 2 q11EdgeS005G008082P03LogP2 q11EdgeS005G008082P03LogP3 q11EdgeS005G008082P03LogP2_exact hBridge19
theorem q11EdgeS005G008082P03LogP4_exact : (q11EdgeS005G008082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G008082P03LogP4 := by
  have hBridge1 : q11EdgeS005G008082P03LogP4 = N3.frac (18951864836107403199928873194533335117371912893502229890972916155465149207295192823102709601) (202430183785707484156845510622014401430120426201750664854076113931682306961888323176193616850984801) := by simp only [q11EdgeS005G008082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P03LogP3 = N3.frac (287236061231943606828971223587533896908154781137263077707117080892201) (53666892895576420471445264947107879454023896130070165107077458123036578601) := by simp only [q11EdgeS005G008082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P03LogY = N3.frac (-256865923701) (1942157331851) := by simp only [q11EdgeS005G008082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-256865923701 : Int) * (-256865923701 : Int) * (3771975101662595339086201 : Int) = (65980102758767953537401 : Int) * 1942157331851 * 1942157331851 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) = N3.frac (65980102758767953537401) (3771975101662595339086201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P03LogY ^ 2) = (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) := pow_two q11EdgeS005G008082P03LogY
  have hBridge10 : (q11EdgeS005G008082P03LogY ^ 2) = N3.frac (65980102758767953537401) (3771975101662595339086201) := hBridge9.trans hBridge8
  have hInt11 : (53666892895576420471445264947107879454023896130070165107077458123036578601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (202430183785707484156845510622014401430120426201750664854076113931682306961888323176193616850984801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (287236061231943606828971223587533896908154781137263077707117080892201 : Int) * (65980102758767953537401 : Int) * (202430183785707484156845510622014401430120426201750664854076113931682306961888323176193616850984801 : Int) = (18951864836107403199928873194533335117371912893502229890972916155465149207295192823102709601 : Int) * 53666892895576420471445264947107879454023896130070165107077458123036578601 * 3771975101662595339086201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P03LogP3 * (q11EdgeS005G008082P03LogY ^ 2)) = N3.frac (18951864836107403199928873194533335117371912893502229890972916155465149207295192823102709601) (202430183785707484156845510622014401430120426201750664854076113931682306961888323176193616850984801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (202430183785707484156845510622014401430120426201750664854076113931682306961888323176193616850984801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (202430183785707484156845510622014401430120426201750664854076113931682306961888323176193616850984801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18951864836107403199928873194533335117371912893502229890972916155465149207295192823102709601 : Int) * 202430183785707484156845510622014401430120426201750664854076113931682306961888323176193616850984801 = (18951864836107403199928873194533335117371912893502229890972916155465149207295192823102709601 : Int) * 202430183785707484156845510622014401430120426201750664854076113931682306961888323176193616850984801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P03LogP3 * (q11EdgeS005G008082P03LogY ^ 2)) = q11EdgeS005G008082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P03LogY ^ 2) 3 q11EdgeS005G008082P03LogP3 q11EdgeS005G008082P03LogP4 q11EdgeS005G008082P03LogP3_exact hBridge19
theorem q11EdgeS005G008082P03LogP5_exact : (q11EdgeS005G008082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G008082P03LogP5 := by
  have hBridge1 : q11EdgeS005G008082P03LogP5 = N3.frac (1250445989356647443497079375065010739901986645535102176741619223364963017504213108300057510225937293032435995287001) (763561613064671846175746082862123295780859012104112502467422175140623934205933587081982958834541998334565353668614279831001) := by simp only [q11EdgeS005G008082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P03LogP4 = N3.frac (18951864836107403199928873194533335117371912893502229890972916155465149207295192823102709601) (202430183785707484156845510622014401430120426201750664854076113931682306961888323176193616850984801) := by simp only [q11EdgeS005G008082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P03LogY = N3.frac (-256865923701) (1942157331851) := by simp only [q11EdgeS005G008082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-256865923701 : Int) * (-256865923701 : Int) * (3771975101662595339086201 : Int) = (65980102758767953537401 : Int) * 1942157331851 * 1942157331851 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) = N3.frac (65980102758767953537401) (3771975101662595339086201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P03LogY ^ 2) = (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) := pow_two q11EdgeS005G008082P03LogY
  have hBridge10 : (q11EdgeS005G008082P03LogY ^ 2) = N3.frac (65980102758767953537401) (3771975101662595339086201) := hBridge9.trans hBridge8
  have hInt11 : (202430183785707484156845510622014401430120426201750664854076113931682306961888323176193616850984801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (763561613064671846175746082862123295780859012104112502467422175140623934205933587081982958834541998334565353668614279831001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18951864836107403199928873194533335117371912893502229890972916155465149207295192823102709601 : Int) * (65980102758767953537401 : Int) * (763561613064671846175746082862123295780859012104112502467422175140623934205933587081982958834541998334565353668614279831001 : Int) = (1250445989356647443497079375065010739901986645535102176741619223364963017504213108300057510225937293032435995287001 : Int) * 202430183785707484156845510622014401430120426201750664854076113931682306961888323176193616850984801 * 3771975101662595339086201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P03LogP4 * (q11EdgeS005G008082P03LogY ^ 2)) = N3.frac (1250445989356647443497079375065010739901986645535102176741619223364963017504213108300057510225937293032435995287001) (763561613064671846175746082862123295780859012104112502467422175140623934205933587081982958834541998334565353668614279831001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (763561613064671846175746082862123295780859012104112502467422175140623934205933587081982958834541998334565353668614279831001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (763561613064671846175746082862123295780859012104112502467422175140623934205933587081982958834541998334565353668614279831001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1250445989356647443497079375065010739901986645535102176741619223364963017504213108300057510225937293032435995287001 : Int) * 763561613064671846175746082862123295780859012104112502467422175140623934205933587081982958834541998334565353668614279831001 = (1250445989356647443497079375065010739901986645535102176741619223364963017504213108300057510225937293032435995287001 : Int) * 763561613064671846175746082862123295780859012104112502467422175140623934205933587081982958834541998334565353668614279831001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P03LogP4 * (q11EdgeS005G008082P03LogY ^ 2)) = q11EdgeS005G008082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P03LogY ^ 2) 4 q11EdgeS005G008082P03LogP4 q11EdgeS005G008082P03LogP5 q11EdgeS005G008082P03LogP4_exact hBridge19
theorem q11EdgeS005G008082P03LogP6_exact : (q11EdgeS005G008082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G008082P03LogP6 := by
  have hBridge1 : q11EdgeS005G008082P03LogP6 = N3.frac (82504554872040857053170626640099436929199943152801550501907657592073116022361439283304280760956961069854229671019395214461532582182624401) (2880135393065270872432409140102573994841604709564683416065852862854621187848057044208846151126758596998014395025997189425730500362552189840051117201) := by simp only [q11EdgeS005G008082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P03LogP5 = N3.frac (1250445989356647443497079375065010739901986645535102176741619223364963017504213108300057510225937293032435995287001) (763561613064671846175746082862123295780859012104112502467422175140623934205933587081982958834541998334565353668614279831001) := by simp only [q11EdgeS005G008082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P03LogY = N3.frac (-256865923701) (1942157331851) := by simp only [q11EdgeS005G008082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-256865923701 : Int) * (-256865923701 : Int) * (3771975101662595339086201 : Int) = (65980102758767953537401 : Int) * 1942157331851 * 1942157331851 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) = N3.frac (65980102758767953537401) (3771975101662595339086201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P03LogY ^ 2) = (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) := pow_two q11EdgeS005G008082P03LogY
  have hBridge10 : (q11EdgeS005G008082P03LogY ^ 2) = N3.frac (65980102758767953537401) (3771975101662595339086201) := hBridge9.trans hBridge8
  have hInt11 : (763561613064671846175746082862123295780859012104112502467422175140623934205933587081982958834541998334565353668614279831001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2880135393065270872432409140102573994841604709564683416065852862854621187848057044208846151126758596998014395025997189425730500362552189840051117201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1250445989356647443497079375065010739901986645535102176741619223364963017504213108300057510225937293032435995287001 : Int) * (65980102758767953537401 : Int) * (2880135393065270872432409140102573994841604709564683416065852862854621187848057044208846151126758596998014395025997189425730500362552189840051117201 : Int) = (82504554872040857053170626640099436929199943152801550501907657592073116022361439283304280760956961069854229671019395214461532582182624401 : Int) * 763561613064671846175746082862123295780859012104112502467422175140623934205933587081982958834541998334565353668614279831001 * 3771975101662595339086201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P03LogP5 * (q11EdgeS005G008082P03LogY ^ 2)) = N3.frac (82504554872040857053170626640099436929199943152801550501907657592073116022361439283304280760956961069854229671019395214461532582182624401) (2880135393065270872432409140102573994841604709564683416065852862854621187848057044208846151126758596998014395025997189425730500362552189840051117201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2880135393065270872432409140102573994841604709564683416065852862854621187848057044208846151126758596998014395025997189425730500362552189840051117201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2880135393065270872432409140102573994841604709564683416065852862854621187848057044208846151126758596998014395025997189425730500362552189840051117201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (82504554872040857053170626640099436929199943152801550501907657592073116022361439283304280760956961069854229671019395214461532582182624401 : Int) * 2880135393065270872432409140102573994841604709564683416065852862854621187848057044208846151126758596998014395025997189425730500362552189840051117201 = (82504554872040857053170626640099436929199943152801550501907657592073116022361439283304280760956961069854229671019395214461532582182624401 : Int) * 2880135393065270872432409140102573994841604709564683416065852862854621187848057044208846151126758596998014395025997189425730500362552189840051117201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P03LogP5 * (q11EdgeS005G008082P03LogY ^ 2)) = q11EdgeS005G008082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P03LogY ^ 2) 5 q11EdgeS005G008082P03LogP5 q11EdgeS005G008082P03LogP6 q11EdgeS005G008082P03LogP5_exact hBridge19
def q11EdgeS005G008082P03LogPositive : QI := ⟨((58696381637 : Rat) / 137438953472), ((469571053115 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G008082P03LogPositive_exact : logPos q11EdgeS005G008082P03LogArgument q11EdgeS005G008082P03LogK = q11EdgeS005G008082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G008082P03LogArgument q11EdgeS005G008082P03LogK q11EdgeS005G008082P03LogDown q11EdgeS005G008082P03LogUp q11EdgeS005G008082P03LogY q11EdgeS005G008082P03LogH0 q11EdgeS005G008082P03LogP6 q11EdgeS005G008082P03LogPositive
    q11EdgeS005G008082P03LogDown_exact q11EdgeS005G008082P03LogUp_exact q11EdgeS005G008082P03LogY_exact q11EdgeS005G008082P03LogH0_exact q11EdgeS005G008082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P03LogDown = N3.frac (842645704075) (1099511627776) := by simp only [q11EdgeS005G008082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082P03LogUp = N3.frac (210661426019) (274877906944) := by simp only [q11EdgeS005G008082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082P03LogY = N3.frac (-256865923701) (1942157331851) := by simp only [q11EdgeS005G008082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G008082P03LogH0 = N3.frac (295703505325706534243844345759880322469319171816967836247515986057352074310335749639612153877796017758171581290591112839450412) (293971221029898660777662241901917468875630719660083313449957537429140214669284431026563439151298669358807661162416497734935385) := by simp only [q11EdgeS005G008082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082P03LogP6 = N3.frac (82504554872040857053170626640099436929199943152801550501907657592073116022361439283304280760956961069854229671019395214461532582182624401) (2880135393065270872432409140102573994841604709564683416065852862854621187848057044208846151126758596998014395025997189425730500362552189840051117201) := by simp only [q11EdgeS005G008082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (842645704075 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G008082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1942157331851 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-256865923701 : Int) * 1 < (0 : Int) * 1942157331851 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G008082P03LogY) = N3.frac (256865923701) (1942157331851) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-256865923701) (1942157331851))
  have hInt18 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (293971221029898660777662241901917468875630719660083313449957537429140214669284431026563439151298669358807661162416497734935385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (570938362276408563312862644473494962992302295449798377718336832702625425299062820925965089887872615583508536169896502400466092361487447635 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-256865923701 : Int) * (295703505325706534243844345759880322469319171816967836247515986057352074310335749639612153877796017758171581290591112839450412 : Int) * (570938362276408563312862644473494962992302295449798377718336832702625425299062820925965089887872615583508536169896502400466092361487447635 : Int) = (-75956154037111181778996465446877681778295414301353769762725503425385577729892784862621253765206223175512142469055495899806950991565014812 : Int) * 1942157331851 * 293971221029898660777662241901917468875630719660083313449957537429140214669284431026563439151298669358807661162416497734935385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogH0) = N3.frac (-75956154037111181778996465446877681778295414301353769762725503425385577729892784862621253765206223175512142469055495899806950991565014812) (570938362276408563312862644473494962992302295449798377718336832702625425299062820925965089887872615583508536169896502400466092361487447635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (570938362276408563312862644473494962992302295449798377718336832702625425299062820925965089887872615583508536169896502400466092361487447635 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (570938362276408563312862644473494962992302295449798377718336832702625425299062820925965089887872615583508536169896502400466092361487447635 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-75956154037111181778996465446877681778295414301353769762725503425385577729892784862621253765206223175512142469055495899806950991565014812 : Int) * (570938362276408563312862644473494962992302295449798377718336832702625425299062820925965089887872615583508536169896502400466092361487447635 : Int) = (-151912308074222363557992930893755363556590828602707539525451006850771155459785569725242507530412446351024284938110991799613901983130029624 : Int) * 1 * 570938362276408563312862644473494962992302295449798377718336832702625425299062820925965089887872615583508536169896502400466092361487447635 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogH0)) = N3.frac (-151912308074222363557992930893755363556590828602707539525451006850771155459785569725242507530412446351024284938110991799613901983130029624) (570938362276408563312862644473494962992302295449798377718336832702625425299062820925965089887872615583508536169896502400466092361487447635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2880135393065270872432409140102573994841604709564683416065852862854621187848057044208846151126758596998014395025997189425730500362552189840051117201 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5593676070365277605893914725881600354278869240095381323045964903432480913496314733375098192083696194035839815788580627195701779510725549176490908240545851269051 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (256865923701 : Int) * (82504554872040857053170626640099436929199943152801550501907657592073116022361439283304280760956961069854229671019395214461532582182624401 : Int) * (5593676070365277605893914725881600354278869240095381323045964903432480913496314733375098192083696194035839815788580627195701779510725549176490908240545851269051 : Int) = (21192608696746614605974373882670139953308934336861060455617510629993086402613214072789781505110652981914003889868198302049040560054447511435206828101 : Int) * 1942157331851 * 2880135393065270872432409140102573994841604709564683416065852862854621187848057044208846151126758596998014395025997189425730500362552189840051117201 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G008082P03LogY) * q11EdgeS005G008082P03LogP6) = N3.frac (21192608696746614605974373882670139953308934336861060455617510629993086402613214072789781505110652981914003889868198302049040560054447511435206828101) (5593676070365277605893914725881600354278869240095381323045964903432480913496314733375098192083696194035839815788580627195701779510725549176490908240545851269051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1942157331851 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-256865923701 : Int) * (-256865923701 : Int) * (3771975101662595339086201 : Int) = (65980102758767953537401 : Int) * 1942157331851 * 1942157331851 := by decide +kernel
  have hBridge37 : (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) = N3.frac (65980102758767953537401) (3771975101662595339086201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G008082P03LogY ^ 2) = (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogY) := pow_two q11EdgeS005G008082P03LogY
  have hBridge39 : (q11EdgeS005G008082P03LogY ^ 2) = N3.frac (65980102758767953537401) (3771975101662595339086201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3771975101662595339086201 - (65980102758767953537401 : Int) * 1) * (3771975101662595339086201 : Int) = (3705994998903827385548800 : Int) * 1 * 3771975101662595339086201 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G008082P03LogY ^ 2)) = N3.frac (3705994998903827385548800) (3771975101662595339086201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5593676070365277605893914725881600354278869240095381323045964903432480913496314733375098192083696194035839815788580627195701779510725549176490908240545851269051 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3771975101662595339086201 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5495830429295355211240611017318933186473844397246569720646065249684022450307971800023797343479065652292142797460664355526408538430070598266816612270781287628800 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3705994998903827385548800 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (21192608696746614605974373882670139953308934336861060455617510629993086402613214072789781505110652981914003889868198302049040560054447511435206828101 : Int) * 3771975101662595339086201 * (5495830429295355211240611017318933186473844397246569720646065249684022450307971800023797343479065652292142797460664355526408538430070598266816612270781287628800 : Int) = (21192608696746614605974373882670139953308934336861060455617510629993086402613214072789781505110652981914003889868198302049040560054447511435206828101 : Int) * 5593676070365277605893914725881600354278869240095381323045964903432480913496314733375098192083696194035839815788580627195701779510725549176490908240545851269051 * (3705994998903827385548800 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G008082P03LogY) * q11EdgeS005G008082P03LogP6) / ((1 : Rat) - (q11EdgeS005G008082P03LogY ^ 2))) = N3.frac (21192608696746614605974373882670139953308934336861060455617510629993086402613214072789781505110652981914003889868198302049040560054447511435206828101) (5495830429295355211240611017318933186473844397246569720646065249684022450307971800023797343479065652292142797460664355526408538430070598266816612270781287628800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5495830429295355211240611017318933186473844397246569720646065249684022450307971800023797343479065652292142797460664355526408538430070598266816612270781287628800 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2747915214647677605620305508659466593236922198623284860323032624842011225153985900011898671739532826146071398730332177763204269215035299133408306135390643814400 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (21192608696746614605974373882670139953308934336861060455617510629993086402613214072789781505110652981914003889868198302049040560054447511435206828101 : Int) * (2747915214647677605620305508659466593236922198623284860323032624842011225153985900011898671739532826146071398730332177763204269215035299133408306135390643814400 : Int) = (21192608696746614605974373882670139953308934336861060455617510629993086402613214072789781505110652981914003889868198302049040560054447511435206828101 : Int) * 1 * 5495830429295355211240611017318933186473844397246569720646065249684022450307971800023797343479065652292142797460664355526408538430070598266816612270781287628800 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G008082P03LogY) * q11EdgeS005G008082P03LogP6) / ((1 : Rat) - (q11EdgeS005G008082P03LogY ^ 2)))) = N3.frac (21192608696746614605974373882670139953308934336861060455617510629993086402613214072789781505110652981914003889868198302049040560054447511435206828101) (2747915214647677605620305508659466593236922198623284860323032624842011225153985900011898671739532826146071398730332177763204269215035299133408306135390643814400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G008082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G008082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G008082P03LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G008082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((210661426019 : Int) * 1099511627776 - (842645704075 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G008082P03LogUp - q11EdgeS005G008082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (842645704075 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (842645704075 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (842645704075 : Int) = (1 : Int) * 1099511627776 * (842645704075 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082P03LogUp - q11EdgeS005G008082P03LogDown) / q11EdgeS005G008082P03LogDown) = N3.frac (1) (842645704075) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (570938362276408563312862644473494962992302295449798377718336832702625425299062820925965089887872615583508536169896502400466092361487447635 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2747915214647677605620305508659466593236922198623284860323032624842011225153985900011898671739532826146071398730332177763204269215035299133408306135390643814400 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (30227067361124453661823360595254132525606144184856133463553358873262123476693844900130885389134861087606785386033653955395246961365388290467491367489297081958400 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-151912308074222363557992930893755363556590828602707539525451006850771155459785569725242507530412446351024284938110991799613901983130029624 : Int) * 2747915214647677605620305508659466593236922198623284860323032624842011225153985900011898671739532826146071398730332177763204269215035299133408306135390643814400 - (21192608696746614605974373882670139953308934336861060455617510629993086402613214072789781505110652981914003889868198302049040560054447511435206828101 : Int) * 570938362276408563312862644473494962992302295449798377718336832702625425299062820925965089887872615583508536169896502400466092361487447635) * (30227067361124453661823360595254132525606144184856133463553358873262123476693844900130885389134861087606785386033653955395246961365388290467491367489297081958400 : Int) = (-8042660771590341500308034821321294205212403600656115454691673539144079141726535418809868804893791650714901892040418289399093198647953153429494050488276039361271 : Int) * 570938362276408563312862644473494962992302295449798377718336832702625425299062820925965089887872615583508536169896502400466092361487447635 * 2747915214647677605620305508659466593236922198623284860323032624842011225153985900011898671739532826146071398730332177763204269215035299133408306135390643814400 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P03LogY) * q11EdgeS005G008082P03LogP6) / ((1 : Rat) - (q11EdgeS005G008082P03LogY ^ 2))))) = N3.frac (-8042660771590341500308034821321294205212403600656115454691673539144079141726535418809868804893791650714901892040418289399093198647953153429494050488276039361271) (30227067361124453661823360595254132525606144184856133463553358873262123476693844900130885389134861087606785386033653955395246961365388290467491367489297081958400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G008082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (30227067361124453661823360595254132525606144184856133463553358873262123476693844900130885389134861087606785386033653955395246961365388290467491367489297081958400 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (576535556051720689045397960572321558487055667588350934287135293450586766752125642778985698492715093376289088936493949039368571498210683640813662862573568000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-8042660771590341500308034821321294205212403600656115454691673539144079141726535418809868804893791650714901892040418289399093198647953153429494050488276039361271 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 30227067361124453661823360595254132525606144184856133463553358873262123476693844900130885389134861087606785386033653955395246961365388290467491367489297081958400) * (576535556051720689045397960572321558487055667588350934287135293450586766752125642778985698492715093376289088936493949039368571498210683640813662862573568000000000000000000000 : Int) = (246222414901134868063332273790683545440027495776152958723822647881797267409019491488972297749928208062529727722078607976728366326426165886420056603649941225604891706562642981 : Int) * 30227067361124453661823360595254132525606144184856133463553358873262123476693844900130885389134861087606785386033653955395246961365388290467491367489297081958400 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P03LogY) * q11EdgeS005G008082P03LogP6) / ((1 : Rat) - (q11EdgeS005G008082P03LogY ^ 2))))) + ((q11EdgeS005G008082P03LogK : Rat) * L2.lo)) = N3.frac (246222414901134868063332273790683545440027495776152958723822647881797267409019491488972297749928208062529727722078607976728366326426165886420056603649941225604891706562642981) (576535556051720689045397960572321558487055667588350934287135293450586766752125642778985698492715093376289088936493949039368571498210683640813662862573568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (570938362276408563312862644473494962992302295449798377718336832702625425299062820925965089887872615583508536169896502400466092361487447635 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2747915214647677605620305508659466593236922198623284860323032624842011225153985900011898671739532826146071398730332177763204269215035299133408306135390643814400 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (4318152480160636237403337227893447503658020597836590494793336981894589068099120700018697912733551583943826483719093422199320994480769755781070195355613868851200 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-151912308074222363557992930893755363556590828602707539525451006850771155459785569725242507530412446351024284938110991799613901983130029624 : Int) * 2747915214647677605620305508659466593236922198623284860323032624842011225153985900011898671739532826146071398730332177763204269215035299133408306135390643814400 + (21192608696746614605974373882670139953308934336861060455617510629993086402613214072789781505110652981914003889868198302049040560054447511435206828101 : Int) * 570938362276408563312862644473494962992302295449798377718336832702625425299062820925965089887872615583508536169896502400466092361487447635) * (4318152480160636237403337227893447503658020597836590494793336981894589068099120700018697912733551583943826483719093422199320994480769755781070195355613868851200 : Int) = (-1148951538732014872711372757141408282827665788811902699897247172731499129695241073993196870756059493943209646634044314831713262286124894444042315033814498449007 : Int) * 570938362276408563312862644473494962992302295449798377718336832702625425299062820925965089887872615583508536169896502400466092361487447635 * 2747915214647677605620305508659466593236922198623284860323032624842011225153985900011898671739532826146071398730332177763204269215035299133408306135390643814400 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P03LogY) * q11EdgeS005G008082P03LogP6) / ((1 : Rat) - (q11EdgeS005G008082P03LogY ^ 2))))) = N3.frac (-1148951538732014872711372757141408282827665788811902699897247172731499129695241073993196870756059493943209646634044314831713262286124894444042315033814498449007) (4318152480160636237403337227893447503658020597836590494793336981894589068099120700018697912733551583943826483719093422199320994480769755781070195355613868851200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4318152480160636237403337227893447503658020597836590494793336981894589068099120700018697912733551583943826483719093422199320994480769755781070195355613868851200 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (842645704075 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (30227067361124453661823360595254132525606144184856133463553358873262123476693844900130885389134861087606785386033653955395246961365388290467491367489297081958400 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1148951538732014872711372757141408282827665788811902699897247172731499129695241073993196870756059493943209646634044314831713262286124894444042315033814498449007 : Int) * 842645704075 + (1 : Int) * 4318152480160636237403337227893447503658020597836590494793336981894589068099120700018697912733551583943826483719093422199320994480769755781070195355613868851200) * (30227067361124453661823360595254132525606144184856133463553358873262123476693844900130885389134861087606785386033653955395246961365388290467491367489297081958400 : Int) = (-8042660771088232487947249438716066484857468726412038717759137689556145758165640668196985132215639870655818099187912593841115471668943657414954889616030037056777 : Int) * 4318152480160636237403337227893447503658020597836590494793336981894589068099120700018697912733551583943826483719093422199320994480769755781070195355613868851200 * 842645704075 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P03LogY) * q11EdgeS005G008082P03LogP6) / ((1 : Rat) - (q11EdgeS005G008082P03LogY ^ 2))))) + ((q11EdgeS005G008082P03LogUp - q11EdgeS005G008082P03LogDown) / q11EdgeS005G008082P03LogDown)) = N3.frac (-8042660771088232487947249438716066484857468726412038717759137689556145758165640668196985132215639870655818099187912593841115471668943657414954889616030037056777) (30227067361124453661823360595254132525606144184856133463553358873262123476693844900130885389134861087606785386033653955395246961365388290467491367489297081958400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G008082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (30227067361124453661823360595254132525606144184856133463553358873262123476693844900130885389134861087606785386033653955395246961365388290467491367489297081958400 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (576535556051720689045397960572321558487055667588350934287135293450586766752125642778985698492715093376289088936493949039368571498210683640813662862573568000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-8042660771088232487947249438716066484857468726412038717759137689556145758165640668196985132215639870655818099187912593841115471668943657414954889616030037056777 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 30227067361124453661823360595254132525606144184856133463553358873262123476693844900130885389134861087606785386033653955395246961365388290467491367489297081958400) * (576535556051720689045397960572321558487055667588350934287135293450586766752125642778985698492715093376289088936493949039368571498210683640813662862573568000000000000000000000 : Int) = (246222414910711837446400595971743424247415004832994444118455788326987497149628624436629802711988099285659280148257360048978437134170061416547284536267345983962158921671310299 : Int) * 30227067361124453661823360595254132525606144184856133463553358873262123476693844900130885389134861087606785386033653955395246961365388290467491367489297081958400 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P03LogY) * q11EdgeS005G008082P03LogP6) / ((1 : Rat) - (q11EdgeS005G008082P03LogY ^ 2))))) + ((q11EdgeS005G008082P03LogUp - q11EdgeS005G008082P03LogDown) / q11EdgeS005G008082P03LogDown)) + ((q11EdgeS005G008082P03LogK : Rat) * L2.hi)) = N3.frac (246222414910711837446400595971743424247415004832994444118455788326987497149628624436629802711988099285659280148257360048978437134170061416547284536267345983962158921671310299) (576535556051720689045397960572321558487055667588350934287135293450586766752125642778985698492715093376289088936493949039368571498210683640813662862573568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (576535556051720689045397960572321558487055667588350934287135293450586766752125642778985698492715093376289088936493949039368571498210683640813662862573568000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (469571053096 : Int) * 576535556051720689045397960572321558487055667588350934287135293450586766752125642778985698492715093376289088936493949039368571498210683640813662862573568000000000000000000000 ≤ (246222414901134868063332273790683545440027495776152958723822647881797267409019491488972297749928208062529727722078607976728366326426165886420056603649941225604891706562642981 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (246222414901134868063332273790683545440027495776152958723822647881797267409019491488972297749928208062529727722078607976728366326426165886420056603649941225604891706562642981 : Int) * 1099511627776 < ((469571053096 : Int)+1) * 576535556051720689045397960572321558487055667588350934287135293450586766752125642778985698492715093376289088936493949039368571498210683640813662862573568000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P03LogY) * q11EdgeS005G008082P03LogP6) / ((1 : Rat) - (q11EdgeS005G008082P03LogY ^ 2))))) + ((q11EdgeS005G008082P03LogK : Rat) * L2.lo))) = N3.frac (469571053096) 1099511627776 := root129_rdn_cert (469571053096 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (576535556051720689045397960572321558487055667588350934287135293450586766752125642778985698492715093376289088936493949039368571498210683640813662862573568000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((469571053115 : Int)-1) * 576535556051720689045397960572321558487055667588350934287135293450586766752125642778985698492715093376289088936493949039368571498210683640813662862573568000000000000000000000 < (246222414910711837446400595971743424247415004832994444118455788326987497149628624436629802711988099285659280148257360048978437134170061416547284536267345983962158921671310299 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (246222414910711837446400595971743424247415004832994444118455788326987497149628624436629802711988099285659280148257360048978437134170061416547284536267345983962158921671310299 : Int) * 1099511627776 ≤ (469571053115 : Int) * 576535556051720689045397960572321558487055667588350934287135293450586766752125642778985698492715093376289088936493949039368571498210683640813662862573568000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P03LogY) * q11EdgeS005G008082P03LogP6) / ((1 : Rat) - (q11EdgeS005G008082P03LogY ^ 2))))) + ((q11EdgeS005G008082P03LogUp - q11EdgeS005G008082P03LogDown) / q11EdgeS005G008082P03LogDown)) + ((q11EdgeS005G008082P03LogK : Rat) * L2.hi))) = N3.frac (469571053115) 1099511627776 := root129_rup_cert (469571053115 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G008082P03LogPositive.lo = N3.frac (58696381637) (137438953472) := by simp only [q11EdgeS005G008082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G008082P03LogPositive.hi = N3.frac (469571053115) (1099511627776) := by simp only [q11EdgeS005G008082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (469571053096 : Int) * 137438953472 = (58696381637 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P03LogY) * q11EdgeS005G008082P03LogP6) / ((1 : Rat) - (q11EdgeS005G008082P03LogY ^ 2))))) + ((q11EdgeS005G008082P03LogK : Rat) * L2.lo))) = q11EdgeS005G008082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (469571053115 : Int) * 1099511627776 = (469571053115 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G008082P03LogY * q11EdgeS005G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P03LogY) * q11EdgeS005G008082P03LogP6) / ((1 : Rat) - (q11EdgeS005G008082P03LogY ^ 2))))) + ((q11EdgeS005G008082P03LogUp - q11EdgeS005G008082P03LogDown) / q11EdgeS005G008082P03LogDown)) + ((q11EdgeS005G008082P03LogK : Rat) * L2.hi))) = q11EdgeS005G008082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G008082P03LogValue : QI := ⟨((58696381637 : Rat) / 137438953472), ((469571053115 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G008082P03LogValue_exact : logI q11EdgeS005G008082P03LogArgument = q11EdgeS005G008082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G008082P03LogArgument q11EdgeS005G008082P03LogK q11EdgeS005G008082P03LogPositive q11EdgeS005G008082P03LogValue q11EdgeS005G008082P03LogK_exact q11EdgeS005G008082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P03LogArgument = N3.frac (629241529524557802698334088988537793030241) (410527446497366816638888125892172626562500) := by simp only [q11EdgeS005G008082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (410527446497366816638888125892172626562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 410527446497366816638888125892172626562500 < (629241529524557802698334088988537793030241 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G008082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P03LogPositive.lo = N3.frac (58696381637) (137438953472) := by simp only [q11EdgeS005G008082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G008082P03LogPositive.hi = N3.frac (469571053115) (1099511627776) := by simp only [q11EdgeS005G008082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G008082P03LogValue.lo = N3.frac (58696381637) (137438953472) := by simp only [q11EdgeS005G008082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G008082P03LogValue.hi = N3.frac (469571053115) (1099511627776) := by simp only [q11EdgeS005G008082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (58696381637 : Int) * 137438953472 = (58696381637 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082P03LogPositive.lo = q11EdgeS005G008082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (469571053115 : Int) * 1099511627776 = (469571053115 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G008082P03LogPositive.hi = q11EdgeS005G008082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G008082P03AtanMagnitude : Rat := ((302248132807593728079 : Rat) / 733408205393750000000)
def q11EdgeS005G008082P03AtanReduced : Rat := ((302248132807593728079 : Rat) / 733408205393750000000)
def q11EdgeS005G008082P03AtanRatio : Rat := ((-128911939778562543842 : Rat) / 1769064543595093728079)
def q11EdgeS005G008082P03AtanDown : Rat := ((-80121540653 : Rat) / 1099511627776)
def q11EdgeS005G008082P03AtanUp : Rat := ((-20030385163 : Rat) / 274877906944)
def q11EdgeS005G008082P03AtanIndex : Nat := 2
theorem q11EdgeS005G008082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G008082P03AtanArgument = q11EdgeS005G008082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G008082P03AtanArgument = N3.frac (302248132807593728079) (733408205393750000000) := by simp only [q11EdgeS005G008082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (733408205393750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 733408205393750000000 ≤ (302248132807593728079 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G008082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082P03AtanMagnitude = N3.frac (302248132807593728079) (733408205393750000000) := by simp only [q11EdgeS005G008082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (733408205393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (733408205393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (302248132807593728079 : Int) * 733408205393750000000 = (302248132807593728079 : Int) * 733408205393750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P03AtanArgument = q11EdgeS005G008082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G008082P03AtanMagnitude = q11EdgeS005G008082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G008082P03AtanMagnitude = N3.frac (302248132807593728079) (733408205393750000000) := by simp only [q11EdgeS005G008082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (733408205393750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (302248132807593728079 : Int) * 1 ≤ (1 : Int) * 733408205393750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G008082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082P03AtanReduced = N3.frac (302248132807593728079) (733408205393750000000) := by simp only [q11EdgeS005G008082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (733408205393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (733408205393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (302248132807593728079 : Int) * 733408205393750000000 = (302248132807593728079 : Int) * 733408205393750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P03AtanMagnitude = q11EdgeS005G008082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082P03AtanIndex_exact : atIdx q11EdgeS005G008082P03AtanReduced = q11EdgeS005G008082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G008082P03AtanReduced = N3.frac (302248132807593728079) (733408205393750000000) := by simp only [q11EdgeS005G008082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (733408205393750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 733408205393750000000 ≤ (302248132807593728079 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (733408205393750000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 733408205393750000000 ≤ (302248132807593728079 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (733408205393750000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (302248132807593728079 : Int) * 8 < (5 : Int) * 733408205393750000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G008082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G008082P03AtanIndex]
theorem q11EdgeS005G008082P03AtanRatio_exact : (q11EdgeS005G008082P03AtanReduced - (q11EdgeS005G008082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G008082P03AtanReduced * ((q11EdgeS005G008082P03AtanIndex : Rat) / 4)) = q11EdgeS005G008082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G008082P03AtanReduced = N3.frac (302248132807593728079) (733408205393750000000) := by simp only [q11EdgeS005G008082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G008082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G008082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G008082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G008082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (733408205393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (733408205393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((302248132807593728079 : Int) * 2 - (1 : Int) * 733408205393750000000) * (733408205393750000000 : Int) = (-64455969889281271921 : Int) * 733408205393750000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G008082P03AtanReduced - ((q11EdgeS005G008082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-64455969889281271921) (733408205393750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (733408205393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1466816410787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (302248132807593728079 : Int) * (1 : Int) * (1466816410787500000000 : Int) = (302248132807593728079 : Int) * 733408205393750000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P03AtanReduced * ((q11EdgeS005G008082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (302248132807593728079) (1466816410787500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1466816410787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1466816410787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1466816410787500000000 + (302248132807593728079 : Int) * 1) * (1466816410787500000000 : Int) = (1769064543595093728079 : Int) * 1 * 1466816410787500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G008082P03AtanReduced * ((q11EdgeS005G008082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1769064543595093728079) (1466816410787500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (733408205393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1466816410787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1769064543595093728079 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1769064543595093728079 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-64455969889281271921 : Int) * 1466816410787500000000 * (1769064543595093728079 : Int) = (-128911939778562543842 : Int) * 733408205393750000000 * (1769064543595093728079 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G008082P03AtanReduced - ((q11EdgeS005G008082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082P03AtanReduced * ((q11EdgeS005G008082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-128911939778562543842) (1769064543595093728079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G008082P03AtanRatio = N3.frac (-128911939778562543842) (1769064543595093728079) := by simp only [q11EdgeS005G008082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1769064543595093728079 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1769064543595093728079 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-128911939778562543842 : Int) * 1769064543595093728079 = (-128911939778562543842 : Int) * 1769064543595093728079 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G008082P03AtanReduced - ((q11EdgeS005G008082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082P03AtanReduced * ((q11EdgeS005G008082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G008082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G008082P03AtanDown_exact : rdn q11EdgeS005G008082P03AtanRatio = q11EdgeS005G008082P03AtanDown := by
  have hBridge1 : q11EdgeS005G008082P03AtanRatio = N3.frac (-128911939778562543842) (1769064543595093728079) := by simp only [q11EdgeS005G008082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1769064543595093728079 : Nat) := by decide +kernel
  have hInt3 : (-80121540653 : Int) * 1769064543595093728079 ≤ (-128911939778562543842 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-128911939778562543842 : Int) * 1099511627776 < ((-80121540653 : Int)+1) * 1769064543595093728079 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G008082P03AtanRatio) = N3.frac (-80121540653) 1099511627776 := root129_rdn_cert (-80121540653 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082P03AtanDown = N3.frac (-80121540653) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-80121540653 : Int) * 1099511627776 = (-80121540653 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G008082P03AtanRatio) = q11EdgeS005G008082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G008082P03AtanUp_exact : rup q11EdgeS005G008082P03AtanRatio = q11EdgeS005G008082P03AtanUp := by
  have hBridge1 : q11EdgeS005G008082P03AtanRatio = N3.frac (-128911939778562543842) (1769064543595093728079) := by simp only [q11EdgeS005G008082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1769064543595093728079 : Nat) := by decide +kernel
  have hInt3 : ((-80121540652 : Int)-1) * 1769064543595093728079 < (-128911939778562543842 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-128911939778562543842 : Int) * 1099511627776 ≤ (-80121540652 : Int) * 1769064543595093728079 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G008082P03AtanRatio) = N3.frac (-80121540652) 1099511627776 := root129_rup_cert (-80121540652 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082P03AtanUp = N3.frac (-20030385163) (274877906944) := by simp only [q11EdgeS005G008082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-80121540652 : Int) * 274877906944 = (-20030385163 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G008082P03AtanRatio) = q11EdgeS005G008082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G008082P03AtanH0 : Rat := ((115996219045377136184795436349081982830718462473598889316230741567809248036157256820622945589857667332479496687411183196449 : Rat) / (45 * 2 ^ 400))
def q11EdgeS005G008082P03AtanH1 : Rat := ((31938111268117182898744597181845214857904404707626640363287482299249493032281966805130739527869319 : Rat) / (45 * 2 ^ 320))
def q11EdgeS005G008082P03AtanH2 : Rat := ((15841558397898143570828784986884528575493058584252783724339823288814781969 : Rat) / (45 * 2 ^ 240))
def q11EdgeS005G008082P03AtanH3 : Rat := ((13099426186529512601397188991776696060090962245869 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G008082P03AtanH4 : Rat := ((1203673533115584357888205 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G008082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082P03AtanP1 : Rat := ((6419461276610331666409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G008082P03AtanP2 : Rat := ((41209483081899549172430755698789586858955281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G008082P03AtanP3 : Rat := ((264542680873382744915506327871351572919907322007081380697540855929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G008082P03AtanP4 : Rat := ((1698221495877365165365434745940248481134741630404631834898899930643717142811506757788961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G008082P03AtanP5 : Rat := ((10901667131892017679485161745350016974400751837682136333718838008512404907686543806676733674635737307474711049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G008082P03AtanP6 : Rat := ((69982830003676424774206254180236475054336684494248758954535701015972085808336625727695400169044088255051928495280249730161934453041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G008082P03AtanH6_exact : hsum (-q11EdgeS005G008082P03AtanDown ^ 2) 6 0 = q11EdgeS005G008082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G008082P03AtanDown = N3.frac (-80121540653) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80121540653 : Int) * (-80121540653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6419461276610331666409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P03AtanDown ^ 2) = (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) := pow_two q11EdgeS005G008082P03AtanDown
  have hBridge8 : (q11EdgeS005G008082P03AtanDown ^ 2) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P03AtanDown ^ 2)) = N3.frac (-6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G008082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G008082P03AtanH5_exact : hsum (-q11EdgeS005G008082P03AtanDown ^ 2) 5 1 = q11EdgeS005G008082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G008082P03AtanDown = N3.frac (-80121540653) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80121540653 : Int) * (-80121540653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6419461276610331666409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P03AtanDown ^ 2) = (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) := pow_two q11EdgeS005G008082P03AtanDown
  have hBridge8 : (q11EdgeS005G008082P03AtanDown ^ 2) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P03AtanDown ^ 2)) = N3.frac (-6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6419461276610331666409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P03AtanDown ^ 2)) * q11EdgeS005G008082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082P03AtanDown ^ 2)) * q11EdgeS005G008082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082P03AtanDown ^ 2)) * q11EdgeS005G008082P03AtanH6)) = q11EdgeS005G008082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P03AtanDown ^ 2) 5 0 q11EdgeS005G008082P03AtanH6 q11EdgeS005G008082P03AtanH5 q11EdgeS005G008082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5337e4317c06d0b4 : q11EdgeS005G008082P03AtanH4 = N3.frac (1203673533115584357888205) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G008082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P03AtanH4_exact : hsum (-q11EdgeS005G008082P03AtanDown ^ 2) 4 2 = q11EdgeS005G008082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G008082P03AtanDown = N3.frac (-80121540653) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80121540653 : Int) * (-80121540653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6419461276610331666409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P03AtanDown ^ 2) = (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) := pow_two q11EdgeS005G008082P03AtanDown
  have hBridge8 : (q11EdgeS005G008082P03AtanDown ^ 2) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P03AtanDown ^ 2)) = N3.frac (-6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P03AtanH4 = N3.frac (1203673533115584357888205) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5337e4317c06d0b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-6419461276610331666409 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-583587388782757424219 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P03AtanDown ^ 2)) * q11EdgeS005G008082P03AtanH5) = N3.frac (-583587388782757424219) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-583587388782757424219 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1203673533115584357888205 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082P03AtanDown ^ 2)) * q11EdgeS005G008082P03AtanH5)) = N3.frac (1203673533115584357888205) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1203673533115584357888205 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1203673533115584357888205 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082P03AtanDown ^ 2)) * q11EdgeS005G008082P03AtanH5)) = q11EdgeS005G008082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P03AtanDown ^ 2) 4 1 q11EdgeS005G008082P03AtanH5 q11EdgeS005G008082P03AtanH4 q11EdgeS005G008082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_36ef804e370ec322 : q11EdgeS005G008082P03AtanH3 = N3.frac (13099426186529512601397188991776696060090962245869) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G008082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P03AtanH3_exact : hsum (-q11EdgeS005G008082P03AtanDown ^ 2) 3 3 = q11EdgeS005G008082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G008082P03AtanDown = N3.frac (-80121540653) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80121540653 : Int) * (-80121540653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6419461276610331666409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P03AtanDown ^ 2) = (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) := pow_two q11EdgeS005G008082P03AtanDown
  have hBridge8 : (q11EdgeS005G008082P03AtanDown ^ 2) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P03AtanDown ^ 2)) = N3.frac (-6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P03AtanH3 = N3.frac (13099426186529512601397188991776696060090962245869) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_36ef804e370ec322
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P03AtanH4 = N3.frac (1203673533115584357888205) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5337e4317c06d0b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-6419461276610331666409 : Int) * (1203673533115584357888205 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-7726935635516237490853500381407302401775805845 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P03AtanDown ^ 2)) * q11EdgeS005G008082P03AtanH4) = N3.frac (-7726935635516237490853500381407302401775805845) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-7726935635516237490853500381407302401775805845 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13099426186529512601397188991776696060090962245869 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082P03AtanDown ^ 2)) * q11EdgeS005G008082P03AtanH4)) = N3.frac (13099426186529512601397188991776696060090962245869) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13099426186529512601397188991776696060090962245869 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13099426186529512601397188991776696060090962245869 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082P03AtanDown ^ 2)) * q11EdgeS005G008082P03AtanH4)) = q11EdgeS005G008082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P03AtanDown ^ 2) 3 2 q11EdgeS005G008082P03AtanH4 q11EdgeS005G008082P03AtanH3 q11EdgeS005G008082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dcdcdd96075842a2 : q11EdgeS005G008082P03AtanH2 = N3.frac (15841558397898143570828784986884528575493058584252783724339823288814781969) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G008082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P03AtanH2_exact : hsum (-q11EdgeS005G008082P03AtanDown ^ 2) 2 4 = q11EdgeS005G008082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G008082P03AtanDown = N3.frac (-80121540653) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80121540653 : Int) * (-80121540653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6419461276610331666409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P03AtanDown ^ 2) = (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) := pow_two q11EdgeS005G008082P03AtanDown
  have hBridge8 : (q11EdgeS005G008082P03AtanDown ^ 2) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P03AtanDown ^ 2)) = N3.frac (-6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P03AtanH2 = N3.frac (15841558397898143570828784986884528575493058584252783724339823288814781969) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dcdcdd96075842a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P03AtanH3 = N3.frac (13099426186529512601397188991776696060090962245869) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_36ef804e370ec322
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-6419461276610331666409 : Int) * (13099426186529512601397188991776696060090962245869 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-12013037021463079084178503960347613390859297525557379750926504563759203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P03AtanDown ^ 2)) * q11EdgeS005G008082P03AtanH3) = N3.frac (-12013037021463079084178503960347613390859297525557379750926504563759203) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-12013037021463079084178503960347613390859297525557379750926504563759203 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15841558397898143570828784986884528575493058584252783724339823288814781969 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082P03AtanDown ^ 2)) * q11EdgeS005G008082P03AtanH3)) = N3.frac (15841558397898143570828784986884528575493058584252783724339823288814781969) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15841558397898143570828784986884528575493058584252783724339823288814781969 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15841558397898143570828784986884528575493058584252783724339823288814781969 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082P03AtanDown ^ 2)) * q11EdgeS005G008082P03AtanH3)) = q11EdgeS005G008082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P03AtanDown ^ 2) 2 3 q11EdgeS005G008082P03AtanH3 q11EdgeS005G008082P03AtanH2 q11EdgeS005G008082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b83c8011ed2f09be : q11EdgeS005G008082P03AtanH1 = N3.frac (31938111268117182898744597181845214857904404707626640363287482299249493032281966805130739527869319) (((45 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G008082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P03AtanH1_exact : hsum (-q11EdgeS005G008082P03AtanDown ^ 2) 1 5 = q11EdgeS005G008082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G008082P03AtanDown = N3.frac (-80121540653) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80121540653 : Int) * (-80121540653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6419461276610331666409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P03AtanDown ^ 2) = (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) := pow_two q11EdgeS005G008082P03AtanDown
  have hBridge8 : (q11EdgeS005G008082P03AtanDown ^ 2) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P03AtanDown ^ 2)) = N3.frac (-6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P03AtanH1 = N3.frac (31938111268117182898744597181845214857904404707626640363287482299249493032281966805130739527869319) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b83c8011ed2f09be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P03AtanH2 = N3.frac (15841558397898143570828784986884528575493058584252783724339823288814781969) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dcdcdd96075842a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-6419461276610331666409 : Int) * (15841558397898143570828784986884528575493058584252783724339823288814781969 : Int) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (-101694270696468337180728410698066861136163127723151185918141818083802854427641445213691776179321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P03AtanDown ^ 2)) * q11EdgeS005G008082P03AtanH2) = N3.frac (-101694270696468337180728410698066861136163127723151185918141818083802854427641445213691776179321) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 320 : Nat) : Int) + (-101694270696468337180728410698066861136163127723151185918141818083802854427641445213691776179321 : Int) * 3) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (31938111268117182898744597181845214857904404707626640363287482299249493032281966805130739527869319 : Int) * 3 * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082P03AtanDown ^ 2)) * q11EdgeS005G008082P03AtanH2)) = N3.frac (31938111268117182898744597181845214857904404707626640363287482299249493032281966805130739527869319) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (31938111268117182898744597181845214857904404707626640363287482299249493032281966805130739527869319 : Int) * ((45 * 2 ^ 320 : Nat) : Int) = (31938111268117182898744597181845214857904404707626640363287482299249493032281966805130739527869319 : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082P03AtanDown ^ 2)) * q11EdgeS005G008082P03AtanH2)) = q11EdgeS005G008082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P03AtanDown ^ 2) 1 4 q11EdgeS005G008082P03AtanH2 q11EdgeS005G008082P03AtanH1 q11EdgeS005G008082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ea8df196400492f4 : q11EdgeS005G008082P03AtanH0 = N3.frac (115996219045377136184795436349081982830718462473598889316230741567809248036157256820622945589857667332479496687411183196449) (((45 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G008082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P03AtanH0_exact : hsum (-q11EdgeS005G008082P03AtanDown ^ 2) 0 6 = q11EdgeS005G008082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G008082P03AtanDown = N3.frac (-80121540653) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80121540653 : Int) * (-80121540653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6419461276610331666409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P03AtanDown ^ 2) = (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) := pow_two q11EdgeS005G008082P03AtanDown
  have hBridge8 : (q11EdgeS005G008082P03AtanDown ^ 2) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P03AtanDown ^ 2)) = N3.frac (-6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P03AtanH0 = N3.frac (115996219045377136184795436349081982830718462473598889316230741567809248036157256820622945589857667332479496687411183196449) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ea8df196400492f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P03AtanH1 = N3.frac (31938111268117182898744597181845214857904404707626640363287482299249493032281966805130739527869319) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b83c8011ed2f09be
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-6419461276610331666409 : Int) * (31938111268117182898744597181845214857904404707626640363287482299249493032281966805130739527869319 : Int) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (-205025468533750349720926391053551514118298203716168761148929476519894954600596937711095307748535082136146051362454005471 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P03AtanDown ^ 2)) * q11EdgeS005G008082P03AtanH1) = N3.frac (-205025468533750349720926391053551514118298203716168761148929476519894954600596937711095307748535082136146051362454005471) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 400 : Nat) : Int) + (-205025468533750349720926391053551514118298203716168761148929476519894954600596937711095307748535082136146051362454005471 : Int) * 1) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (115996219045377136184795436349081982830718462473598889316230741567809248036157256820622945589857667332479496687411183196449 : Int) * 1 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082P03AtanDown ^ 2)) * q11EdgeS005G008082P03AtanH1)) = N3.frac (115996219045377136184795436349081982830718462473598889316230741567809248036157256820622945589857667332479496687411183196449) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (115996219045377136184795436349081982830718462473598889316230741567809248036157256820622945589857667332479496687411183196449 : Int) * ((45 * 2 ^ 400 : Nat) : Int) = (115996219045377136184795436349081982830718462473598889316230741567809248036157256820622945589857667332479496687411183196449 : Int) * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082P03AtanDown ^ 2)) * q11EdgeS005G008082P03AtanH1)) = q11EdgeS005G008082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P03AtanDown ^ 2) 0 5 q11EdgeS005G008082P03AtanH1 q11EdgeS005G008082P03AtanH0 q11EdgeS005G008082P03AtanH1_exact hBridge33
theorem q11EdgeS005G008082P03AtanP0_exact : (q11EdgeS005G008082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G008082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G008082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1d5fd065a111a62e : q11EdgeS005G008082P03AtanP1 = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G008082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P03AtanP1_exact : (q11EdgeS005G008082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G008082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G008082P03AtanP1 = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d5fd065a111a62e
  have hBridge2 : q11EdgeS005G008082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P03AtanDown = N3.frac (-80121540653) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80121540653 : Int) * (-80121540653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6419461276610331666409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P03AtanDown ^ 2) = (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) := pow_two q11EdgeS005G008082P03AtanDown
  have hBridge10 : (q11EdgeS005G008082P03AtanDown ^ 2) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6419461276610331666409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6419461276610331666409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P03AtanP0 * (q11EdgeS005G008082P03AtanDown ^ 2)) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6419461276610331666409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6419461276610331666409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P03AtanP0 * (q11EdgeS005G008082P03AtanDown ^ 2)) = q11EdgeS005G008082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P03AtanDown ^ 2) 0 q11EdgeS005G008082P03AtanP0 q11EdgeS005G008082P03AtanP1 q11EdgeS005G008082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fd053a4b0130f358 : q11EdgeS005G008082P03AtanP2 = N3.frac (41209483081899549172430755698789586858955281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G008082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P03AtanP2_exact : (q11EdgeS005G008082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G008082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G008082P03AtanP2 = N3.frac (41209483081899549172430755698789586858955281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fd053a4b0130f358
  have hBridge2 : q11EdgeS005G008082P03AtanP1 = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d5fd065a111a62e
  have hBridge3 : q11EdgeS005G008082P03AtanDown = N3.frac (-80121540653) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80121540653 : Int) * (-80121540653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6419461276610331666409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P03AtanDown ^ 2) = (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) := pow_two q11EdgeS005G008082P03AtanDown
  have hBridge10 : (q11EdgeS005G008082P03AtanDown ^ 2) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6419461276610331666409 : Int) * (6419461276610331666409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (41209483081899549172430755698789586858955281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P03AtanP1 * (q11EdgeS005G008082P03AtanDown ^ 2)) = N3.frac (41209483081899549172430755698789586858955281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41209483081899549172430755698789586858955281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (41209483081899549172430755698789586858955281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P03AtanP1 * (q11EdgeS005G008082P03AtanDown ^ 2)) = q11EdgeS005G008082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P03AtanDown ^ 2) 1 q11EdgeS005G008082P03AtanP1 q11EdgeS005G008082P03AtanP2 q11EdgeS005G008082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_52713c965b42dce1 : q11EdgeS005G008082P03AtanP3 = N3.frac (264542680873382744915506327871351572919907322007081380697540855929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G008082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P03AtanP3_exact : (q11EdgeS005G008082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G008082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G008082P03AtanP3 = N3.frac (264542680873382744915506327871351572919907322007081380697540855929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_52713c965b42dce1
  have hBridge2 : q11EdgeS005G008082P03AtanP2 = N3.frac (41209483081899549172430755698789586858955281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fd053a4b0130f358
  have hBridge3 : q11EdgeS005G008082P03AtanDown = N3.frac (-80121540653) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80121540653 : Int) * (-80121540653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6419461276610331666409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P03AtanDown ^ 2) = (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) := pow_two q11EdgeS005G008082P03AtanDown
  have hBridge10 : (q11EdgeS005G008082P03AtanDown ^ 2) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41209483081899549172430755698789586858955281 : Int) * (6419461276610331666409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (264542680873382744915506327871351572919907322007081380697540855929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P03AtanP2 * (q11EdgeS005G008082P03AtanDown ^ 2)) = N3.frac (264542680873382744915506327871351572919907322007081380697540855929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (264542680873382744915506327871351572919907322007081380697540855929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (264542680873382744915506327871351572919907322007081380697540855929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P03AtanP2 * (q11EdgeS005G008082P03AtanDown ^ 2)) = q11EdgeS005G008082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P03AtanDown ^ 2) 2 q11EdgeS005G008082P03AtanP2 q11EdgeS005G008082P03AtanP3 q11EdgeS005G008082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_87c622448b813a8a : q11EdgeS005G008082P03AtanP4 = N3.frac (1698221495877365165365434745940248481134741630404631834898899930643717142811506757788961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G008082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P03AtanP4_exact : (q11EdgeS005G008082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G008082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G008082P03AtanP4 = N3.frac (1698221495877365165365434745940248481134741630404631834898899930643717142811506757788961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87c622448b813a8a
  have hBridge2 : q11EdgeS005G008082P03AtanP3 = N3.frac (264542680873382744915506327871351572919907322007081380697540855929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_52713c965b42dce1
  have hBridge3 : q11EdgeS005G008082P03AtanDown = N3.frac (-80121540653) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80121540653 : Int) * (-80121540653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6419461276610331666409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P03AtanDown ^ 2) = (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) := pow_two q11EdgeS005G008082P03AtanDown
  have hBridge10 : (q11EdgeS005G008082P03AtanDown ^ 2) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (264542680873382744915506327871351572919907322007081380697540855929 : Int) * (6419461276610331666409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1698221495877365165365434745940248481134741630404631834898899930643717142811506757788961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P03AtanP3 * (q11EdgeS005G008082P03AtanDown ^ 2)) = N3.frac (1698221495877365165365434745940248481134741630404631834898899930643717142811506757788961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1698221495877365165365434745940248481134741630404631834898899930643717142811506757788961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1698221495877365165365434745940248481134741630404631834898899930643717142811506757788961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P03AtanP3 * (q11EdgeS005G008082P03AtanDown ^ 2)) = q11EdgeS005G008082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P03AtanDown ^ 2) 3 q11EdgeS005G008082P03AtanP3 q11EdgeS005G008082P03AtanP4 q11EdgeS005G008082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_579222adacf2dab0 : q11EdgeS005G008082P03AtanP5 = N3.frac (10901667131892017679485161745350016974400751837682136333718838008512404907686543806676733674635737307474711049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G008082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P03AtanP5_exact : (q11EdgeS005G008082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G008082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G008082P03AtanP5 = N3.frac (10901667131892017679485161745350016974400751837682136333718838008512404907686543806676733674635737307474711049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_579222adacf2dab0
  have hBridge2 : q11EdgeS005G008082P03AtanP4 = N3.frac (1698221495877365165365434745940248481134741630404631834898899930643717142811506757788961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87c622448b813a8a
  have hBridge3 : q11EdgeS005G008082P03AtanDown = N3.frac (-80121540653) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80121540653 : Int) * (-80121540653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6419461276610331666409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P03AtanDown ^ 2) = (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) := pow_two q11EdgeS005G008082P03AtanDown
  have hBridge10 : (q11EdgeS005G008082P03AtanDown ^ 2) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1698221495877365165365434745940248481134741630404631834898899930643717142811506757788961 : Int) * (6419461276610331666409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10901667131892017679485161745350016974400751837682136333718838008512404907686543806676733674635737307474711049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P03AtanP4 * (q11EdgeS005G008082P03AtanDown ^ 2)) = N3.frac (10901667131892017679485161745350016974400751837682136333718838008512404907686543806676733674635737307474711049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10901667131892017679485161745350016974400751837682136333718838008512404907686543806676733674635737307474711049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10901667131892017679485161745350016974400751837682136333718838008512404907686543806676733674635737307474711049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P03AtanP4 * (q11EdgeS005G008082P03AtanDown ^ 2)) = q11EdgeS005G008082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P03AtanDown ^ 2) 4 q11EdgeS005G008082P03AtanP4 q11EdgeS005G008082P03AtanP5 q11EdgeS005G008082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7de24b8e544e3f7e : q11EdgeS005G008082P03AtanP6 = N3.frac (69982830003676424774206254180236475054336684494248758954535701015972085808336625727695400169044088255051928495280249730161934453041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G008082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P03AtanP6_exact : (q11EdgeS005G008082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G008082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G008082P03AtanP6 = N3.frac (69982830003676424774206254180236475054336684494248758954535701015972085808336625727695400169044088255051928495280249730161934453041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7de24b8e544e3f7e
  have hBridge2 : q11EdgeS005G008082P03AtanP5 = N3.frac (10901667131892017679485161745350016974400751837682136333718838008512404907686543806676733674635737307474711049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_579222adacf2dab0
  have hBridge3 : q11EdgeS005G008082P03AtanDown = N3.frac (-80121540653) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80121540653 : Int) * (-80121540653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6419461276610331666409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P03AtanDown ^ 2) = (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanDown) := pow_two q11EdgeS005G008082P03AtanDown
  have hBridge10 : (q11EdgeS005G008082P03AtanDown ^ 2) = N3.frac (6419461276610331666409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10901667131892017679485161745350016974400751837682136333718838008512404907686543806676733674635737307474711049 : Int) * (6419461276610331666409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (69982830003676424774206254180236475054336684494248758954535701015972085808336625727695400169044088255051928495280249730161934453041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P03AtanP5 * (q11EdgeS005G008082P03AtanDown ^ 2)) = N3.frac (69982830003676424774206254180236475054336684494248758954535701015972085808336625727695400169044088255051928495280249730161934453041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69982830003676424774206254180236475054336684494248758954535701015972085808336625727695400169044088255051928495280249730161934453041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (69982830003676424774206254180236475054336684494248758954535701015972085808336625727695400169044088255051928495280249730161934453041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P03AtanP5 * (q11EdgeS005G008082P03AtanDown ^ 2)) = q11EdgeS005G008082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P03AtanDown ^ 2) 5 q11EdgeS005G008082P03AtanP5 q11EdgeS005G008082P03AtanP6 q11EdgeS005G008082P03AtanP5_exact hBridge19
def q11EdgeS005G008082P03AtanSeries : QI := ⟨((-146061625846139016223069048761229593516468719547960556352138709192287116446573684510993071241835786041434809168725986873332104715663411851741005212445003834521 : Rat) / (585 * 2 ^ 520)), ((-146061625844312288679239869666478728753393107478984356687545142102232835268497549848304721827806197435798528300388453236963141383161310301414581845418736261991 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS005G008082P03AtanShifted : QI := ⟨((74855912009389165444866573586664460870029814670081466298346570019810860353793663321583447072134866962370294283688974951314484076443340002624980441789829178036441259131918519 : Rat) / (55789947509765625 * 2 ^ 520)), ((14971182401912675151844048596619449716896660757592409958518894328427851201509846846302546820951124298100015002276716519912627926883518725723785332981458738188411182415585653 : Rat) / (11157989501953125 * 2 ^ 520))⟩
def q11EdgeS005G008082P03AtanPositive : QI := ⟨((74855912009389165444866573586664460870029814670081466298346570019810860353793663321583447072134866962370294283688974951314484076443340002624980441789829178036441259131918519 : Rat) / (55789947509765625 * 2 ^ 520)), ((14971182401912675151844048596619449716896660757592409958518894328427851201509846846302546820951124298100015002276716519912627926883518725723785332981458738188411182415585653 : Rat) / (11157989501953125 * 2 ^ 520))⟩
def q11EdgeS005G008082P03AtanValue : QI := ⟨((429805763075 : Rat) / 1099511627776), ((429805763077 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_31ef75ed35139bdd : q11EdgeS005G008082P03AtanSeries.lo = N3.frac (-146061625846139016223069048761229593516468719547960556352138709192287116446573684510993071241835786041434809168725986873332104715663411851741005212445003834521) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68cd6e921d995196 : q11EdgeS005G008082P03AtanSeries.hi = N3.frac (-146061625844312288679239869666478728753393107478984356687545142102232835268497549848304721827806197435798528300388453236963141383161310301414581845418736261991) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P03AtanSeries_exact : atser q11EdgeS005G008082P03AtanRatio = q11EdgeS005G008082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G008082P03AtanRatio q11EdgeS005G008082P03AtanDown q11EdgeS005G008082P03AtanUp q11EdgeS005G008082P03AtanH0 q11EdgeS005G008082P03AtanP6 q11EdgeS005G008082P03AtanSeries
    q11EdgeS005G008082P03AtanDown_exact q11EdgeS005G008082P03AtanUp_exact q11EdgeS005G008082P03AtanH0_exact q11EdgeS005G008082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P03AtanDown = N3.frac (-80121540653) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082P03AtanUp = N3.frac (-20030385163) (274877906944) := by simp only [q11EdgeS005G008082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082P03AtanH0 = N3.frac (115996219045377136184795436349081982830718462473598889316230741567809248036157256820622945589857667332479496687411183196449) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ea8df196400492f4
  have hBridge7 : q11EdgeS005G008082P03AtanP6 = N3.frac (69982830003676424774206254180236475054336684494248758954535701015972085808336625727695400169044088255051928495280249730161934453041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7de24b8e544e3f7e
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-80121540653 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (-80121540653 : Int) * (115996219045377136184795436349081982830718462473598889316230741567809248036157256820622945589857667332479496687411183196449 : Int) * (((45 * 2 ^ 440 : Nat) : Int) : Int) = (-9293795779838477068546804873931845986601257308276108349566028733253565622678334066254502863862388157663006061129393947801119038741197 : Int) * 1099511627776 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanH0) = N3.frac (-9293795779838477068546804873931845986601257308276108349566028733253565622678334066254502863862388157663006061129393947801119038741197) (((45 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G008082P03AtanDown) = N3.frac (80121540653) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-80121540653) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (80121540653 : Int) * (69982830003676424774206254180236475054336684494248758954535701015972085808336625727695400169044088255051928495280249730161934453041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5607132159151548807004262740108667925219457050655186685270629947691060875405847324550392712645168989276462921560645647383161711552445800975773 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G008082P03AtanDown) * q11EdgeS005G008082P03AtanP6) = N3.frac (5607132159151548807004262740108667925219457050655186685270629947691060875405847324550392712645168989276462921560645647383161711552445800975773) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (5607132159151548807004262740108667925219457050655186685270629947691060875405847324550392712645168989276462921560645647383161711552445800975773 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5607132159151548807004262740108667925219457050655186685270629947691060875405847324550392712645168989276462921560645647383161711552445800975773 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G008082P03AtanDown) * q11EdgeS005G008082P03AtanP6) / (13 : Rat)) = N3.frac (5607132159151548807004262740108667925219457050655186685270629947691060875405847324550392712645168989276462921560645647383161711552445800975773) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt33 : ((-9293795779838477068546804873931845986601257308276108349566028733253565622678334066254502863862388157663006061129393947801119038741197 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5607132159151548807004262740108667925219457050655186685270629947691060875405847324550392712645168989276462921560645647383161711552445800975773 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (-146061625846139016223069048761229593516468719547960556352138709192287116446573684510993071241835786041434809168725986873332104715663411851741005212445003834521 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanH0) - (((-q11EdgeS005G008082P03AtanDown) * q11EdgeS005G008082P03AtanP6) / (13 : Rat))) = N3.frac (-146061625846139016223069048761229593516468719547960556352138709192287116446573684510993071241835786041434809168725986873332104715663411851741005212445003834521) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt38 : ((-9293795779838477068546804873931845986601257308276108349566028733253565622678334066254502863862388157663006061129393947801119038741197 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5607132159151548807004262740108667925219457050655186685270629947691060875405847324550392712645168989276462921560645647383161711552445800975773 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (-146061625846138511581174725121836963132822109767847286601004150225485442089878392315514284715576576506090671103516951991669164257555147367186965492322916014951 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanH0) + (((-q11EdgeS005G008082P03AtanDown) * q11EdgeS005G008082P03AtanP6) / (13 : Rat))) = N3.frac (-146061625846138511581174725121836963132822109767847286601004150225485442089878392315514284715576576506090671103516951991669164257555147367186965492322916014951) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-20030385163 : Int) * 1099511627776 - (-80121540653 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G008082P03AtanUp - q11EdgeS005G008082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt48 : ((-146061625846138511581174725121836963132822109767847286601004150225485442089878392315514284715576576506090671103516951991669164257555147367186965492322916014951 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 520 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (-146061625844312288679239869666478728753393107478984356687545142102232835268497549848304721827806197435798528300388453236963141383161310301414581845418736261991 : Int) * ((585 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanH0) + (((-q11EdgeS005G008082P03AtanDown) * q11EdgeS005G008082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G008082P03AtanUp - q11EdgeS005G008082P03AtanDown)) = N3.frac (-146061625844312288679239869666478728753393107478984356687545142102232835268497549848304721827806197435798528300388453236963141383161310301414581845418736261991) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G008082P03AtanSeries.lo = N3.frac (-146061625846139016223069048761229593516468719547960556352138709192287116446573684510993071241835786041434809168725986873332104715663411851741005212445003834521) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31ef75ed35139bdd
  have hBridge53 : q11EdgeS005G008082P03AtanSeries.hi = N3.frac (-146061625844312288679239869666478728753393107478984356687545142102232835268497549848304721827806197435798528300388453236963141383161310301414581845418736261991) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68cd6e921d995196
  have hInt54 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt56 : (-146061625846139016223069048761229593516468719547960556352138709192287116446573684510993071241835786041434809168725986873332104715663411851741005212445003834521 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (-146061625846139016223069048761229593516468719547960556352138709192287116446573684510993071241835786041434809168725986873332104715663411851741005212445003834521 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanH0) - (((-q11EdgeS005G008082P03AtanDown) * q11EdgeS005G008082P03AtanP6) / (13 : Rat))) = q11EdgeS005G008082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt60 : (-146061625844312288679239869666478728753393107478984356687545142102232835268497549848304721827806197435798528300388453236963141383161310301414581845418736261991 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (-146061625844312288679239869666478728753393107478984356687545142102232835268497549848304721827806197435798528300388453236963141383161310301414581845418736261991 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G008082P03AtanDown * q11EdgeS005G008082P03AtanH0) + (((-q11EdgeS005G008082P03AtanDown) * q11EdgeS005G008082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G008082P03AtanUp - q11EdgeS005G008082P03AtanDown)) = q11EdgeS005G008082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b533fef3cc1c26b1 : q11EdgeS005G008082P03AtanShifted.lo = N3.frac (74855912009389165444866573586664460870029814670081466298346570019810860353793663321583447072134866962370294283688974951314484076443340002624980441789829178036441259131918519) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1888a1bc627d675 : q11EdgeS005G008082P03AtanShifted.hi = N3.frac (14971182401912675151844048596619449716896660757592409958518894328427851201509846846302546820951124298100015002276716519912627926883518725723785332981458738188411182415585653) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P03AtanShifted_exact : atanS q11EdgeS005G008082P03AtanReduced = q11EdgeS005G008082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G008082P03AtanReduced q11EdgeS005G008082P03AtanRatio q11EdgeS005G008082P03AtanIndex q11EdgeS005G008082P03AtanSeries q11EdgeS005G008082P03AtanShifted
    q11EdgeS005G008082P03AtanIndex_exact q11EdgeS005G008082P03AtanRatio_exact q11EdgeS005G008082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082P03AtanSeries.lo = N3.frac (-146061625846139016223069048761229593516468719547960556352138709192287116446573684510993071241835786041434809168725986873332104715663411851741005212445003834521) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31ef75ed35139bdd
  have hBridge9 : q11EdgeS005G008082P03AtanSeries.hi = N3.frac (-146061625844312288679239869666478728753393107478984356687545142102232835268497549848304721827806197435798528300388453236963141383161310301414581845418736261991) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68cd6e921d995196
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt12 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt13 : ((463647609000806116214 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (-146061625846139016223069048761229593516468719547960556352138709192287116446573684510993071241835786041434809168725986873332104715663411851741005212445003834521 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (74855912009389165444866573586664460870029814670081466298346570019810860353793663321583447072134866962370294283688974951314484076443340002624980441789829178036441259131918519 : Int) * 1000000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G008082P03AtanSeries.lo) = N3.frac (74855912009389165444866573586664460870029814670081466298346570019810860353793663321583447072134866962370294283688974951314484076443340002624980441789829178036441259131918519) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt17 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt18 : ((463647609000806116215 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (-146061625844312288679239869666478728753393107478984356687545142102232835268497549848304721827806197435798528300388453236963141383161310301414581845418736261991 : Int) * 1000000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (14971182401912675151844048596619449716896660757592409958518894328427851201509846846302546820951124298100015002276716519912627926883518725723785332981458738188411182415585653 : Int) * 1000000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G008082P03AtanSeries.hi) = N3.frac (14971182401912675151844048596619449716896660757592409958518894328427851201509846846302546820951124298100015002276716519912627926883518725723785332981458738188411182415585653) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G008082P03AtanShifted.lo = N3.frac (74855912009389165444866573586664460870029814670081466298346570019810860353793663321583447072134866962370294283688974951314484076443340002624980441789829178036441259131918519) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b533fef3cc1c26b1
  have hBridge21 : q11EdgeS005G008082P03AtanShifted.hi = N3.frac (14971182401912675151844048596619449716896660757592409958518894328427851201509846846302546820951124298100015002276716519912627926883518725723785332981458738188411182415585653) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1888a1bc627d675
  have hInt22 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt23 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt24 : (74855912009389165444866573586664460870029814670081466298346570019810860353793663321583447072134866962370294283688974951314484076443340002624980441789829178036441259131918519 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (74855912009389165444866573586664460870029814670081466298346570019810860353793663321583447072134866962370294283688974951314484076443340002624980441789829178036441259131918519 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G008082P03AtanSeries.lo) = q11EdgeS005G008082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt27 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt28 : (14971182401912675151844048596619449716896660757592409958518894328427851201509846846302546820951124298100015002276716519912627926883518725723785332981458738188411182415585653 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (14971182401912675151844048596619449716896660757592409958518894328427851201509846846302546820951124298100015002276716519912627926883518725723785332981458738188411182415585653 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G008082P03AtanSeries.hi) = q11EdgeS005G008082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G008082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_85b489ded2f6f6bf : q11EdgeS005G008082P03AtanPositive.lo = N3.frac (74855912009389165444866573586664460870029814670081466298346570019810860353793663321583447072134866962370294283688974951314484076443340002624980441789829178036441259131918519) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2841b6121fda38d : q11EdgeS005G008082P03AtanPositive.hi = N3.frac (14971182401912675151844048596619449716896660757592409958518894328427851201509846846302546820951124298100015002276716519912627926883518725723785332981458738188411182415585653) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P03AtanPositive_exact : atanP q11EdgeS005G008082P03AtanMagnitude = q11EdgeS005G008082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G008082P03AtanMagnitude q11EdgeS005G008082P03AtanReduced q11EdgeS005G008082P03AtanShifted q11EdgeS005G008082P03AtanPositive
    q11EdgeS005G008082P03AtanReduced_exact q11EdgeS005G008082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P03AtanMagnitude = N3.frac (302248132807593728079) (733408205393750000000) := by simp only [q11EdgeS005G008082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (733408205393750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (302248132807593728079 : Int) * 1 ≤ (1 : Int) * 733408205393750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G008082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P03AtanShifted.lo = N3.frac (74855912009389165444866573586664460870029814670081466298346570019810860353793663321583447072134866962370294283688974951314484076443340002624980441789829178036441259131918519) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b533fef3cc1c26b1
  have hBridge10 : q11EdgeS005G008082P03AtanShifted.hi = N3.frac (14971182401912675151844048596619449716896660757592409958518894328427851201509846846302546820951124298100015002276716519912627926883518725723785332981458738188411182415585653) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1888a1bc627d675
  have hBridge11 : q11EdgeS005G008082P03AtanPositive.lo = N3.frac (74855912009389165444866573586664460870029814670081466298346570019810860353793663321583447072134866962370294283688974951314484076443340002624980441789829178036441259131918519) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85b489ded2f6f6bf
  have hBridge12 : q11EdgeS005G008082P03AtanPositive.hi = N3.frac (14971182401912675151844048596619449716896660757592409958518894328427851201509846846302546820951124298100015002276716519912627926883518725723785332981458738188411182415585653) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2841b6121fda38d
  have hInt13 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt14 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt15 : (74855912009389165444866573586664460870029814670081466298346570019810860353793663321583447072134866962370294283688974951314484076443340002624980441789829178036441259131918519 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (74855912009389165444866573586664460870029814670081466298346570019810860353793663321583447072134866962370294283688974951314484076443340002624980441789829178036441259131918519 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G008082P03AtanShifted.lo = q11EdgeS005G008082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt18 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt19 : (14971182401912675151844048596619449716896660757592409958518894328427851201509846846302546820951124298100015002276716519912627926883518725723785332981458738188411182415585653 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (14971182401912675151844048596619449716896660757592409958518894328427851201509846846302546820951124298100015002276716519912627926883518725723785332981458738188411182415585653 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G008082P03AtanShifted.hi = q11EdgeS005G008082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G008082P03AtanValue_exact : atanI q11EdgeS005G008082P03AtanArgument = q11EdgeS005G008082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G008082P03AtanArgument q11EdgeS005G008082P03AtanMagnitude q11EdgeS005G008082P03AtanPositive q11EdgeS005G008082P03AtanValue
    q11EdgeS005G008082P03AtanMagnitude_exact q11EdgeS005G008082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P03AtanArgument = N3.frac (302248132807593728079) (733408205393750000000) := by simp only [q11EdgeS005G008082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (733408205393750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 733408205393750000000 ≤ (302248132807593728079 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G008082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P03AtanPositive.lo = N3.frac (74855912009389165444866573586664460870029814670081466298346570019810860353793663321583447072134866962370294283688974951314484076443340002624980441789829178036441259131918519) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85b489ded2f6f6bf
  have hBridge10 : q11EdgeS005G008082P03AtanPositive.hi = N3.frac (14971182401912675151844048596619449716896660757592409958518894328427851201509846846302546820951124298100015002276716519912627926883518725723785332981458738188411182415585653) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2841b6121fda38d
  have hInt11 : 0 < ((55789947509765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt12 : (429805763075 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) ≤ (74855912009389165444866573586664460870029814670081466298346570019810860353793663321583447072134866962370294283688974951314484076443340002624980441789829178036441259131918519 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 44154751559044716761849597722169331203255766125400996382109100463735459867890473467684000768200009845319627780636951748353641322651298233249090752992436274342755543489183744 rfl
  have hInt13 : (74855912009389165444866573586664460870029814670081466298346570019810860353793663321583447072134866962370294283688974951314484076443340002624980441789829178036441259131918519 : Int) * 1099511627776 < ((429805763075 : Int)+1) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 147338599002879582633921999542245219201417793568118293802663444569888367221782987992987299632865383348007243240825312405685568185282997260370628110986059725657244456510816255 rfl
  have hBridge14 : (rdn q11EdgeS005G008082P03AtanPositive.lo) = N3.frac (429805763075) 1099511627776 := root129_rdn_cert (429805763075 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt16 : ((429805763077 : Int)-1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) < (14971182401912675151844048596619449716896660757592409958518894328427851201509846846302546820951124298100015002276716519912627926883518725723785332981458738188411182415585653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8841533461498422559289573630793056608432982275413990367188409583492618316552175659797464574486521108288923180542639149227114645998224088264011945556253356961449042381897727 rfl
  have hInt17 : (14971182401912675151844048596619449716896660757592409958518894328427851201509846846302546820951124298100015002276716519912627926883518725723785332981458738188411182415585653 : Int) * 1099511627776 ≤ (429805763077 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29457136650886437319864745822089853472501729663289867669766099423232147101382516632336795505726557530376451023749813681580727255588635010459931827239445843038550957618102272 rfl
  have hBridge18 : (rup q11EdgeS005G008082P03AtanPositive.hi) = N3.frac (429805763077) 1099511627776 := root129_rup_cert (429805763077 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G008082P03AtanValue.lo = N3.frac (429805763075) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G008082P03AtanValue.hi = N3.frac (429805763077) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (429805763075 : Int) * 1099511627776 = (429805763075 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G008082P03AtanPositive.lo) = q11EdgeS005G008082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (429805763077 : Int) * 1099511627776 = (429805763077 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G008082P03AtanPositive.hi) = q11EdgeS005G008082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G008082P03 : EV := ⟨⟨((21015761313 : Rat) / 274877906944), ((21015761315 : Rat) / 274877906944)⟩, ⟨((58696381637 : Rat) / 274877906944), ((469571053115 : Rat) / 2199023255552)⟩, ⟨((429805763075 : Rat) / 1099511627776), ((429805763077 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G008082P03AtU_exact : edge q11EdgeS005G008082P03U q11EdgeS005G008082Y = q11EdgeS005G008082P03 := by
  refine q11Edge082_exact q11EdgeS005G008082P03U q11EdgeS005G008082Y q11EdgeS005G008082P03LogArgument q11EdgeS005G008082P03AtanArgument q11EdgeS005G008082P03LogValue q11EdgeS005G008082P03AtanValue q11EdgeS005G008082P03
    q11EdgeS005G008082P03LogArgument_exact q11EdgeS005G008082P03AtanArgument_exact q11EdgeS005G008082P03LogValue_exact q11EdgeS005G008082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P03U = N3.frac (302248132807593728079) (640724157884941011250) := by simp only [q11EdgeS005G008082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (640724157884941011250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 640724157884941011250 ≤ (302248132807593728079 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G008082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (512579326307952809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 512579326307952809 ≤ (586726564315000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G008082P03LogValue.lo = N3.frac (58696381637) (137438953472) := by simp only [q11EdgeS005G008082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G008082P03LogValue.hi = N3.frac (469571053115) (1099511627776) := by simp only [q11EdgeS005G008082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (58696381637 : Int) * (274877906944 : Int) = (58696381637 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P03LogValue.lo) = N3.frac (58696381637) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (469571053115 : Int) * (2199023255552 : Int) = (469571053115 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P03LogValue.hi) = N3.frac (469571053115) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G008082P03AtanValue.lo = N3.frac (429805763075) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G008082P03AtanValue.hi = N3.frac (429805763077) (1099511627776) := by simp only [q11EdgeS005G008082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((58696381637 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-216181525307 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P03LogValue.lo) - (1 : Rat)) = N3.frac (-216181525307) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (640724157884941011250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (176120915447869579149306757120000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (302248132807593728079 : Int) * (-216181525307 : Int) * (176120915447869579149306757120000 : Int) = (-65340462371538320488484814995253 : Int) * 640724157884941011250 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P03LogValue.lo) - (1 : Rat))) = N3.frac (-65340462371538320488484814995253) (176120915447869579149306757120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (586726564315000000 : Int) * (429805763075 : Int) * (8806045772393478957465337856 : Int) = (3940288417059088119822265625 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G008082Y * q11EdgeS005G008082P03AtanValue.lo) = N3.frac (3940288417059088119822265625) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (176120915447869579149306757120000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (176120915447869579149306757120000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-65340462371538320488484814995253 : Int) * 8806045772393478957465337856 + (3940288417059088119822265625 : Int) * 176120915447869579149306757120000) * (176120915447869579149306757120000 : Int) = (13465305969643441907960497504747 : Int) * 176120915447869579149306757120000 * 8806045772393478957465337856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P03AtanValue.lo)) = N3.frac (13465305969643441907960497504747) (176120915447869579149306757120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((469571053115 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1729452202437 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1729452202437) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (640724157884941011250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1408967323582956633194454056960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (302248132807593728079 : Int) * (-1729452202437 : Int) * (1408967323582956633194454056960000 : Int) = (-522723698966563849384534239128523 : Int) * 640724157884941011250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P03LogValue.hi) - (1 : Rat))) = N3.frac (-522723698966563849384534239128523) (1408967323582956633194454056960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (586726564315000000 : Int) * (429805763077 : Int) * (8806045772393478957465337856 : Int) = (3940288417077423324957109375 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G008082Y * q11EdgeS005G008082P03AtanValue.hi) = N3.frac (3940288417077423324957109375) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1408967323582956633194454056960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1408967323582956633194454056960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-522723698966563849384534239128523 : Int) * 8806045772393478957465337856 + (3940288417077423324957109375 : Int) * 1408967323582956633194454056960000) * (1408967323582956633194454056960000 : Int) = (107722447765823882608603260871477 : Int) * 1408967323582956633194454056960000 * 8806045772393478957465337856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P03AtanValue.hi)) = N3.frac (107722447765823882608603260871477) (1408967323582956633194454056960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (176120915447869579149306757120000 : Nat) := by decide +kernel
  have hInt79 : (84063045252 : Int) * 176120915447869579149306757120000 ≤ (13465305969643441907960497504747 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (13465305969643441907960497504747 : Int) * 1099511627776 < ((84063045252 : Int)+1) * 176120915447869579149306757120000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P03AtanValue.lo))) = N3.frac (84063045252) 1099511627776 := root129_rdn_cert (84063045252 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1408967323582956633194454056960000 : Nat) := by decide +kernel
  have hInt83 : ((84063045260 : Int)-1) * 1408967323582956633194454056960000 < (107722447765823882608603260871477 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (107722447765823882608603260871477 : Int) * 1099511627776 ≤ (84063045260 : Int) * 1408967323582956633194454056960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P03AtanValue.hi))) = N3.frac (84063045260) 1099511627776 := root129_rup_cert (84063045260 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G008082P03.g.lo = N3.frac (21015761313) (274877906944) := by simp only [q11EdgeS005G008082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (84063045252 : Int) * 274877906944 = (21015761313 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P03AtanValue.lo))) = q11EdgeS005G008082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G008082P03.g.hi = N3.frac (21015761315) (274877906944) := by simp only [q11EdgeS005G008082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (84063045260 : Int) * 274877906944 = (21015761315 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P03AtanValue.hi))) = q11EdgeS005G008082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G008082P03.l.lo = N3.frac (58696381637) (274877906944) := by simp only [q11EdgeS005G008082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (58696381637 : Int) * 274877906944 = (58696381637 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P03LogValue.lo) = q11EdgeS005G008082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G008082P03.l.hi = N3.frac (469571053115) (2199023255552) := by simp only [q11EdgeS005G008082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (469571053115 : Int) * 2199023255552 = (469571053115 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P03LogValue.hi) = q11EdgeS005G008082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G008082P03.a.lo = N3.frac (429805763075) (1099511627776) := by simp only [q11EdgeS005G008082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (429805763075 : Int) * 1099511627776 = (429805763075 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G008082P03AtanValue.lo = q11EdgeS005G008082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G008082P03.a.hi = N3.frac (429805763077) (1099511627776) := by simp only [q11EdgeS005G008082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (429805763077 : Int) * 1099511627776 = (429805763077 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G008082P03AtanValue.hi = q11EdgeS005G008082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G008082P03_exact : edge (q11EdgeS005G008082X - pinnedEdge 3) q11EdgeS005G008082Y = q11EdgeS005G008082P03 := by
  rw [q11EdgeS005G008082P03U_exact]
  exact q11EdgeS005G008082P03AtU_exact

end Li2Lean.P0.Q11Data
end
