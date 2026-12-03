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

def q11EdgeS005G036082P03U : Rat := ((-128440775280438520304049 : Rat) / 169809759133692621651250)
def q11EdgeS005G036082P03LogArgument : Rat := ((17601963045731353700557992222524503227405794401 : Rat) / 28835354297042704743227606181484280276626562500)
def q11EdgeS005G036082P03AtanArgument : Rat := ((-128440775280438520304049 : Rat) / 33240491739612500000000)
theorem q11EdgeS005G036082P03U_exact : q11EdgeS005G036082X - pinnedEdge 3 = q11EdgeS005G036082P03U := by
  have hBridge1 : q11EdgeS005G036082X = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (169809759133692621651250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-89238703287522527088071 : Int) * 32 - (20 : Int) * 679239036534770486605000) * (169809759133692621651250 : Int) = (-128440775280438520304049 : Int) * 679239036534770486605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082X - pinnedEdge 3) = N3.frac (-128440775280438520304049) (169809759133692621651250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G036082P03U = N3.frac (-128440775280438520304049) (169809759133692621651250) := by simp only [q11EdgeS005G036082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (169809759133692621651250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (169809759133692621651250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-128440775280438520304049 : Int) * 169809759133692621651250 = (-128440775280438520304049 : Int) * 169809759133692621651250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G036082X - pinnedEdge 3) = q11EdgeS005G036082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G036082P03LogArgument_exact : q11EdgeS005G036082P03U ^ 2 + q11EdgeS005G036082Y ^ 2 = q11EdgeS005G036082P03LogArgument := by
  have hBridge1 : q11EdgeS005G036082P03U = N3.frac (-128440775280438520304049) (169809759133692621651250) := by simp only [q11EdgeS005G036082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (169809759133692621651250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (169809759133692621651250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28835354297042704743227606181484280276626562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128440775280438520304049 : Int) * (-128440775280438520304049 : Int) * (28835354297042704743227606181484280276626562500 : Int) = (16497032754640106854056342066274503227405794401 : Int) * 169809759133692621651250 * 169809759133692621651250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P03U * q11EdgeS005G036082P03U) = N3.frac (16497032754640106854056342066274503227405794401) (28835354297042704743227606181484280276626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P03U ^ 2) = (q11EdgeS005G036082P03U * q11EdgeS005G036082P03U) := pow_two q11EdgeS005G036082P03U
  have hBridge8 : (q11EdgeS005G036082P03U ^ 2) = N3.frac (16497032754640106854056342066274503227405794401) (28835354297042704743227606181484280276626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18454626750107331035665667956149939377041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26592393391690000000 : Int) * (26592393391690000000 : Int) * (18454626750107331035665667956149939377041 : Int) = (707155386298397981761056100000000000000 : Int) * 135847807306954097321 * 135847807306954097321 := by decide +kernel
  have hBridge14 : (q11EdgeS005G036082Y * q11EdgeS005G036082Y) = N3.frac (707155386298397981761056100000000000000) (18454626750107331035665667956149939377041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G036082Y ^ 2) = (q11EdgeS005G036082Y * q11EdgeS005G036082Y) := pow_two q11EdgeS005G036082Y
  have hBridge16 : (q11EdgeS005G036082Y ^ 2) = N3.frac (707155386298397981761056100000000000000) (18454626750107331035665667956149939377041) := hBridge15.trans hBridge14
  have hInt17 : (28835354297042704743227606181484280276626562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18454626750107331035665667956149939377041 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28835354297042704743227606181484280276626562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((16497032754640106854056342066274503227405794401 : Int) * 18454626750107331035665667956149939377041 + (707155386298397981761056100000000000000 : Int) * 28835354297042704743227606181484280276626562500) * (28835354297042704743227606181484280276626562500 : Int) = (17601963045731353700557992222524503227405794401 : Int) * 28835354297042704743227606181484280276626562500 * 18454626750107331035665667956149939377041 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G036082P03U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = N3.frac (17601963045731353700557992222524503227405794401) (28835354297042704743227606181484280276626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082P03LogArgument = N3.frac (17601963045731353700557992222524503227405794401) (28835354297042704743227606181484280276626562500) := by simp only [q11EdgeS005G036082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28835354297042704743227606181484280276626562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28835354297042704743227606181484280276626562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17601963045731353700557992222524503227405794401 : Int) * 28835354297042704743227606181484280276626562500 = (17601963045731353700557992222524503227405794401 : Int) * 28835354297042704743227606181484280276626562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G036082P03U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = q11EdgeS005G036082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G036082P03AtanArgument_exact : q11EdgeS005G036082P03U / q11EdgeS005G036082Y = q11EdgeS005G036082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G036082P03U = N3.frac (-128440775280438520304049) (169809759133692621651250) := by simp only [q11EdgeS005G036082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (169809759133692621651250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33240491739612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (26592393391690000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128440775280438520304049 : Int) * 135847807306954097321 * (33240491739612500000000 : Int) = (-128440775280438520304049 : Int) * 169809759133692621651250 * (26592393391690000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P03U / q11EdgeS005G036082Y) = N3.frac (-128440775280438520304049) (33240491739612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G036082P03AtanArgument = N3.frac (-128440775280438520304049) (33240491739612500000000) := by simp only [q11EdgeS005G036082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33240491739612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33240491739612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-128440775280438520304049 : Int) * 33240491739612500000000 = (-128440775280438520304049 : Int) * 33240491739612500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082P03U / q11EdgeS005G036082Y) = q11EdgeS005G036082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G036082P03LogK : Int := -1
def q11EdgeS005G036082P03LogDown : Rat := ((1342349592177 : Rat) / 1099511627776)
def q11EdgeS005G036082P03LogUp : Rat := ((671174796089 : Rat) / 549755813888)
def q11EdgeS005G036082P03LogY : Rat := ((242837964401 : Rat) / 2441861219953)
theorem q11EdgeS005G036082P03LogK_exact : logRed q11EdgeS005G036082P03LogArgument = q11EdgeS005G036082P03LogK := by
  have hBridge1 : q11EdgeS005G036082P03LogArgument = N3.frac (17601963045731353700557992222524503227405794401) (28835354297042704743227606181484280276626562500) := by simp only [q11EdgeS005G036082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28835354297042704743227606181484280276626562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-3724044954465956409097511916426061566021559399 : Int) * 17601963045731353700557992222524503227405794401 + (2273268467378422069118004916379079895678331618 : Int) * 28835354297042704743227606181484280276626562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G036082P03LogArgument.num = (17601963045731353700557992222524503227405794401 : Int) ∧ q11EdgeS005G036082P03LogArgument.den = (28835354297042704743227606181484280276626562500 : Nat) := N3.canonical hInt2 (-3724044954465956409097511916426061566021559399) (2273268467378422069118004916379079895678331618) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 153 ≤ 17601963045731353700557992222524503227405794401 := by decide +kernel
  have hInt6 : (17601963045731353700557992222524503227405794401 : Nat) < 2 ^ (153 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 17601963045731353700557992222524503227405794401 = 153 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 154 ≤ 28835354297042704743227606181484280276626562500 := by decide +kernel
  have hInt9 : (28835354297042704743227606181484280276626562500 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 28835354297042704743227606181484280276626562500 = 154 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (28835354297042704743227606181484280276626562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14417677148521352371613803090742140138313281250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17601963045731353700557992222524503227405794401 : Int) * 2 * (14417677148521352371613803090742140138313281250 : Int) = (17601963045731353700557992222524503227405794401 : Int) * 28835354297042704743227606181484280276626562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G036082P03LogArgument / pow2z (-1 : Int)) = N3.frac (17601963045731353700557992222524503227405794401) (14417677148521352371613803090742140138313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (14417677148521352371613803090742140138313281250 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (17601963045731353700557992222524503227405794401 : Int) * 3 ≤ (4 : Int) * 14417677148521352371613803090742140138313281250 := by decide +kernel
  have hBridge43 : (q11EdgeS005G036082P03LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (14417677148521352371613803090742140138313281250 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 14417677148521352371613803090742140138313281250 ≤ (17601963045731353700557992222524503227405794401 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G036082P03LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (153 : Int) - 154 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G036082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G036082P03LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 17601963045731353700557992222524503227405794401 : Int) - (Nat.log2 28835354297042704743227606181484280276626562500 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G036082P03LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G036082P03LogDown_exact : rdn (q11EdgeS005G036082P03LogArgument / pow2z q11EdgeS005G036082P03LogK) = q11EdgeS005G036082P03LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G036082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G036082P03LogK]
  have hBridge9 : pow2z q11EdgeS005G036082P03LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G036082P03LogArgument = N3.frac (17601963045731353700557992222524503227405794401) (28835354297042704743227606181484280276626562500) := by simp only [q11EdgeS005G036082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (28835354297042704743227606181484280276626562500 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14417677148521352371613803090742140138313281250 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (17601963045731353700557992222524503227405794401 : Int) * 2 * (14417677148521352371613803090742140138313281250 : Int) = (17601963045731353700557992222524503227405794401 : Int) * 28835354297042704743227606181484280276626562500 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082P03LogArgument / pow2z q11EdgeS005G036082P03LogK) = N3.frac (17601963045731353700557992222524503227405794401) (14417677148521352371613803090742140138313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (14417677148521352371613803090742140138313281250 : Nat) := by decide +kernel
  have hInt18 : (1342349592177 : Int) * 14417677148521352371613803090742140138313281250 ≤ (17601963045731353700557992222524503227405794401 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (17601963045731353700557992222524503227405794401 : Int) * 1099511627776 < ((1342349592177 : Int)+1) * 14417677148521352371613803090742140138313281250 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G036082P03LogArgument / pow2z q11EdgeS005G036082P03LogK)) = N3.frac (1342349592177) 1099511627776 := root129_rdn_cert (1342349592177 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G036082P03LogDown = N3.frac (1342349592177) (1099511627776) := by simp only [q11EdgeS005G036082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1342349592177 : Int) * 1099511627776 = (1342349592177 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G036082P03LogArgument / pow2z q11EdgeS005G036082P03LogK)) = q11EdgeS005G036082P03LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G036082P03LogUp_exact : rup (q11EdgeS005G036082P03LogArgument / pow2z q11EdgeS005G036082P03LogK) = q11EdgeS005G036082P03LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G036082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G036082P03LogK]
  have hBridge16 : pow2z q11EdgeS005G036082P03LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G036082P03LogArgument = N3.frac (17601963045731353700557992222524503227405794401) (28835354297042704743227606181484280276626562500) := by simp only [q11EdgeS005G036082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (28835354297042704743227606181484280276626562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14417677148521352371613803090742140138313281250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17601963045731353700557992222524503227405794401 : Int) * 2 * (14417677148521352371613803090742140138313281250 : Int) = (17601963045731353700557992222524503227405794401 : Int) * 28835354297042704743227606181484280276626562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G036082P03LogArgument / pow2z q11EdgeS005G036082P03LogK) = N3.frac (17601963045731353700557992222524503227405794401) (14417677148521352371613803090742140138313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (14417677148521352371613803090742140138313281250 : Nat) := by decide +kernel
  have hInt25 : ((1342349592178 : Int)-1) * 14417677148521352371613803090742140138313281250 < (17601963045731353700557992222524503227405794401 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (17601963045731353700557992222524503227405794401 : Int) * 1099511627776 ≤ (1342349592178 : Int) * 14417677148521352371613803090742140138313281250 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G036082P03LogArgument / pow2z q11EdgeS005G036082P03LogK)) = N3.frac (1342349592178) 1099511627776 := root129_rup_cert (1342349592178 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G036082P03LogUp = N3.frac (671174796089) (549755813888) := by simp only [q11EdgeS005G036082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1342349592178 : Int) * 549755813888 = (671174796089 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G036082P03LogArgument / pow2z q11EdgeS005G036082P03LogK)) = q11EdgeS005G036082P03LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G036082P03LogY_exact : logCoordinate q11EdgeS005G036082P03LogDown = q11EdgeS005G036082P03LogY := by
  have hBridge1 : q11EdgeS005G036082P03LogDown = N3.frac (1342349592177) (1099511627776) := by simp only [q11EdgeS005G036082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1342349592177 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (242837964401 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082P03LogDown - (1 : Rat)) = N3.frac (242837964401) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1342349592177 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2441861219953 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082P03LogDown + (1 : Rat)) = N3.frac (2441861219953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (242837964401 : Int) * 1099511627776 * (2441861219953 : Int) = (242837964401 : Int) * 1099511627776 * (2441861219953 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G036082P03LogDown - (1 : Rat)) / (q11EdgeS005G036082P03LogDown + (1 : Rat))) = N3.frac (242837964401) (2441861219953) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G036082P03LogDown = ((q11EdgeS005G036082P03LogDown - (1 : Rat)) / (q11EdgeS005G036082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G036082P03LogDown = N3.frac (242837964401) (2441861219953) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G036082P03LogY = N3.frac (242837964401) (2441861219953) := by simp only [q11EdgeS005G036082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (242837964401 : Int) * 2441861219953 = (242837964401 : Int) * 2441861219953 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G036082P03LogDown = q11EdgeS005G036082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G036082P03LogH0 : Rat := ((26202992766542504265533354219188637839575838220570006457896342720157019012096475707279826899127854561433554358853423597895736812 : Rat) / 26116382242072510928429124518308424983343501538739752183297013010561147110774175092531869197630634578799859933962441514760119785)
def q11EdgeS005G036082P03LogH1 : Rat := ((1468714900846326181858143205837831496387340782521982138219400310783169211385577457134403145935960099427 : Rat) / 4379969243623402719556626158740172220568103865408889479292004433311719179645214759063754409604763801865)
def q11EdgeS005G036082P03LogH2 : Rat := ((147958487266430133459031920619974477767163850182017679155151059388691871531872 : Rat) / 734563095197084712384463242580448833326326216898420473627085730900365634514985)
def q11EdgeS005G036082P03LogH3 : Rat := ((3547102984853036822156020945498011010935388576105775 : Rat) / 24638663461442132716408080660347095795196713247298933)
def q11EdgeS005G036082P03LogH4 : Rat := ((66120280885203679988143508 : Rat) / 590305935533524991086898691)
def q11EdgeS005G036082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082P03LogP1 : Rat := ((58970276954421343288801 : Rat) / 5962686217510353445322209)
def q11EdgeS005G036082P03LogP2 : Rat := ((3477493564081156978982785883351325642892017601 : Rat) / 35553626928487925997702858095738954971423828639681)
def q11EdgeS005G036082P03LogP3 : Rat := ((205068758581083592158439106464906971484040822944911915718915718186401 : Rat) / 211995121268999916994073085881803415101392847589731738420515362453207975329)
def q11EdgeS005G036082P03LogP4 : Rat := ((12092961488225867840179228807526191697643883404361132039103717646654142843488945084493795201 : Rat) / 1264060387770101794965837275249688952544907320464325968049640529094291249536858516324315846927781761)
def q11EdgeS005G036082P03LogP5 : Rat := ((713125288159830724807163854372458178934006200650092383015403891073863286661607123849363303828712796252267490844001 : Rat) / 7537195452257578911523556859540670990863925408005700485800003754851701907871334803039500489936691076132715709657270278430049)
def q11EdgeS005G036082P03LogP6 : Rat := ((42053195745986745413877434638531680676447417094196128181024649733679156114076060096950985184886503429665060030308801591298741536581332801 : Rat) / 44941931441857980976657915591530823553579117242786399661603900971956804090187646782118259631423175543914374160719879317617459422920477097811472658241)
theorem q11EdgeS005G036082P03LogH6_exact : hsum (q11EdgeS005G036082P03LogY ^ 2) 6 0 = q11EdgeS005G036082P03LogH6 := by
  have hBridge1 : q11EdgeS005G036082P03LogY = N3.frac (242837964401) (2441861219953) := by simp only [q11EdgeS005G036082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (242837964401 : Int) * (242837964401 : Int) * (5962686217510353445322209 : Int) = (58970276954421343288801 : Int) * 2441861219953 * 2441861219953 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) = N3.frac (58970276954421343288801) (5962686217510353445322209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P03LogY ^ 2) = (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) := pow_two q11EdgeS005G036082P03LogY
  have hBridge8 : (q11EdgeS005G036082P03LogY ^ 2) = N3.frac (58970276954421343288801) (5962686217510353445322209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G036082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G036082P03LogH5_exact : hsum (q11EdgeS005G036082P03LogY ^ 2) 5 1 = q11EdgeS005G036082P03LogH5 := by
  have hBridge1 : q11EdgeS005G036082P03LogY = N3.frac (242837964401) (2441861219953) := by simp only [q11EdgeS005G036082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (242837964401 : Int) * (242837964401 : Int) * (5962686217510353445322209 : Int) = (58970276954421343288801 : Int) * 2441861219953 * 2441861219953 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) = N3.frac (58970276954421343288801) (5962686217510353445322209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P03LogY ^ 2) = (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) := pow_two q11EdgeS005G036082P03LogY
  have hBridge8 : (q11EdgeS005G036082P03LogY ^ 2) = N3.frac (58970276954421343288801) (5962686217510353445322209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58970276954421343288801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5962686217510353445322209 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P03LogY ^ 2) * q11EdgeS005G036082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082P03LogY ^ 2) * q11EdgeS005G036082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082P03LogY ^ 2) * q11EdgeS005G036082P03LogH6)) = q11EdgeS005G036082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P03LogY ^ 2) 5 0 q11EdgeS005G036082P03LogH6 q11EdgeS005G036082P03LogH5 q11EdgeS005G036082P03LogH6_exact hBridge32
theorem q11EdgeS005G036082P03LogH4_exact : hsum (q11EdgeS005G036082P03LogY ^ 2) 4 2 = q11EdgeS005G036082P03LogH4 := by
  have hBridge1 : q11EdgeS005G036082P03LogY = N3.frac (242837964401) (2441861219953) := by simp only [q11EdgeS005G036082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (242837964401 : Int) * (242837964401 : Int) * (5962686217510353445322209 : Int) = (58970276954421343288801 : Int) * 2441861219953 * 2441861219953 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) = N3.frac (58970276954421343288801) (5962686217510353445322209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P03LogY ^ 2) = (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) := pow_two q11EdgeS005G036082P03LogY
  have hBridge8 : (q11EdgeS005G036082P03LogY ^ 2) = N3.frac (58970276954421343288801) (5962686217510353445322209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P03LogH4 = N3.frac (66120280885203679988143508) (590305935533524991086898691) := by simp only [q11EdgeS005G036082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65589548392613887898544299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58970276954421343288801 : Int) * (1 : Int) * (65589548392613887898544299 : Int) = (58970276954421343288801 : Int) * 5962686217510353445322209 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P03LogY ^ 2) * q11EdgeS005G036082P03LogH5) = N3.frac (58970276954421343288801) (65589548392613887898544299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65589548392613887898544299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (590305935533524991086898691 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 65589548392613887898544299 + (58970276954421343288801 : Int) * 9) * (590305935533524991086898691 : Int) = (66120280885203679988143508 : Int) * 9 * 65589548392613887898544299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082P03LogY ^ 2) * q11EdgeS005G036082P03LogH5)) = N3.frac (66120280885203679988143508) (590305935533524991086898691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (590305935533524991086898691 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (590305935533524991086898691 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (66120280885203679988143508 : Int) * 590305935533524991086898691 = (66120280885203679988143508 : Int) * 590305935533524991086898691 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082P03LogY ^ 2) * q11EdgeS005G036082P03LogH5)) = q11EdgeS005G036082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P03LogY ^ 2) 4 1 q11EdgeS005G036082P03LogH5 q11EdgeS005G036082P03LogH4 q11EdgeS005G036082P03LogH5_exact hBridge32
theorem q11EdgeS005G036082P03LogH3_exact : hsum (q11EdgeS005G036082P03LogY ^ 2) 3 3 = q11EdgeS005G036082P03LogH3 := by
  have hBridge1 : q11EdgeS005G036082P03LogY = N3.frac (242837964401) (2441861219953) := by simp only [q11EdgeS005G036082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (242837964401 : Int) * (242837964401 : Int) * (5962686217510353445322209 : Int) = (58970276954421343288801 : Int) * 2441861219953 * 2441861219953 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) = N3.frac (58970276954421343288801) (5962686217510353445322209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P03LogY ^ 2) = (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) := pow_two q11EdgeS005G036082P03LogY
  have hBridge8 : (q11EdgeS005G036082P03LogY ^ 2) = N3.frac (58970276954421343288801) (5962686217510353445322209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P03LogH3 = N3.frac (3547102984853036822156020945498011010935388576105775) (24638663461442132716408080660347095795196713247298933) := by simp only [q11EdgeS005G036082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P03LogH4 = N3.frac (66120280885203679988143508) (590305935533524991086898691) := by simp only [q11EdgeS005G036082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (590305935533524991086898691 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3519809065920304673772582951478156542170959035328419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58970276954421343288801 : Int) * (66120280885203679988143508 : Int) * (3519809065920304673772582951478156542170959035328419 : Int) = (3899131276104592626205427717122066966347077253908 : Int) * 5962686217510353445322209 * 590305935533524991086898691 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P03LogY ^ 2) * q11EdgeS005G036082P03LogH4) = N3.frac (3899131276104592626205427717122066966347077253908) (3519809065920304673772582951478156542170959035328419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3519809065920304673772582951478156542170959035328419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (24638663461442132716408080660347095795196713247298933 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3519809065920304673772582951478156542170959035328419 + (3899131276104592626205427717122066966347077253908 : Int) * 7) * (24638663461442132716408080660347095795196713247298933 : Int) = (3547102984853036822156020945498011010935388576105775 : Int) * 7 * 3519809065920304673772582951478156542170959035328419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082P03LogY ^ 2) * q11EdgeS005G036082P03LogH4)) = N3.frac (3547102984853036822156020945498011010935388576105775) (24638663461442132716408080660347095795196713247298933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24638663461442132716408080660347095795196713247298933 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24638663461442132716408080660347095795196713247298933 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3547102984853036822156020945498011010935388576105775 : Int) * 24638663461442132716408080660347095795196713247298933 = (3547102984853036822156020945498011010935388576105775 : Int) * 24638663461442132716408080660347095795196713247298933 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082P03LogY ^ 2) * q11EdgeS005G036082P03LogH4)) = q11EdgeS005G036082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P03LogY ^ 2) 3 2 q11EdgeS005G036082P03LogH4 q11EdgeS005G036082P03LogH3 q11EdgeS005G036082P03LogH4_exact hBridge32
theorem q11EdgeS005G036082P03LogH2_exact : hsum (q11EdgeS005G036082P03LogY ^ 2) 2 4 = q11EdgeS005G036082P03LogH2 := by
  have hBridge1 : q11EdgeS005G036082P03LogY = N3.frac (242837964401) (2441861219953) := by simp only [q11EdgeS005G036082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (242837964401 : Int) * (242837964401 : Int) * (5962686217510353445322209 : Int) = (58970276954421343288801 : Int) * 2441861219953 * 2441861219953 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) = N3.frac (58970276954421343288801) (5962686217510353445322209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P03LogY ^ 2) = (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) := pow_two q11EdgeS005G036082P03LogY
  have hBridge8 : (q11EdgeS005G036082P03LogY ^ 2) = N3.frac (58970276954421343288801) (5962686217510353445322209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P03LogH2 = N3.frac (147958487266430133459031920619974477767163850182017679155151059388691871531872) (734563095197084712384463242580448833326326216898420473627085730900365634514985) := by simp only [q11EdgeS005G036082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P03LogH3 = N3.frac (3547102984853036822156020945498011010935388576105775) (24638663461442132716408080660347095795196713247298933) := by simp only [q11EdgeS005G036082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (24638663461442132716408080660347095795196713247298933 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (146912619039416942476892648516089766665265243379684094725417146180073126902997 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58970276954421343288801 : Int) * (3547102984853036822156020945498011010935388576105775 : Int) * (146912619039416942476892648516089766665265243379684094725417146180073126902997 : Int) = (209173645402638196427854420776942220379721360466716885946782641723748925775 : Int) * 5962686217510353445322209 * 24638663461442132716408080660347095795196713247298933 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P03LogY ^ 2) * q11EdgeS005G036082P03LogH3) = N3.frac (209173645402638196427854420776942220379721360466716885946782641723748925775) (146912619039416942476892648516089766665265243379684094725417146180073126902997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (146912619039416942476892648516089766665265243379684094725417146180073126902997 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (734563095197084712384463242580448833326326216898420473627085730900365634514985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 146912619039416942476892648516089766665265243379684094725417146180073126902997 + (209173645402638196427854420776942220379721360466716885946782641723748925775 : Int) * 5) * (734563095197084712384463242580448833326326216898420473627085730900365634514985 : Int) = (147958487266430133459031920619974477767163850182017679155151059388691871531872 : Int) * 5 * 146912619039416942476892648516089766665265243379684094725417146180073126902997 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082P03LogY ^ 2) * q11EdgeS005G036082P03LogH3)) = N3.frac (147958487266430133459031920619974477767163850182017679155151059388691871531872) (734563095197084712384463242580448833326326216898420473627085730900365634514985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (734563095197084712384463242580448833326326216898420473627085730900365634514985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (734563095197084712384463242580448833326326216898420473627085730900365634514985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (147958487266430133459031920619974477767163850182017679155151059388691871531872 : Int) * 734563095197084712384463242580448833326326216898420473627085730900365634514985 = (147958487266430133459031920619974477767163850182017679155151059388691871531872 : Int) * 734563095197084712384463242580448833326326216898420473627085730900365634514985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082P03LogY ^ 2) * q11EdgeS005G036082P03LogH3)) = q11EdgeS005G036082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P03LogY ^ 2) 2 3 q11EdgeS005G036082P03LogH3 q11EdgeS005G036082P03LogH2 q11EdgeS005G036082P03LogH3_exact hBridge32
theorem q11EdgeS005G036082P03LogH1_exact : hsum (q11EdgeS005G036082P03LogY ^ 2) 1 5 = q11EdgeS005G036082P03LogH1 := by
  have hBridge1 : q11EdgeS005G036082P03LogY = N3.frac (242837964401) (2441861219953) := by simp only [q11EdgeS005G036082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (242837964401 : Int) * (242837964401 : Int) * (5962686217510353445322209 : Int) = (58970276954421343288801 : Int) * 2441861219953 * 2441861219953 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) = N3.frac (58970276954421343288801) (5962686217510353445322209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P03LogY ^ 2) = (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) := pow_two q11EdgeS005G036082P03LogY
  have hBridge8 : (q11EdgeS005G036082P03LogY ^ 2) = N3.frac (58970276954421343288801) (5962686217510353445322209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P03LogH1 = N3.frac (1468714900846326181858143205837831496387340782521982138219400310783169211385577457134403145935960099427) (4379969243623402719556626158740172220568103865408889479292004433311719179645214759063754409604763801865) := by simp only [q11EdgeS005G036082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P03LogH2 = N3.frac (147958487266430133459031920619974477767163850182017679155151059388691871531872) (734563095197084712384463242580448833326326216898420473627085730900365634514985) := by simp only [q11EdgeS005G036082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (734563095197084712384463242580448833326326216898420473627085730900365634514985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4379969243623402719556626158740172220568103865408889479292004433311719179645214759063754409604763801865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58970276954421343288801 : Int) * (147958487266430133459031920619974477767163850182017679155151059388691871531872 : Int) * (4379969243623402719556626158740172220568103865408889479292004433311719179645214759063754409604763801865 : Int) = (8725152971858608672601152924440756197972827385685645122065499679262818170505870779818342734372165472 : Int) * 5962686217510353445322209 * 734563095197084712384463242580448833326326216898420473627085730900365634514985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P03LogY ^ 2) * q11EdgeS005G036082P03LogH2) = N3.frac (8725152971858608672601152924440756197972827385685645122065499679262818170505870779818342734372165472) (4379969243623402719556626158740172220568103865408889479292004433311719179645214759063754409604763801865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4379969243623402719556626158740172220568103865408889479292004433311719179645214759063754409604763801865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4379969243623402719556626158740172220568103865408889479292004433311719179645214759063754409604763801865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4379969243623402719556626158740172220568103865408889479292004433311719179645214759063754409604763801865 + (8725152971858608672601152924440756197972827385685645122065499679262818170505870779818342734372165472 : Int) * 3) * (4379969243623402719556626158740172220568103865408889479292004433311719179645214759063754409604763801865 : Int) = (1468714900846326181858143205837831496387340782521982138219400310783169211385577457134403145935960099427 : Int) * 3 * 4379969243623402719556626158740172220568103865408889479292004433311719179645214759063754409604763801865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082P03LogY ^ 2) * q11EdgeS005G036082P03LogH2)) = N3.frac (1468714900846326181858143205837831496387340782521982138219400310783169211385577457134403145935960099427) (4379969243623402719556626158740172220568103865408889479292004433311719179645214759063754409604763801865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4379969243623402719556626158740172220568103865408889479292004433311719179645214759063754409604763801865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4379969243623402719556626158740172220568103865408889479292004433311719179645214759063754409604763801865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1468714900846326181858143205837831496387340782521982138219400310783169211385577457134403145935960099427 : Int) * 4379969243623402719556626158740172220568103865408889479292004433311719179645214759063754409604763801865 = (1468714900846326181858143205837831496387340782521982138219400310783169211385577457134403145935960099427 : Int) * 4379969243623402719556626158740172220568103865408889479292004433311719179645214759063754409604763801865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082P03LogY ^ 2) * q11EdgeS005G036082P03LogH2)) = q11EdgeS005G036082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P03LogY ^ 2) 1 4 q11EdgeS005G036082P03LogH2 q11EdgeS005G036082P03LogH1 q11EdgeS005G036082P03LogH2_exact hBridge32
theorem q11EdgeS005G036082P03LogH0_exact : hsum (q11EdgeS005G036082P03LogY ^ 2) 0 6 = q11EdgeS005G036082P03LogH0 := by
  have hBridge1 : q11EdgeS005G036082P03LogY = N3.frac (242837964401) (2441861219953) := by simp only [q11EdgeS005G036082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (242837964401 : Int) * (242837964401 : Int) * (5962686217510353445322209 : Int) = (58970276954421343288801 : Int) * 2441861219953 * 2441861219953 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) = N3.frac (58970276954421343288801) (5962686217510353445322209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P03LogY ^ 2) = (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) := pow_two q11EdgeS005G036082P03LogY
  have hBridge8 : (q11EdgeS005G036082P03LogY ^ 2) = N3.frac (58970276954421343288801) (5962686217510353445322209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P03LogH0 = N3.frac (26202992766542504265533354219188637839575838220570006457896342720157019012096475707279826899127854561433554358853423597895736812) (26116382242072510928429124518308424983343501538739752183297013010561147110774175092531869197630634578799859933962441514760119785) := by simp only [q11EdgeS005G036082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P03LogH1 = N3.frac (1468714900846326181858143205837831496387340782521982138219400310783169211385577457134403145935960099427) (4379969243623402719556626158740172220568103865408889479292004433311719179645214759063754409604763801865) := by simp only [q11EdgeS005G036082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4379969243623402719556626158740172220568103865408889479292004433311719179645214759063754409604763801865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (26116382242072510928429124518308424983343501538739752183297013010561147110774175092531869197630634578799859933962441514760119785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58970276954421343288801 : Int) * (1468714900846326181858143205837831496387340782521982138219400310783169211385577457134403145935960099427 : Int) * (26116382242072510928429124518308424983343501538739752183297013010561147110774175092531869197630634578799859933962441514760119785 : Int) = (86610524469993337104229700880212856232336681830254274599329709595871901322300614747957701497219982633694424890982083135617027 : Int) * 5962686217510353445322209 * 4379969243623402719556626158740172220568103865408889479292004433311719179645214759063754409604763801865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P03LogY ^ 2) * q11EdgeS005G036082P03LogH1) = N3.frac (86610524469993337104229700880212856232336681830254274599329709595871901322300614747957701497219982633694424890982083135617027) (26116382242072510928429124518308424983343501538739752183297013010561147110774175092531869197630634578799859933962441514760119785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26116382242072510928429124518308424983343501538739752183297013010561147110774175092531869197630634578799859933962441514760119785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (26116382242072510928429124518308424983343501538739752183297013010561147110774175092531869197630634578799859933962441514760119785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 26116382242072510928429124518308424983343501538739752183297013010561147110774175092531869197630634578799859933962441514760119785 + (86610524469993337104229700880212856232336681830254274599329709595871901322300614747957701497219982633694424890982083135617027 : Int) * 1) * (26116382242072510928429124518308424983343501538739752183297013010561147110774175092531869197630634578799859933962441514760119785 : Int) = (26202992766542504265533354219188637839575838220570006457896342720157019012096475707279826899127854561433554358853423597895736812 : Int) * 1 * 26116382242072510928429124518308424983343501538739752183297013010561147110774175092531869197630634578799859933962441514760119785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082P03LogY ^ 2) * q11EdgeS005G036082P03LogH1)) = N3.frac (26202992766542504265533354219188637839575838220570006457896342720157019012096475707279826899127854561433554358853423597895736812) (26116382242072510928429124518308424983343501538739752183297013010561147110774175092531869197630634578799859933962441514760119785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26116382242072510928429124518308424983343501538739752183297013010561147110774175092531869197630634578799859933962441514760119785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26116382242072510928429124518308424983343501538739752183297013010561147110774175092531869197630634578799859933962441514760119785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (26202992766542504265533354219188637839575838220570006457896342720157019012096475707279826899127854561433554358853423597895736812 : Int) * 26116382242072510928429124518308424983343501538739752183297013010561147110774175092531869197630634578799859933962441514760119785 = (26202992766542504265533354219188637839575838220570006457896342720157019012096475707279826899127854561433554358853423597895736812 : Int) * 26116382242072510928429124518308424983343501538739752183297013010561147110774175092531869197630634578799859933962441514760119785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082P03LogY ^ 2) * q11EdgeS005G036082P03LogH1)) = q11EdgeS005G036082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P03LogY ^ 2) 0 5 q11EdgeS005G036082P03LogH1 q11EdgeS005G036082P03LogH0 q11EdgeS005G036082P03LogH1_exact hBridge32
theorem q11EdgeS005G036082P03LogP0_exact : (q11EdgeS005G036082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G036082P03LogP0 := by
  have hBridge1 : q11EdgeS005G036082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G036082P03LogP1_exact : (q11EdgeS005G036082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G036082P03LogP1 := by
  have hBridge1 : q11EdgeS005G036082P03LogP1 = N3.frac (58970276954421343288801) (5962686217510353445322209) := by simp only [q11EdgeS005G036082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P03LogY = N3.frac (242837964401) (2441861219953) := by simp only [q11EdgeS005G036082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (242837964401 : Int) * (242837964401 : Int) * (5962686217510353445322209 : Int) = (58970276954421343288801 : Int) * 2441861219953 * 2441861219953 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) = N3.frac (58970276954421343288801) (5962686217510353445322209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P03LogY ^ 2) = (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) := pow_two q11EdgeS005G036082P03LogY
  have hBridge10 : (q11EdgeS005G036082P03LogY ^ 2) = N3.frac (58970276954421343288801) (5962686217510353445322209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (58970276954421343288801 : Int) * (5962686217510353445322209 : Int) = (58970276954421343288801 : Int) * 1 * 5962686217510353445322209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P03LogP0 * (q11EdgeS005G036082P03LogY ^ 2)) = N3.frac (58970276954421343288801) (5962686217510353445322209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (58970276954421343288801 : Int) * 5962686217510353445322209 = (58970276954421343288801 : Int) * 5962686217510353445322209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P03LogP0 * (q11EdgeS005G036082P03LogY ^ 2)) = q11EdgeS005G036082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P03LogY ^ 2) 0 q11EdgeS005G036082P03LogP0 q11EdgeS005G036082P03LogP1 q11EdgeS005G036082P03LogP0_exact hBridge19
theorem q11EdgeS005G036082P03LogP2_exact : (q11EdgeS005G036082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G036082P03LogP2 := by
  have hBridge1 : q11EdgeS005G036082P03LogP2 = N3.frac (3477493564081156978982785883351325642892017601) (35553626928487925997702858095738954971423828639681) := by simp only [q11EdgeS005G036082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P03LogP1 = N3.frac (58970276954421343288801) (5962686217510353445322209) := by simp only [q11EdgeS005G036082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P03LogY = N3.frac (242837964401) (2441861219953) := by simp only [q11EdgeS005G036082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (242837964401 : Int) * (242837964401 : Int) * (5962686217510353445322209 : Int) = (58970276954421343288801 : Int) * 2441861219953 * 2441861219953 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) = N3.frac (58970276954421343288801) (5962686217510353445322209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P03LogY ^ 2) = (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) := pow_two q11EdgeS005G036082P03LogY
  have hBridge10 : (q11EdgeS005G036082P03LogY ^ 2) = N3.frac (58970276954421343288801) (5962686217510353445322209) := hBridge9.trans hBridge8
  have hInt11 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35553626928487925997702858095738954971423828639681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (58970276954421343288801 : Int) * (58970276954421343288801 : Int) * (35553626928487925997702858095738954971423828639681 : Int) = (3477493564081156978982785883351325642892017601 : Int) * 5962686217510353445322209 * 5962686217510353445322209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P03LogP1 * (q11EdgeS005G036082P03LogY ^ 2)) = N3.frac (3477493564081156978982785883351325642892017601) (35553626928487925997702858095738954971423828639681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35553626928487925997702858095738954971423828639681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (35553626928487925997702858095738954971423828639681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3477493564081156978982785883351325642892017601 : Int) * 35553626928487925997702858095738954971423828639681 = (3477493564081156978982785883351325642892017601 : Int) * 35553626928487925997702858095738954971423828639681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P03LogP1 * (q11EdgeS005G036082P03LogY ^ 2)) = q11EdgeS005G036082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P03LogY ^ 2) 1 q11EdgeS005G036082P03LogP1 q11EdgeS005G036082P03LogP2 q11EdgeS005G036082P03LogP1_exact hBridge19
theorem q11EdgeS005G036082P03LogP3_exact : (q11EdgeS005G036082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G036082P03LogP3 := by
  have hBridge1 : q11EdgeS005G036082P03LogP3 = N3.frac (205068758581083592158439106464906971484040822944911915718915718186401) (211995121268999916994073085881803415101392847589731738420515362453207975329) := by simp only [q11EdgeS005G036082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P03LogP2 = N3.frac (3477493564081156978982785883351325642892017601) (35553626928487925997702858095738954971423828639681) := by simp only [q11EdgeS005G036082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P03LogY = N3.frac (242837964401) (2441861219953) := by simp only [q11EdgeS005G036082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (242837964401 : Int) * (242837964401 : Int) * (5962686217510353445322209 : Int) = (58970276954421343288801 : Int) * 2441861219953 * 2441861219953 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) = N3.frac (58970276954421343288801) (5962686217510353445322209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P03LogY ^ 2) = (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) := pow_two q11EdgeS005G036082P03LogY
  have hBridge10 : (q11EdgeS005G036082P03LogY ^ 2) = N3.frac (58970276954421343288801) (5962686217510353445322209) := hBridge9.trans hBridge8
  have hInt11 : (35553626928487925997702858095738954971423828639681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (211995121268999916994073085881803415101392847589731738420515362453207975329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3477493564081156978982785883351325642892017601 : Int) * (58970276954421343288801 : Int) * (211995121268999916994073085881803415101392847589731738420515362453207975329 : Int) = (205068758581083592158439106464906971484040822944911915718915718186401 : Int) * 35553626928487925997702858095738954971423828639681 * 5962686217510353445322209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P03LogP2 * (q11EdgeS005G036082P03LogY ^ 2)) = N3.frac (205068758581083592158439106464906971484040822944911915718915718186401) (211995121268999916994073085881803415101392847589731738420515362453207975329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (211995121268999916994073085881803415101392847589731738420515362453207975329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (211995121268999916994073085881803415101392847589731738420515362453207975329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (205068758581083592158439106464906971484040822944911915718915718186401 : Int) * 211995121268999916994073085881803415101392847589731738420515362453207975329 = (205068758581083592158439106464906971484040822944911915718915718186401 : Int) * 211995121268999916994073085881803415101392847589731738420515362453207975329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P03LogP2 * (q11EdgeS005G036082P03LogY ^ 2)) = q11EdgeS005G036082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P03LogY ^ 2) 2 q11EdgeS005G036082P03LogP2 q11EdgeS005G036082P03LogP3 q11EdgeS005G036082P03LogP2_exact hBridge19
theorem q11EdgeS005G036082P03LogP4_exact : (q11EdgeS005G036082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G036082P03LogP4 := by
  have hBridge1 : q11EdgeS005G036082P03LogP4 = N3.frac (12092961488225867840179228807526191697643883404361132039103717646654142843488945084493795201) (1264060387770101794965837275249688952544907320464325968049640529094291249536858516324315846927781761) := by simp only [q11EdgeS005G036082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P03LogP3 = N3.frac (205068758581083592158439106464906971484040822944911915718915718186401) (211995121268999916994073085881803415101392847589731738420515362453207975329) := by simp only [q11EdgeS005G036082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P03LogY = N3.frac (242837964401) (2441861219953) := by simp only [q11EdgeS005G036082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (242837964401 : Int) * (242837964401 : Int) * (5962686217510353445322209 : Int) = (58970276954421343288801 : Int) * 2441861219953 * 2441861219953 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) = N3.frac (58970276954421343288801) (5962686217510353445322209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P03LogY ^ 2) = (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) := pow_two q11EdgeS005G036082P03LogY
  have hBridge10 : (q11EdgeS005G036082P03LogY ^ 2) = N3.frac (58970276954421343288801) (5962686217510353445322209) := hBridge9.trans hBridge8
  have hInt11 : (211995121268999916994073085881803415101392847589731738420515362453207975329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1264060387770101794965837275249688952544907320464325968049640529094291249536858516324315846927781761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (205068758581083592158439106464906971484040822944911915718915718186401 : Int) * (58970276954421343288801 : Int) * (1264060387770101794965837275249688952544907320464325968049640529094291249536858516324315846927781761 : Int) = (12092961488225867840179228807526191697643883404361132039103717646654142843488945084493795201 : Int) * 211995121268999916994073085881803415101392847589731738420515362453207975329 * 5962686217510353445322209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P03LogP3 * (q11EdgeS005G036082P03LogY ^ 2)) = N3.frac (12092961488225867840179228807526191697643883404361132039103717646654142843488945084493795201) (1264060387770101794965837275249688952544907320464325968049640529094291249536858516324315846927781761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1264060387770101794965837275249688952544907320464325968049640529094291249536858516324315846927781761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1264060387770101794965837275249688952544907320464325968049640529094291249536858516324315846927781761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12092961488225867840179228807526191697643883404361132039103717646654142843488945084493795201 : Int) * 1264060387770101794965837275249688952544907320464325968049640529094291249536858516324315846927781761 = (12092961488225867840179228807526191697643883404361132039103717646654142843488945084493795201 : Int) * 1264060387770101794965837275249688952544907320464325968049640529094291249536858516324315846927781761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P03LogP3 * (q11EdgeS005G036082P03LogY ^ 2)) = q11EdgeS005G036082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P03LogY ^ 2) 3 q11EdgeS005G036082P03LogP3 q11EdgeS005G036082P03LogP4 q11EdgeS005G036082P03LogP3_exact hBridge19
theorem q11EdgeS005G036082P03LogP5_exact : (q11EdgeS005G036082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G036082P03LogP5 := by
  have hBridge1 : q11EdgeS005G036082P03LogP5 = N3.frac (713125288159830724807163854372458178934006200650092383015403891073863286661607123849363303828712796252267490844001) (7537195452257578911523556859540670990863925408005700485800003754851701907871334803039500489936691076132715709657270278430049) := by simp only [q11EdgeS005G036082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P03LogP4 = N3.frac (12092961488225867840179228807526191697643883404361132039103717646654142843488945084493795201) (1264060387770101794965837275249688952544907320464325968049640529094291249536858516324315846927781761) := by simp only [q11EdgeS005G036082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P03LogY = N3.frac (242837964401) (2441861219953) := by simp only [q11EdgeS005G036082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (242837964401 : Int) * (242837964401 : Int) * (5962686217510353445322209 : Int) = (58970276954421343288801 : Int) * 2441861219953 * 2441861219953 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) = N3.frac (58970276954421343288801) (5962686217510353445322209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P03LogY ^ 2) = (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) := pow_two q11EdgeS005G036082P03LogY
  have hBridge10 : (q11EdgeS005G036082P03LogY ^ 2) = N3.frac (58970276954421343288801) (5962686217510353445322209) := hBridge9.trans hBridge8
  have hInt11 : (1264060387770101794965837275249688952544907320464325968049640529094291249536858516324315846927781761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7537195452257578911523556859540670990863925408005700485800003754851701907871334803039500489936691076132715709657270278430049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12092961488225867840179228807526191697643883404361132039103717646654142843488945084493795201 : Int) * (58970276954421343288801 : Int) * (7537195452257578911523556859540670990863925408005700485800003754851701907871334803039500489936691076132715709657270278430049 : Int) = (713125288159830724807163854372458178934006200650092383015403891073863286661607123849363303828712796252267490844001 : Int) * 1264060387770101794965837275249688952544907320464325968049640529094291249536858516324315846927781761 * 5962686217510353445322209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P03LogP4 * (q11EdgeS005G036082P03LogY ^ 2)) = N3.frac (713125288159830724807163854372458178934006200650092383015403891073863286661607123849363303828712796252267490844001) (7537195452257578911523556859540670990863925408005700485800003754851701907871334803039500489936691076132715709657270278430049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7537195452257578911523556859540670990863925408005700485800003754851701907871334803039500489936691076132715709657270278430049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7537195452257578911523556859540670990863925408005700485800003754851701907871334803039500489936691076132715709657270278430049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (713125288159830724807163854372458178934006200650092383015403891073863286661607123849363303828712796252267490844001 : Int) * 7537195452257578911523556859540670990863925408005700485800003754851701907871334803039500489936691076132715709657270278430049 = (713125288159830724807163854372458178934006200650092383015403891073863286661607123849363303828712796252267490844001 : Int) * 7537195452257578911523556859540670990863925408005700485800003754851701907871334803039500489936691076132715709657270278430049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P03LogP4 * (q11EdgeS005G036082P03LogY ^ 2)) = q11EdgeS005G036082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P03LogY ^ 2) 4 q11EdgeS005G036082P03LogP4 q11EdgeS005G036082P03LogP5 q11EdgeS005G036082P03LogP4_exact hBridge19
theorem q11EdgeS005G036082P03LogP6_exact : (q11EdgeS005G036082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G036082P03LogP6 := by
  have hBridge1 : q11EdgeS005G036082P03LogP6 = N3.frac (42053195745986745413877434638531680676447417094196128181024649733679156114076060096950985184886503429665060030308801591298741536581332801) (44941931441857980976657915591530823553579117242786399661603900971956804090187646782118259631423175543914374160719879317617459422920477097811472658241) := by simp only [q11EdgeS005G036082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P03LogP5 = N3.frac (713125288159830724807163854372458178934006200650092383015403891073863286661607123849363303828712796252267490844001) (7537195452257578911523556859540670990863925408005700485800003754851701907871334803039500489936691076132715709657270278430049) := by simp only [q11EdgeS005G036082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P03LogY = N3.frac (242837964401) (2441861219953) := by simp only [q11EdgeS005G036082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (242837964401 : Int) * (242837964401 : Int) * (5962686217510353445322209 : Int) = (58970276954421343288801 : Int) * 2441861219953 * 2441861219953 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) = N3.frac (58970276954421343288801) (5962686217510353445322209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P03LogY ^ 2) = (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) := pow_two q11EdgeS005G036082P03LogY
  have hBridge10 : (q11EdgeS005G036082P03LogY ^ 2) = N3.frac (58970276954421343288801) (5962686217510353445322209) := hBridge9.trans hBridge8
  have hInt11 : (7537195452257578911523556859540670990863925408005700485800003754851701907871334803039500489936691076132715709657270278430049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (44941931441857980976657915591530823553579117242786399661603900971956804090187646782118259631423175543914374160719879317617459422920477097811472658241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (713125288159830724807163854372458178934006200650092383015403891073863286661607123849363303828712796252267490844001 : Int) * (58970276954421343288801 : Int) * (44941931441857980976657915591530823553579117242786399661603900971956804090187646782118259631423175543914374160719879317617459422920477097811472658241 : Int) = (42053195745986745413877434638531680676447417094196128181024649733679156114076060096950985184886503429665060030308801591298741536581332801 : Int) * 7537195452257578911523556859540670990863925408005700485800003754851701907871334803039500489936691076132715709657270278430049 * 5962686217510353445322209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P03LogP5 * (q11EdgeS005G036082P03LogY ^ 2)) = N3.frac (42053195745986745413877434638531680676447417094196128181024649733679156114076060096950985184886503429665060030308801591298741536581332801) (44941931441857980976657915591530823553579117242786399661603900971956804090187646782118259631423175543914374160719879317617459422920477097811472658241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44941931441857980976657915591530823553579117242786399661603900971956804090187646782118259631423175543914374160719879317617459422920477097811472658241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (44941931441857980976657915591530823553579117242786399661603900971956804090187646782118259631423175543914374160719879317617459422920477097811472658241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42053195745986745413877434638531680676447417094196128181024649733679156114076060096950985184886503429665060030308801591298741536581332801 : Int) * 44941931441857980976657915591530823553579117242786399661603900971956804090187646782118259631423175543914374160719879317617459422920477097811472658241 = (42053195745986745413877434638531680676447417094196128181024649733679156114076060096950985184886503429665060030308801591298741536581332801 : Int) * 44941931441857980976657915591530823553579117242786399661603900971956804090187646782118259631423175543914374160719879317617459422920477097811472658241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P03LogP5 * (q11EdgeS005G036082P03LogY ^ 2)) = q11EdgeS005G036082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P03LogY ^ 2) 5 q11EdgeS005G036082P03LogP5 q11EdgeS005G036082P03LogP6 q11EdgeS005G036082P03LogP5_exact hBridge19
def q11EdgeS005G036082P03LogPositive : QI := ⟨((-135677475791 : Rat) / 274877906944), ((-271354951581 : Rat) / 549755813888)⟩
theorem q11EdgeS005G036082P03LogPositive_exact : logPos q11EdgeS005G036082P03LogArgument q11EdgeS005G036082P03LogK = q11EdgeS005G036082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G036082P03LogArgument q11EdgeS005G036082P03LogK q11EdgeS005G036082P03LogDown q11EdgeS005G036082P03LogUp q11EdgeS005G036082P03LogY q11EdgeS005G036082P03LogH0 q11EdgeS005G036082P03LogP6 q11EdgeS005G036082P03LogPositive
    q11EdgeS005G036082P03LogDown_exact q11EdgeS005G036082P03LogUp_exact q11EdgeS005G036082P03LogY_exact q11EdgeS005G036082P03LogH0_exact q11EdgeS005G036082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P03LogDown = N3.frac (1342349592177) (1099511627776) := by simp only [q11EdgeS005G036082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082P03LogUp = N3.frac (671174796089) (549755813888) := by simp only [q11EdgeS005G036082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082P03LogY = N3.frac (242837964401) (2441861219953) := by simp only [q11EdgeS005G036082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G036082P03LogH0 = N3.frac (26202992766542504265533354219188637839575838220570006457896342720157019012096475707279826899127854561433554358853423597895736812) (26116382242072510928429124518308424983343501538739752183297013010561147110774175092531869197630634578799859933962441514760119785) := by simp only [q11EdgeS005G036082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082P03LogP6 = N3.frac (42053195745986745413877434638531680676447417094196128181024649733679156114076060096950985184886503429665060030308801591298741536581332801) (44941931441857980976657915591530823553579117242786399661603900971956804090187646782118259631423175543914374160719879317617459422920477097811472658241) := by simp only [q11EdgeS005G036082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1342349592177 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G036082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2441861219953 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2441861219953 ≤ (242837964401 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G036082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26116382242072510928429124518308424983343501538739752183297013010561147110774175092531869197630634578799859933962441514760119785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (63772581002386046898779866666172354113745146372241783956482539459709755957018128421737096778457764609673772288971053454514559354352512070105 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (242837964401 : Int) * (26202992766542504265533354219188637839575838220570006457896342720157019012096475707279826899127854561433554358853423597895736812 : Int) * (63772581002386046898779866666172354113745146372241783956482539459709755957018128421737096778457764609673772288971053454514559354352512070105 : Int) = (6363081424641309154686979323157453586790598950746514414150972178825585687989764156181979901075852163936906940922146058842778274462121229612 : Int) * 2441861219953 * 26116382242072510928429124518308424983343501538739752183297013010561147110774175092531869197630634578799859933962441514760119785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogH0) = N3.frac (6363081424641309154686979323157453586790598950746514414150972178825585687989764156181979901075852163936906940922146058842778274462121229612) (63772581002386046898779866666172354113745146372241783956482539459709755957018128421737096778457764609673772288971053454514559354352512070105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (63772581002386046898779866666172354113745146372241783956482539459709755957018128421737096778457764609673772288971053454514559354352512070105 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (63772581002386046898779866666172354113745146372241783956482539459709755957018128421737096778457764609673772288971053454514559354352512070105 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (6363081424641309154686979323157453586790598950746514414150972178825585687989764156181979901075852163936906940922146058842778274462121229612 : Int) * (63772581002386046898779866666172354113745146372241783956482539459709755957018128421737096778457764609673772288971053454514559354352512070105 : Int) = (12726162849282618309373958646314907173581197901493028828301944357651171375979528312363959802151704327873813881844292117685556548924242459224 : Int) * 1 * 63772581002386046898779866666172354113745146372241783956482539459709755957018128421737096778457764609673772288971053454514559354352512070105 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogH0)) = N3.frac (12726162849282618309373958646314907173581197901493028828301944357651171375979528312363959802151704327873813881844292117685556548924242459224) (63772581002386046898779866666172354113745146372241783956482539459709755957018128421737096778457764609673772288971053454514559354352512070105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (44941931441857980976657915591530823553579117242786399661603900971956804090187646782118259631423175543914374160719879317617459422920477097811472658241 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (109741959537659417716631364183089556437345489889975215566680728000046244077284627408073548249104187567260028013067945003216302631825071576166719531651872099082673 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (242837964401 : Int) * (42053195745986745413877434638531680676447417094196128181024649733679156114076060096950985184886503429665060030308801591298741536581332801 : Int) * (109741959537659417716631364183089556437345489889975215566680728000046244077284627408073548249104187567260028013067945003216302631825071576166719531651872099082673 : Int) = (10212112451512213921433018484128960575017837471468798238935696775730673043185723776829719948969347123078368254993656741864775948616437733970371617201 : Int) * 2441861219953 * 44941931441857980976657915591530823553579117242786399661603900971956804090187646782118259631423175543914374160719879317617459422920477097811472658241 := by decide +kernel
  have hBridge31 : (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogP6) = N3.frac (10212112451512213921433018484128960575017837471468798238935696775730673043185723776829719948969347123078368254993656741864775948616437733970371617201) (109741959537659417716631364183089556437345489889975215566680728000046244077284627408073548249104187567260028013067945003216302631825071576166719531651872099082673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2441861219953 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (242837964401 : Int) * (242837964401 : Int) * (5962686217510353445322209 : Int) = (58970276954421343288801 : Int) * 2441861219953 * 2441861219953 := by decide +kernel
  have hBridge36 : (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) = N3.frac (58970276954421343288801) (5962686217510353445322209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G036082P03LogY ^ 2) = (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogY) := pow_two q11EdgeS005G036082P03LogY
  have hBridge38 : (q11EdgeS005G036082P03LogY ^ 2) = N3.frac (58970276954421343288801) (5962686217510353445322209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5962686217510353445322209 - (58970276954421343288801 : Int) * 1) * (5962686217510353445322209 : Int) = (5903715940555932102033408 : Int) * 1 * 5962686217510353445322209 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G036082P03LogY ^ 2)) = N3.frac (5903715940555932102033408) (5962686217510353445322209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (109741959537659417716631364183089556437345489889975215566680728000046244077284627408073548249104187567260028013067945003216302631825071576166719531651872099082673 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5962686217510353445322209 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (108656624252288862371909530113187120154239873199931649581290701817353114638819751010025522093194245852997914571192081166224149948375070479826454042344603963621376 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5903715940555932102033408 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (10212112451512213921433018484128960575017837471468798238935696775730673043185723776829719948969347123078368254993656741864775948616437733970371617201 : Int) * 5962686217510353445322209 * (108656624252288862371909530113187120154239873199931649581290701817353114638819751010025522093194245852997914571192081166224149948375070479826454042344603963621376 : Int) = (10212112451512213921433018484128960575017837471468798238935696775730673043185723776829719948969347123078368254993656741864775948616437733970371617201 : Int) * 109741959537659417716631364183089556437345489889975215566680728000046244077284627408073548249104187567260028013067945003216302631825071576166719531651872099082673 * (5903715940555932102033408 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogP6) / ((1 : Rat) - (q11EdgeS005G036082P03LogY ^ 2))) = N3.frac (10212112451512213921433018484128960575017837471468798238935696775730673043185723776829719948969347123078368254993656741864775948616437733970371617201) (108656624252288862371909530113187120154239873199931649581290701817353114638819751010025522093194245852997914571192081166224149948375070479826454042344603963621376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (108656624252288862371909530113187120154239873199931649581290701817353114638819751010025522093194245852997914571192081166224149948375070479826454042344603963621376 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (54328312126144431185954765056593560077119936599965824790645350908676557319409875505012761046597122926498957285596040583112074974187535239913227021172301981810688 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (10212112451512213921433018484128960575017837471468798238935696775730673043185723776829719948969347123078368254993656741864775948616437733970371617201 : Int) * (54328312126144431185954765056593560077119936599965824790645350908676557319409875505012761046597122926498957285596040583112074974187535239913227021172301981810688 : Int) = (10212112451512213921433018484128960575017837471468798238935696775730673043185723776829719948969347123078368254993656741864775948616437733970371617201 : Int) * 1 * 108656624252288862371909530113187120154239873199931649581290701817353114638819751010025522093194245852997914571192081166224149948375070479826454042344603963621376 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogP6) / ((1 : Rat) - (q11EdgeS005G036082P03LogY ^ 2)))) = N3.frac (10212112451512213921433018484128960575017837471468798238935696775730673043185723776829719948969347123078368254993656741864775948616437733970371617201) (54328312126144431185954765056593560077119936599965824790645350908676557319409875505012761046597122926498957285596040583112074974187535239913227021172301981810688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G036082P03LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G036082P03LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G036082P03LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G036082P03LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((671174796089 : Int) * 1099511627776 - (1342349592177 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G036082P03LogUp - q11EdgeS005G036082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1342349592177 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1342349592177 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1342349592177 : Int) = (1 : Int) * 1099511627776 * (1342349592177 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G036082P03LogUp - q11EdgeS005G036082P03LogDown) / q11EdgeS005G036082P03LogDown) = N3.frac (1) (1342349592177) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (63772581002386046898779866666172354113745146372241783956482539459709755957018128421737096778457764609673772288971053454514559354352512070105 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (54328312126144431185954765056593560077119936599965824790645350908676557319409875505012761046597122926498957285596040583112074974187535239913227021172301981810688 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5704472773245165274525250330942323808097593342996411603017761845411038518538036928026339909892697907282390514987584261226767872289691200190888837223091708090122240 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((12726162849282618309373958646314907173581197901493028828301944357651171375979528312363959802151704327873813881844292117685556548924242459224 : Int) * 54328312126144431185954765056593560077119936599965824790645350908676557319409875505012761046597122926498957285596040583112074974187535239913227021172301981810688 - (10212112451512213921433018484128960575017837471468798238935696775730673043185723776829719948969347123078368254993656741864775948616437733970371617201 : Int) * 63772581002386046898779866666172354113745146372241783956482539459709755957018128421737096778457764609673772288971053454514559354352512070105) * (5704472773245165274525250330942323808097593342996411603017761845411038518538036928026339909892697907282390514987584261226767872289691200190888837223091708090122240 : Int) = (1138358340535601875792713064786930208620956626484152016890279429997273229665427692274334444192402515501551818579123660022205384731605062120796605141880212509372007 : Int) * 63772581002386046898779866666172354113745146372241783956482539459709755957018128421737096778457764609673772288971053454514559354352512070105 * 54328312126144431185954765056593560077119936599965824790645350908676557319409875505012761046597122926498957285596040583112074974187535239913227021172301981810688 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogP6) / ((1 : Rat) - (q11EdgeS005G036082P03LogY ^ 2))))) = N3.frac (1138358340535601875792713064786930208620956626484152016890279429997273229665427692274334444192402515501551818579123660022205384731605062120796605141880212509372007) (5704472773245165274525250330942323808097593342996411603017761845411038518538036928026339909892697907282390514987584261226767872289691200190888837223091708090122240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G036082P03LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5704472773245165274525250330942323808097593342996411603017761845411038518538036928026339909892697907282390514987584261226767872289691200190888837223091708090122240 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (544020917248264815762066872686607724008330663966790352155471977749923564771465008547433844556112089851607371805914331553150927762002105731095203134831591424000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1138358340535601875792713064786930208620956626484152016890279429997273229665427692274334444192402515501551818579123660022205384731605062120796605141880212509372007 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 5704472773245165274525250330942323808097593342996411603017761845411038518538036928026339909892697907282390514987584261226767872289691200190888837223091708090122240) * (544020917248264815762066872686607724008330663966790352155471977749923564771465008547433844556112089851607371805914331553150927762002105731095203134831591424000000000000000000000 : Int) = (-268524253732705750938387933971061562654701020072721328186609686029095659199629685762260765718192504732327232305079206283277830318600083625378236894163500448036740483512576246857 : Int) * 5704472773245165274525250330942323808097593342996411603017761845411038518538036928026339909892697907282390514987584261226767872289691200190888837223091708090122240 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogP6) / ((1 : Rat) - (q11EdgeS005G036082P03LogY ^ 2))))) + ((q11EdgeS005G036082P03LogK : Rat) * L2.hi)) = N3.frac (-268524253732705750938387933971061562654701020072721328186609686029095659199629685762260765718192504732327232305079206283277830318600083625378236894163500448036740483512576246857) (544020917248264815762066872686607724008330663966790352155471977749923564771465008547433844556112089851607371805914331553150927762002105731095203134831591424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (63772581002386046898779866666172354113745146372241783956482539459709755957018128421737096778457764609673772288971053454514559354352512070105 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (54328312126144431185954765056593560077119936599965824790645350908676557319409875505012761046597122926498957285596040583112074974187535239913227021172301981810688 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5704472773245165274525250330942323808097593342996411603017761845411038518538036928026339909892697907282390514987584261226767872289691200190888837223091708090122240 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((12726162849282618309373958646314907173581197901493028828301944357651171375979528312363959802151704327873813881844292117685556548924242459224 : Int) * 54328312126144431185954765056593560077119936599965824790645350908676557319409875505012761046597122926498957285596040583112074974187535239913227021172301981810688 + (10212112451512213921433018484128960575017837471468798238935696775730673043185723776829719948969347123078368254993656741864775948616437733970371617201 : Int) * 63772581002386046898779866666172354113745146372241783956482539459709755957018128421737096778457764609673772288971053454514559354352512070105) * (5704472773245165274525250330942323808097593342996411603017761845411038518538036928026339909892697907282390514987584261226767872289691200190888837223091708090122240 : Int) = (1138358340537746419407530629710431142502623708204905762759287877627449725988331133613403446185536756690835381474970117355754052647396665070006057066013990548984217 : Int) * 63772581002386046898779866666172354113745146372241783956482539459709755957018128421737096778457764609673772288971053454514559354352512070105 * 54328312126144431185954765056593560077119936599965824790645350908676557319409875505012761046597122926498957285596040583112074974187535239913227021172301981810688 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogP6) / ((1 : Rat) - (q11EdgeS005G036082P03LogY ^ 2))))) = N3.frac (1138358340537746419407530629710431142502623708204905762759287877627449725988331133613403446185536756690835381474970117355754052647396665070006057066013990548984217) (5704472773245165274525250330942323808097593342996411603017761845411038518538036928026339909892697907282390514987584261226767872289691200190888837223091708090122240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5704472773245165274525250330942323808097593342996411603017761845411038518538036928026339909892697907282390514987584261226767872289691200190888837223091708090122240 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1342349592177 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (5704472773245165274525250330942323808097593342996411603017761845411038518538036928026339909892697907282390514987584261226767872289691200190888837223091708090122240 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1138358340537746419407530629710431142502623708204905762759287877627449725988331133613403446185536756690835381474970117355754052647396665070006057066013990548984217 : Int) * 1342349592177 + (1 : Int) * 5704472773245165274525250330942323808097593342996411603017761845411038518538036928026339909892697907282390514987584261226767872289691200190888837223091708090122240) * (5704472773245165274525250330942323808097593342996411603017761845411038518538036928026339909892697907282390514987584261226767872289691200190888837223091708090122240 : Int) = (1138358340541996037246646405235620677527255187445328418258885631875948770746432201815876701644453433363587293136597308546407442007149320290102753922784647274877337 : Int) * 5704472773245165274525250330942323808097593342996411603017761845411038518538036928026339909892697907282390514987584261226767872289691200190888837223091708090122240 * 1342349592177 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogP6) / ((1 : Rat) - (q11EdgeS005G036082P03LogY ^ 2))))) + ((q11EdgeS005G036082P03LogUp - q11EdgeS005G036082P03LogDown) / q11EdgeS005G036082P03LogDown)) = N3.frac (1138358340541996037246646405235620677527255187445328418258885631875948770746432201815876701644453433363587293136597308546407442007149320290102753922784647274877337) (5704472773245165274525250330942323808097593342996411603017761845411038518538036928026339909892697907282390514987584261226767872289691200190888837223091708090122240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G036082P03LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5704472773245165274525250330942323808097593342996411603017761845411038518538036928026339909892697907282390514987584261226767872289691200190888837223091708090122240 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (544020917248264815762066872686607724008330663966790352155471977749923564771465008547433844556112089851607371805914331553150927762002105731095203134831591424000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1138358340541996037246646405235620677527255187445328418258885631875948770746432201815876701644453433363587293136597308546407442007149320290102753922784647274877337 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 5704472773245165274525250330942323808097593342996411603017761845411038518538036928026339909892697907282390514987584261226767872289691200190888837223091708090122240) * (544020917248264815762066872686607724008330663966790352155471977749923564771465008547433844556112089851607371805914331553150927762002105731095203134831591424000000000000000000000 : Int) = (-268524253732095956182486805848547254280217548079072920710498865714528860733517332305100455357227829325865343565744494595094575333693711323272055114951108979445411019818662624183 : Int) * 5704472773245165274525250330942323808097593342996411603017761845411038518538036928026339909892697907282390514987584261226767872289691200190888837223091708090122240 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogP6) / ((1 : Rat) - (q11EdgeS005G036082P03LogY ^ 2))))) + ((q11EdgeS005G036082P03LogUp - q11EdgeS005G036082P03LogDown) / q11EdgeS005G036082P03LogDown)) + ((q11EdgeS005G036082P03LogK : Rat) * L2.lo)) = N3.frac (-268524253732095956182486805848547254280217548079072920710498865714528860733517332305100455357227829325865343565744494595094575333693711323272055114951108979445411019818662624183) (544020917248264815762066872686607724008330663966790352155471977749923564771465008547433844556112089851607371805914331553150927762002105731095203134831591424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (544020917248264815762066872686607724008330663966790352155471977749923564771465008547433844556112089851607371805914331553150927762002105731095203134831591424000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-542709903164 : Int) * 544020917248264815762066872686607724008330663966790352155471977749923564771465008547433844556112089851607371805914331553150927762002105731095203134831591424000000000000000000000 ≤ (-268524253732705750938387933971061562654701020072721328186609686029095659199629685762260765718192504732327232305079206283277830318600083625378236894163500448036740483512576246857 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-268524253732705750938387933971061562654701020072721328186609686029095659199629685762260765718192504732327232305079206283277830318600083625378236894163500448036740483512576246857 : Int) * 1099511627776 < ((-542709903164 : Int)+1) * 544020917248264815762066872686607724008330663966790352155471977749923564771465008547433844556112089851607371805914331553150927762002105731095203134831591424000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogP6) / ((1 : Rat) - (q11EdgeS005G036082P03LogY ^ 2))))) + ((q11EdgeS005G036082P03LogK : Rat) * L2.hi))) = N3.frac (-542709903164) 1099511627776 := root129_rdn_cert (-542709903164 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (544020917248264815762066872686607724008330663966790352155471977749923564771465008547433844556112089851607371805914331553150927762002105731095203134831591424000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-542709903162 : Int)-1) * 544020917248264815762066872686607724008330663966790352155471977749923564771465008547433844556112089851607371805914331553150927762002105731095203134831591424000000000000000000000 < (-268524253732095956182486805848547254280217548079072920710498865714528860733517332305100455357227829325865343565744494595094575333693711323272055114951108979445411019818662624183 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-268524253732095956182486805848547254280217548079072920710498865714528860733517332305100455357227829325865343565744494595094575333693711323272055114951108979445411019818662624183 : Int) * 1099511627776 ≤ (-542709903162 : Int) * 544020917248264815762066872686607724008330663966790352155471977749923564771465008547433844556112089851607371805914331553150927762002105731095203134831591424000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogP6) / ((1 : Rat) - (q11EdgeS005G036082P03LogY ^ 2))))) + ((q11EdgeS005G036082P03LogUp - q11EdgeS005G036082P03LogDown) / q11EdgeS005G036082P03LogDown)) + ((q11EdgeS005G036082P03LogK : Rat) * L2.lo))) = N3.frac (-542709903162) 1099511627776 := root129_rup_cert (-542709903162 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G036082P03LogPositive.lo = N3.frac (-135677475791) (274877906944) := by simp only [q11EdgeS005G036082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G036082P03LogPositive.hi = N3.frac (-271354951581) (549755813888) := by simp only [q11EdgeS005G036082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-542709903164 : Int) * 274877906944 = (-135677475791 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogP6) / ((1 : Rat) - (q11EdgeS005G036082P03LogY ^ 2))))) + ((q11EdgeS005G036082P03LogK : Rat) * L2.hi))) = q11EdgeS005G036082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-542709903162 : Int) * 549755813888 = (-271354951581 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P03LogY * q11EdgeS005G036082P03LogP6) / ((1 : Rat) - (q11EdgeS005G036082P03LogY ^ 2))))) + ((q11EdgeS005G036082P03LogUp - q11EdgeS005G036082P03LogDown) / q11EdgeS005G036082P03LogDown)) + ((q11EdgeS005G036082P03LogK : Rat) * L2.lo))) = q11EdgeS005G036082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G036082P03LogValue : QI := ⟨((-135677475791 : Rat) / 274877906944), ((-271354951581 : Rat) / 549755813888)⟩
theorem q11EdgeS005G036082P03LogValue_exact : logI q11EdgeS005G036082P03LogArgument = q11EdgeS005G036082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G036082P03LogArgument q11EdgeS005G036082P03LogK q11EdgeS005G036082P03LogPositive q11EdgeS005G036082P03LogValue q11EdgeS005G036082P03LogK_exact q11EdgeS005G036082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P03LogArgument = N3.frac (17601963045731353700557992222524503227405794401) (28835354297042704743227606181484280276626562500) := by simp only [q11EdgeS005G036082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28835354297042704743227606181484280276626562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28835354297042704743227606181484280276626562500 < (17601963045731353700557992222524503227405794401 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G036082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082P03LogPositive.lo = N3.frac (-135677475791) (274877906944) := by simp only [q11EdgeS005G036082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G036082P03LogPositive.hi = N3.frac (-271354951581) (549755813888) := by simp only [q11EdgeS005G036082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G036082P03LogValue.lo = N3.frac (-135677475791) (274877906944) := by simp only [q11EdgeS005G036082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G036082P03LogValue.hi = N3.frac (-271354951581) (549755813888) := by simp only [q11EdgeS005G036082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-135677475791 : Int) * 274877906944 = (-135677475791 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082P03LogPositive.lo = q11EdgeS005G036082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-271354951581 : Int) * 549755813888 = (-271354951581 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G036082P03LogPositive.hi = q11EdgeS005G036082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G036082P03AtanMagnitude : Rat := ((128440775280438520304049 : Rat) / 33240491739612500000000)
def q11EdgeS005G036082P03AtanReduced : Rat := ((33240491739612500000000 : Rat) / 128440775280438520304049)
def q11EdgeS005G036082P03AtanRatio : Rat := ((4521191678011479695951 : Rat) / 547003592861366581216196)
def q11EdgeS005G036082P03AtanDown : Rat := ((2271969913 : Rat) / 274877906944)
def q11EdgeS005G036082P03AtanUp : Rat := ((9087879653 : Rat) / 1099511627776)
def q11EdgeS005G036082P03AtanIndex : Nat := 1
theorem q11EdgeS005G036082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G036082P03AtanArgument = q11EdgeS005G036082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G036082P03AtanArgument = N3.frac (-128440775280438520304049) (33240491739612500000000) := by simp only [q11EdgeS005G036082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (33240491739612500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-128440775280438520304049 : Int) * 1 < (0 : Int) * 33240491739612500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G036082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G036082P03AtanArgument) = N3.frac (128440775280438520304049) (33240491739612500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-128440775280438520304049) (33240491739612500000000))
  have hBridge8 : q11EdgeS005G036082P03AtanMagnitude = N3.frac (128440775280438520304049) (33240491739612500000000) := by simp only [q11EdgeS005G036082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (33240491739612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (33240491739612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (128440775280438520304049 : Int) * 33240491739612500000000 = (128440775280438520304049 : Int) * 33240491739612500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G036082P03AtanArgument) = q11EdgeS005G036082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G036082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G036082P03AtanMagnitude = q11EdgeS005G036082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G036082P03AtanMagnitude = N3.frac (128440775280438520304049) (33240491739612500000000) := by simp only [q11EdgeS005G036082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (33240491739612500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 33240491739612500000000 < (128440775280438520304049 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G036082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (33240491739612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (128440775280438520304049 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (128440775280438520304049 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 33240491739612500000000 * (128440775280438520304049 : Int) = (33240491739612500000000 : Int) * 1 * (128440775280438520304049 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G036082P03AtanMagnitude) = N3.frac (33240491739612500000000) (128440775280438520304049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G036082P03AtanReduced = N3.frac (33240491739612500000000) (128440775280438520304049) := by simp only [q11EdgeS005G036082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (128440775280438520304049 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (128440775280438520304049 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (33240491739612500000000 : Int) * 128440775280438520304049 = (33240491739612500000000 : Int) * 128440775280438520304049 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G036082P03AtanMagnitude) = q11EdgeS005G036082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G036082P03AtanIndex_exact : atIdx q11EdgeS005G036082P03AtanReduced = q11EdgeS005G036082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G036082P03AtanReduced = N3.frac (33240491739612500000000) (128440775280438520304049) := by simp only [q11EdgeS005G036082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (128440775280438520304049 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 128440775280438520304049 ≤ (33240491739612500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G036082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (128440775280438520304049 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (33240491739612500000000 : Int) * 8 < (3 : Int) * 128440775280438520304049 := by decide +kernel
  have hBridge25 : q11EdgeS005G036082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G036082P03AtanIndex]
theorem q11EdgeS005G036082P03AtanRatio_exact : (q11EdgeS005G036082P03AtanReduced - (q11EdgeS005G036082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G036082P03AtanReduced * ((q11EdgeS005G036082P03AtanIndex : Rat) / 4)) = q11EdgeS005G036082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G036082P03AtanReduced = N3.frac (33240491739612500000000) (128440775280438520304049) := by simp only [q11EdgeS005G036082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G036082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G036082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G036082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G036082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (128440775280438520304049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (513763101121754081216196 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((33240491739612500000000 : Int) * 4 - (1 : Int) * 128440775280438520304049) * (513763101121754081216196 : Int) = (4521191678011479695951 : Int) * 128440775280438520304049 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082P03AtanReduced - ((q11EdgeS005G036082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (4521191678011479695951) (513763101121754081216196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (128440775280438520304049 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (128440775280438520304049 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (33240491739612500000000 : Int) * (1 : Int) * (128440775280438520304049 : Int) = (8310122934903125000000 : Int) * 128440775280438520304049 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P03AtanReduced * ((q11EdgeS005G036082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (8310122934903125000000) (128440775280438520304049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (128440775280438520304049 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (128440775280438520304049 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 128440775280438520304049 + (8310122934903125000000 : Int) * 1) * (128440775280438520304049 : Int) = (136750898215341645304049 : Int) * 1 * 128440775280438520304049 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G036082P03AtanReduced * ((q11EdgeS005G036082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (136750898215341645304049) (128440775280438520304049) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (513763101121754081216196 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (128440775280438520304049 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (547003592861366581216196 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (136750898215341645304049 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (4521191678011479695951 : Int) * 128440775280438520304049 * (547003592861366581216196 : Int) = (4521191678011479695951 : Int) * 513763101121754081216196 * (136750898215341645304049 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G036082P03AtanReduced - ((q11EdgeS005G036082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082P03AtanReduced * ((q11EdgeS005G036082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4521191678011479695951) (547003592861366581216196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G036082P03AtanRatio = N3.frac (4521191678011479695951) (547003592861366581216196) := by simp only [q11EdgeS005G036082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (547003592861366581216196 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (547003592861366581216196 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (4521191678011479695951 : Int) * 547003592861366581216196 = (4521191678011479695951 : Int) * 547003592861366581216196 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G036082P03AtanReduced - ((q11EdgeS005G036082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082P03AtanReduced * ((q11EdgeS005G036082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G036082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G036082P03AtanDown_exact : rdn q11EdgeS005G036082P03AtanRatio = q11EdgeS005G036082P03AtanDown := by
  have hBridge1 : q11EdgeS005G036082P03AtanRatio = N3.frac (4521191678011479695951) (547003592861366581216196) := by simp only [q11EdgeS005G036082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (547003592861366581216196 : Nat) := by decide +kernel
  have hInt3 : (9087879652 : Int) * 547003592861366581216196 ≤ (4521191678011479695951 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4521191678011479695951 : Int) * 1099511627776 < ((9087879652 : Int)+1) * 547003592861366581216196 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G036082P03AtanRatio) = N3.frac (9087879652) 1099511627776 := root129_rdn_cert (9087879652 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082P03AtanDown = N3.frac (2271969913) (274877906944) := by simp only [q11EdgeS005G036082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9087879652 : Int) * 274877906944 = (2271969913 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G036082P03AtanRatio) = q11EdgeS005G036082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G036082P03AtanUp_exact : rup q11EdgeS005G036082P03AtanRatio = q11EdgeS005G036082P03AtanUp := by
  have hBridge1 : q11EdgeS005G036082P03AtanRatio = N3.frac (4521191678011479695951) (547003592861366581216196) := by simp only [q11EdgeS005G036082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (547003592861366581216196 : Nat) := by decide +kernel
  have hInt3 : ((9087879653 : Int)-1) * 547003592861366581216196 < (4521191678011479695951 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4521191678011479695951 : Int) * 1099511627776 ≤ (9087879653 : Int) * 547003592861366581216196 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G036082P03AtanRatio) = N3.frac (9087879653) 1099511627776 := root129_rup_cert (9087879653 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082P03AtanUp = N3.frac (9087879653) (1099511627776) := by simp only [q11EdgeS005G036082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9087879653 : Int) * 1099511627776 = (9087879653 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G036082P03AtanRatio) = q11EdgeS005G036082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G036082P03AtanH0 : Rat := ((8532802660099040296875709249786830146324172300920870813642873781439104999904746879098977255954141942604248446781083253 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G036082P03AtanH1 : Rat := ((37642881877195834993449247724310483590750460696393327212720852613194044055929996396454122822523 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G036082P03AtanH2 : Rat := ((298917302295846105003923634837889611349883208279543501115757884600719253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G036082P03AtanH3 : Rat := ((565160056592333281956634722956375114173242848479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G036082P03AtanH4 : Rat := ((831090044359487362562375 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G036082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082P03AtanP1 : Rat := ((5161847285577227569 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G036082P03AtanP2 : Rat := ((26644667399620992345072791996413649761 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G036082P03AtanP3 : Rat := ((137535704091841665955316551426771504607891256654959461009 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G036082P03AtanP4 : Rat := ((709938300836425694184964789870140802981147269862926043889667332036775357121 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G036082P03AtanP5 : Rat := ((3664593091099813158164701458515306468443292142519622713221633920968442375600242924475061668849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G036082P03AtanP6 : Rat := ((18916069900038632375829480492114397949586490424396244299250828011764966753579616303226370264659970173199791298081 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G036082P03AtanH6_exact : hsum (-q11EdgeS005G036082P03AtanDown ^ 2) 6 0 = q11EdgeS005G036082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G036082P03AtanDown = N3.frac (2271969913) (274877906944) := by simp only [q11EdgeS005G036082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2271969913 : Int) * (2271969913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5161847285577227569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P03AtanDown ^ 2) = (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) := pow_two q11EdgeS005G036082P03AtanDown
  have hBridge8 : (q11EdgeS005G036082P03AtanDown ^ 2) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P03AtanDown ^ 2)) = N3.frac (-5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G036082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G036082P03AtanH5_exact : hsum (-q11EdgeS005G036082P03AtanDown ^ 2) 5 1 = q11EdgeS005G036082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G036082P03AtanDown = N3.frac (2271969913) (274877906944) := by simp only [q11EdgeS005G036082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2271969913 : Int) * (2271969913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5161847285577227569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P03AtanDown ^ 2) = (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) := pow_two q11EdgeS005G036082P03AtanDown
  have hBridge8 : (q11EdgeS005G036082P03AtanDown ^ 2) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P03AtanDown ^ 2)) = N3.frac (-5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5161847285577227569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P03AtanDown ^ 2)) * q11EdgeS005G036082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082P03AtanDown ^ 2)) * q11EdgeS005G036082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082P03AtanDown ^ 2)) * q11EdgeS005G036082P03AtanH6)) = q11EdgeS005G036082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P03AtanDown ^ 2) 5 0 q11EdgeS005G036082P03AtanH6 q11EdgeS005G036082P03AtanH5 q11EdgeS005G036082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d6e1d21b5150a1e0 : q11EdgeS005G036082P03AtanH4 = N3.frac (831090044359487362562375) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G036082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P03AtanH4_exact : hsum (-q11EdgeS005G036082P03AtanDown ^ 2) 4 2 = q11EdgeS005G036082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G036082P03AtanDown = N3.frac (2271969913) (274877906944) := by simp only [q11EdgeS005G036082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2271969913 : Int) * (2271969913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5161847285577227569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P03AtanDown ^ 2) = (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) := pow_two q11EdgeS005G036082P03AtanDown
  have hBridge8 : (q11EdgeS005G036082P03AtanDown ^ 2) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P03AtanDown ^ 2)) = N3.frac (-5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P03AtanH4 = N3.frac (831090044359487362562375) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d6e1d21b5150a1e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5161847285577227569 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-5161847285577227569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P03AtanDown ^ 2)) * q11EdgeS005G036082P03AtanH5) = N3.frac (-5161847285577227569) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-5161847285577227569 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831090044359487362562375 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082P03AtanDown ^ 2)) * q11EdgeS005G036082P03AtanH5)) = N3.frac (831090044359487362562375) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831090044359487362562375 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831090044359487362562375 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082P03AtanDown ^ 2)) * q11EdgeS005G036082P03AtanH5)) = q11EdgeS005G036082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P03AtanDown ^ 2) 4 1 q11EdgeS005G036082P03AtanH5 q11EdgeS005G036082P03AtanH4 q11EdgeS005G036082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1498f7ca145867a8 : q11EdgeS005G036082P03AtanH3 = N3.frac (565160056592333281956634722956375114173242848479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G036082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P03AtanH3_exact : hsum (-q11EdgeS005G036082P03AtanDown ^ 2) 3 3 = q11EdgeS005G036082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G036082P03AtanDown = N3.frac (2271969913) (274877906944) := by simp only [q11EdgeS005G036082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2271969913 : Int) * (2271969913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5161847285577227569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P03AtanDown ^ 2) = (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) := pow_two q11EdgeS005G036082P03AtanDown
  have hBridge8 : (q11EdgeS005G036082P03AtanDown ^ 2) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P03AtanDown ^ 2)) = N3.frac (-5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P03AtanH3 = N3.frac (565160056592333281956634722956375114173242848479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1498f7ca145867a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P03AtanH4 = N3.frac (831090044359487362562375) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d6e1d21b5150a1e0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5161847285577227569 : Int) * (831090044359487362562375 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-4289959889547277492360135089279976332116375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P03AtanDown ^ 2)) * q11EdgeS005G036082P03AtanH4) = N3.frac (-4289959889547277492360135089279976332116375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-4289959889547277492360135089279976332116375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565160056592333281956634722956375114173242848479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082P03AtanDown ^ 2)) * q11EdgeS005G036082P03AtanH4)) = N3.frac (565160056592333281956634722956375114173242848479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565160056592333281956634722956375114173242848479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565160056592333281956634722956375114173242848479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082P03AtanDown ^ 2)) * q11EdgeS005G036082P03AtanH4)) = q11EdgeS005G036082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P03AtanDown ^ 2) 3 2 q11EdgeS005G036082P03AtanH4 q11EdgeS005G036082P03AtanH3 q11EdgeS005G036082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cac4e173d8800ddd : q11EdgeS005G036082P03AtanH2 = N3.frac (298917302295846105003923634837889611349883208279543501115757884600719253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G036082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P03AtanH2_exact : hsum (-q11EdgeS005G036082P03AtanDown ^ 2) 2 4 = q11EdgeS005G036082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G036082P03AtanDown = N3.frac (2271969913) (274877906944) := by simp only [q11EdgeS005G036082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2271969913 : Int) * (2271969913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5161847285577227569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P03AtanDown ^ 2) = (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) := pow_two q11EdgeS005G036082P03AtanDown
  have hBridge8 : (q11EdgeS005G036082P03AtanDown ^ 2) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P03AtanDown ^ 2)) = N3.frac (-5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P03AtanH2 = N3.frac (298917302295846105003923634837889611349883208279543501115757884600719253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cac4e173d8800ddd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P03AtanH3 = N3.frac (565160056592333281956634722956375114173242848479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1498f7ca145867a8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5161847285577227569 : Int) * (565160056592333281956634722956375114173242848479 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-2917269904037807868845689396810711881089815517273310943789168517551 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P03AtanDown ^ 2)) * q11EdgeS005G036082P03AtanH3) = N3.frac (-2917269904037807868845689396810711881089815517273310943789168517551) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-2917269904037807868845689396810711881089815517273310943789168517551 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298917302295846105003923634837889611349883208279543501115757884600719253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082P03AtanDown ^ 2)) * q11EdgeS005G036082P03AtanH3)) = N3.frac (298917302295846105003923634837889611349883208279543501115757884600719253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298917302295846105003923634837889611349883208279543501115757884600719253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298917302295846105003923634837889611349883208279543501115757884600719253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082P03AtanDown ^ 2)) * q11EdgeS005G036082P03AtanH3)) = q11EdgeS005G036082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P03AtanDown ^ 2) 2 3 q11EdgeS005G036082P03AtanH3 q11EdgeS005G036082P03AtanH2 q11EdgeS005G036082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_29b79639104414e7 : q11EdgeS005G036082P03AtanH1 = N3.frac (37642881877195834993449247724310483590750460696393327212720852613194044055929996396454122822523) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G036082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P03AtanH1_exact : hsum (-q11EdgeS005G036082P03AtanDown ^ 2) 1 5 = q11EdgeS005G036082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G036082P03AtanDown = N3.frac (2271969913) (274877906944) := by simp only [q11EdgeS005G036082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2271969913 : Int) * (2271969913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5161847285577227569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P03AtanDown ^ 2) = (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) := pow_two q11EdgeS005G036082P03AtanDown
  have hBridge8 : (q11EdgeS005G036082P03AtanDown ^ 2) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P03AtanDown ^ 2)) = N3.frac (-5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P03AtanH1 = N3.frac (37642881877195834993449247724310483590750460696393327212720852613194044055929996396454122822523) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_29b79639104414e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P03AtanH2 = N3.frac (298917302295846105003923634837889611349883208279543501115757884600719253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cac4e173d8800ddd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5161847285577227569 : Int) * (298917302295846105003923634837889611349883208279543501115757884600719253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-1542965465467880791628597494824825480675218553174699035022890874922363696465933815060685957 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P03AtanDown ^ 2)) * q11EdgeS005G036082P03AtanH2) = N3.frac (-1542965465467880791628597494824825480675218553174699035022890874922363696465933815060685957) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-1542965465467880791628597494824825480675218553174699035022890874922363696465933815060685957 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37642881877195834993449247724310483590750460696393327212720852613194044055929996396454122822523 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082P03AtanDown ^ 2)) * q11EdgeS005G036082P03AtanH2)) = N3.frac (37642881877195834993449247724310483590750460696393327212720852613194044055929996396454122822523) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37642881877195834993449247724310483590750460696393327212720852613194044055929996396454122822523 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37642881877195834993449247724310483590750460696393327212720852613194044055929996396454122822523 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082P03AtanDown ^ 2)) * q11EdgeS005G036082P03AtanH2)) = q11EdgeS005G036082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P03AtanDown ^ 2) 1 4 q11EdgeS005G036082P03AtanH2 q11EdgeS005G036082P03AtanH1 q11EdgeS005G036082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ada8af2b5a28dd5f : q11EdgeS005G036082P03AtanH0 = N3.frac (8532802660099040296875709249786830146324172300920870813642873781439104999904746879098977255954141942604248446781083253) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G036082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P03AtanH0_exact : hsum (-q11EdgeS005G036082P03AtanDown ^ 2) 0 6 = q11EdgeS005G036082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G036082P03AtanDown = N3.frac (2271969913) (274877906944) := by simp only [q11EdgeS005G036082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2271969913 : Int) * (2271969913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5161847285577227569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P03AtanDown ^ 2) = (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) := pow_two q11EdgeS005G036082P03AtanDown
  have hBridge8 : (q11EdgeS005G036082P03AtanDown ^ 2) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P03AtanDown ^ 2)) = N3.frac (-5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P03AtanH0 = N3.frac (8532802660099040296875709249786830146324172300920870813642873781439104999904746879098977255954141942604248446781083253) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ada8af2b5a28dd5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P03AtanH1 = N3.frac (37642881877195834993449247724310483590750460696393327212720852613194044055929996396454122822523) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_29b79639104414e7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5161847285577227569 : Int) * (37642881877195834993449247724310483590750460696393327212720852613194044055929996396454122822523 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-194306807639107533470371900521218338408734839302480384678508917859121235117793935424779869372600857936927369736587 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P03AtanDown ^ 2)) * q11EdgeS005G036082P03AtanH1) = N3.frac (-194306807639107533470371900521218338408734839302480384678508917859121235117793935424779869372600857936927369736587) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-194306807639107533470371900521218338408734839302480384678508917859121235117793935424779869372600857936927369736587 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532802660099040296875709249786830146324172300920870813642873781439104999904746879098977255954141942604248446781083253 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082P03AtanDown ^ 2)) * q11EdgeS005G036082P03AtanH1)) = N3.frac (8532802660099040296875709249786830146324172300920870813642873781439104999904746879098977255954141942604248446781083253) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532802660099040296875709249786830146324172300920870813642873781439104999904746879098977255954141942604248446781083253 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532802660099040296875709249786830146324172300920870813642873781439104999904746879098977255954141942604248446781083253 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082P03AtanDown ^ 2)) * q11EdgeS005G036082P03AtanH1)) = q11EdgeS005G036082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P03AtanDown ^ 2) 0 5 q11EdgeS005G036082P03AtanH1 q11EdgeS005G036082P03AtanH0 q11EdgeS005G036082P03AtanH1_exact hBridge33
theorem q11EdgeS005G036082P03AtanP0_exact : (q11EdgeS005G036082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G036082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G036082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ca767995a076d9df : q11EdgeS005G036082P03AtanP1 = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G036082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P03AtanP1_exact : (q11EdgeS005G036082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G036082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G036082P03AtanP1 = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ca767995a076d9df
  have hBridge2 : q11EdgeS005G036082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P03AtanDown = N3.frac (2271969913) (274877906944) := by simp only [q11EdgeS005G036082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2271969913 : Int) * (2271969913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5161847285577227569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P03AtanDown ^ 2) = (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) := pow_two q11EdgeS005G036082P03AtanDown
  have hBridge10 : (q11EdgeS005G036082P03AtanDown ^ 2) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5161847285577227569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5161847285577227569 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P03AtanP0 * (q11EdgeS005G036082P03AtanDown ^ 2)) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5161847285577227569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (5161847285577227569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P03AtanP0 * (q11EdgeS005G036082P03AtanDown ^ 2)) = q11EdgeS005G036082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P03AtanDown ^ 2) 0 q11EdgeS005G036082P03AtanP0 q11EdgeS005G036082P03AtanP1 q11EdgeS005G036082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_75edbdc3205feb28 : q11EdgeS005G036082P03AtanP2 = N3.frac (26644667399620992345072791996413649761) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G036082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P03AtanP2_exact : (q11EdgeS005G036082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G036082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G036082P03AtanP2 = N3.frac (26644667399620992345072791996413649761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_75edbdc3205feb28
  have hBridge2 : q11EdgeS005G036082P03AtanP1 = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ca767995a076d9df
  have hBridge3 : q11EdgeS005G036082P03AtanDown = N3.frac (2271969913) (274877906944) := by simp only [q11EdgeS005G036082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2271969913 : Int) * (2271969913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5161847285577227569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P03AtanDown ^ 2) = (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) := pow_two q11EdgeS005G036082P03AtanDown
  have hBridge10 : (q11EdgeS005G036082P03AtanDown ^ 2) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5161847285577227569 : Int) * (5161847285577227569 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (26644667399620992345072791996413649761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P03AtanP1 * (q11EdgeS005G036082P03AtanDown ^ 2)) = N3.frac (26644667399620992345072791996413649761) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26644667399620992345072791996413649761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (26644667399620992345072791996413649761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P03AtanP1 * (q11EdgeS005G036082P03AtanDown ^ 2)) = q11EdgeS005G036082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P03AtanDown ^ 2) 1 q11EdgeS005G036082P03AtanP1 q11EdgeS005G036082P03AtanP2 q11EdgeS005G036082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e39ba7ae1a62617a : q11EdgeS005G036082P03AtanP3 = N3.frac (137535704091841665955316551426771504607891256654959461009) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G036082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P03AtanP3_exact : (q11EdgeS005G036082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G036082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G036082P03AtanP3 = N3.frac (137535704091841665955316551426771504607891256654959461009) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e39ba7ae1a62617a
  have hBridge2 : q11EdgeS005G036082P03AtanP2 = N3.frac (26644667399620992345072791996413649761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_75edbdc3205feb28
  have hBridge3 : q11EdgeS005G036082P03AtanDown = N3.frac (2271969913) (274877906944) := by simp only [q11EdgeS005G036082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2271969913 : Int) * (2271969913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5161847285577227569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P03AtanDown ^ 2) = (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) := pow_two q11EdgeS005G036082P03AtanDown
  have hBridge10 : (q11EdgeS005G036082P03AtanDown ^ 2) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26644667399620992345072791996413649761 : Int) * (5161847285577227569 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (137535704091841665955316551426771504607891256654959461009 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P03AtanP2 * (q11EdgeS005G036082P03AtanDown ^ 2)) = N3.frac (137535704091841665955316551426771504607891256654959461009) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137535704091841665955316551426771504607891256654959461009 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (137535704091841665955316551426771504607891256654959461009 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P03AtanP2 * (q11EdgeS005G036082P03AtanDown ^ 2)) = q11EdgeS005G036082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P03AtanDown ^ 2) 2 q11EdgeS005G036082P03AtanP2 q11EdgeS005G036082P03AtanP3 q11EdgeS005G036082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9d1f77fed674db7b : q11EdgeS005G036082P03AtanP4 = N3.frac (709938300836425694184964789870140802981147269862926043889667332036775357121) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G036082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P03AtanP4_exact : (q11EdgeS005G036082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G036082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G036082P03AtanP4 = N3.frac (709938300836425694184964789870140802981147269862926043889667332036775357121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9d1f77fed674db7b
  have hBridge2 : q11EdgeS005G036082P03AtanP3 = N3.frac (137535704091841665955316551426771504607891256654959461009) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e39ba7ae1a62617a
  have hBridge3 : q11EdgeS005G036082P03AtanDown = N3.frac (2271969913) (274877906944) := by simp only [q11EdgeS005G036082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2271969913 : Int) * (2271969913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5161847285577227569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P03AtanDown ^ 2) = (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) := pow_two q11EdgeS005G036082P03AtanDown
  have hBridge10 : (q11EdgeS005G036082P03AtanDown ^ 2) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137535704091841665955316551426771504607891256654959461009 : Int) * (5161847285577227569 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (709938300836425694184964789870140802981147269862926043889667332036775357121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P03AtanP3 * (q11EdgeS005G036082P03AtanDown ^ 2)) = N3.frac (709938300836425694184964789870140802981147269862926043889667332036775357121) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (709938300836425694184964789870140802981147269862926043889667332036775357121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (709938300836425694184964789870140802981147269862926043889667332036775357121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P03AtanP3 * (q11EdgeS005G036082P03AtanDown ^ 2)) = q11EdgeS005G036082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P03AtanDown ^ 2) 3 q11EdgeS005G036082P03AtanP3 q11EdgeS005G036082P03AtanP4 q11EdgeS005G036082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9ed1323abeb7d3e8 : q11EdgeS005G036082P03AtanP5 = N3.frac (3664593091099813158164701458515306468443292142519622713221633920968442375600242924475061668849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G036082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P03AtanP5_exact : (q11EdgeS005G036082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G036082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G036082P03AtanP5 = N3.frac (3664593091099813158164701458515306468443292142519622713221633920968442375600242924475061668849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9ed1323abeb7d3e8
  have hBridge2 : q11EdgeS005G036082P03AtanP4 = N3.frac (709938300836425694184964789870140802981147269862926043889667332036775357121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9d1f77fed674db7b
  have hBridge3 : q11EdgeS005G036082P03AtanDown = N3.frac (2271969913) (274877906944) := by simp only [q11EdgeS005G036082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2271969913 : Int) * (2271969913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5161847285577227569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P03AtanDown ^ 2) = (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) := pow_two q11EdgeS005G036082P03AtanDown
  have hBridge10 : (q11EdgeS005G036082P03AtanDown ^ 2) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (709938300836425694184964789870140802981147269862926043889667332036775357121 : Int) * (5161847285577227569 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (3664593091099813158164701458515306468443292142519622713221633920968442375600242924475061668849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P03AtanP4 * (q11EdgeS005G036082P03AtanDown ^ 2)) = N3.frac (3664593091099813158164701458515306468443292142519622713221633920968442375600242924475061668849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3664593091099813158164701458515306468443292142519622713221633920968442375600242924475061668849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (3664593091099813158164701458515306468443292142519622713221633920968442375600242924475061668849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P03AtanP4 * (q11EdgeS005G036082P03AtanDown ^ 2)) = q11EdgeS005G036082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P03AtanDown ^ 2) 4 q11EdgeS005G036082P03AtanP4 q11EdgeS005G036082P03AtanP5 q11EdgeS005G036082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c71d7d117d58777a : q11EdgeS005G036082P03AtanP6 = N3.frac (18916069900038632375829480492114397949586490424396244299250828011764966753579616303226370264659970173199791298081) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G036082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P03AtanP6_exact : (q11EdgeS005G036082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G036082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G036082P03AtanP6 = N3.frac (18916069900038632375829480492114397949586490424396244299250828011764966753579616303226370264659970173199791298081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c71d7d117d58777a
  have hBridge2 : q11EdgeS005G036082P03AtanP5 = N3.frac (3664593091099813158164701458515306468443292142519622713221633920968442375600242924475061668849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9ed1323abeb7d3e8
  have hBridge3 : q11EdgeS005G036082P03AtanDown = N3.frac (2271969913) (274877906944) := by simp only [q11EdgeS005G036082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2271969913 : Int) * (2271969913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (5161847285577227569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P03AtanDown ^ 2) = (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanDown) := pow_two q11EdgeS005G036082P03AtanDown
  have hBridge10 : (q11EdgeS005G036082P03AtanDown ^ 2) = N3.frac (5161847285577227569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3664593091099813158164701458515306468443292142519622713221633920968442375600242924475061668849 : Int) * (5161847285577227569 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (18916069900038632375829480492114397949586490424396244299250828011764966753579616303226370264659970173199791298081 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P03AtanP5 * (q11EdgeS005G036082P03AtanDown ^ 2)) = N3.frac (18916069900038632375829480492114397949586490424396244299250828011764966753579616303226370264659970173199791298081) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18916069900038632375829480492114397949586490424396244299250828011764966753579616303226370264659970173199791298081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (18916069900038632375829480492114397949586490424396244299250828011764966753579616303226370264659970173199791298081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P03AtanP5 * (q11EdgeS005G036082P03AtanDown ^ 2)) = q11EdgeS005G036082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P03AtanDown ^ 2) 5 q11EdgeS005G036082P03AtanP5 q11EdgeS005G036082P03AtanP6 q11EdgeS005G036082P03AtanP5_exact hBridge19
def q11EdgeS005G036082P03AtanSeries : QI := ⟨((19042207809610306157426528221077665475700891730962418139770683223962914860589373169680370758040267428515927866565731956580189711216988622432820650277407 : Rat) / (45045 * 2 ^ 494)), ((19042207811705694978923847711533319972677405991137200254444055769883138781954971450599575666897445511434363481180707636540187254540177490912300463850977 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G036082P03AtanShifted : QI := ⟨((55642091876179068305868731888034480296773253940184205480074267504623144506715991770431018187467210667395012953306048572519923263693604718998419120980764853492427934191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((55642091876378900156502842170775259978092230182187623185017526751072188909929176856279900695573675601678826313569454534860700219992158624455538899838781724497984468497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G036082P03AtanPositive : QI := ⟨((289489260346488364143679152086576473124250745165032180116790447925307628131597582598456301480339887046120975900305795900167215249709907788218407897690303913779023464943 : Rat) / (4295825958251953125 * 2 ^ 494)), ((289489260346688195995411849583762439290433659275910857011127813447821857108954913975292097035127104655079157920041819017514979738136303579053070286427020322375375631889 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G036082P03AtanValue : QI := ⟨((-362166066201 : Rat) / 274877906944), ((-724332132401 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6be4af659bab50d0 : q11EdgeS005G036082P03AtanSeries.lo = N3.frac (19042207809610306157426528221077665475700891730962418139770683223962914860589373169680370758040267428515927866565731956580189711216988622432820650277407) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G036082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a88bba1798e637f6 : q11EdgeS005G036082P03AtanSeries.hi = N3.frac (19042207811705694978923847711533319972677405991137200254444055769883138781954971450599575666897445511434363481180707636540187254540177490912300463850977) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G036082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P03AtanSeries_exact : atser q11EdgeS005G036082P03AtanRatio = q11EdgeS005G036082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G036082P03AtanRatio q11EdgeS005G036082P03AtanDown q11EdgeS005G036082P03AtanUp q11EdgeS005G036082P03AtanH0 q11EdgeS005G036082P03AtanP6 q11EdgeS005G036082P03AtanSeries
    q11EdgeS005G036082P03AtanDown_exact q11EdgeS005G036082P03AtanUp_exact q11EdgeS005G036082P03AtanH0_exact q11EdgeS005G036082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P03AtanDown = N3.frac (2271969913) (274877906944) := by simp only [q11EdgeS005G036082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082P03AtanUp = N3.frac (9087879653) (1099511627776) := by simp only [q11EdgeS005G036082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082P03AtanH0 = N3.frac (8532802660099040296875709249786830146324172300920870813642873781439104999904746879098977255954141942604248446781083253) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ada8af2b5a28dd5f
  have hBridge7 : q11EdgeS005G036082P03AtanP6 = N3.frac (18916069900038632375829480492114397949586490424396244299250828011764966753579616303226370264659970173199791298081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c71d7d117d58777a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (2271969913 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G036082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2271969913 : Int) * (8532802660099040296875709249786830146324172300920870813642873781439104999904746879098977255954141942604248446781083253 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (19386270917311385154676199316051479756089907012320200682356439158286184401431452775193524874599110601328225337063602848364166989 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanH0) = N3.frac (19386270917311385154676199316051479756089907012320200682356439158286184401431452775193524874599110601328225337063602848364166989) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2271969913 : Int) * (18916069900038632375829480492114397949586490424396244299250828011764966753579616303226370264659970173199791298081 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (42976741685092690295552288096504345895569397035490868238095649683067614491578173291014598069505299408987324767119246636953 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanP6) = N3.frac (42976741685092690295552288096504345895569397035490868238095649683067614491578173291014598069505299408987324767119246636953) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (42976741685092690295552288096504345895569397035490868238095649683067614491578173291014598069505299408987324767119246636953 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (42976741685092690295552288096504345895569397035490868238095649683067614491578173291014598069505299408987324767119246636953 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanP6) / (13 : Rat)) = N3.frac (42976741685092690295552288096504345895569397035490868238095649683067614491578173291014598069505299408987324767119246636953) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((19386270917311385154676199316051479756089907012320200682356439158286184401431452775193524874599110601328225337063602848364166989 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (42976741685092690295552288096504345895569397035490868238095649683067614491578173291014598069505299408987324767119246636953 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (19042207809610306157426528221077665475700891730962418139770683223962914860589373169680370758040267428515927866565731956580189711216988622432820650277407 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanH0) - ((q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanP6) / (13 : Rat))) = N3.frac (19042207809610306157426528221077665475700891730962418139770683223962914860589373169680370758040267428515927866565731956580189711216988622432820650277407) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((19386270917311385154676199316051479756089907012320200682356439158286184401431452775193524874599110601328225337063602848364166989 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (42976741685092690295552288096504345895569397035490868238095649683067614491578173291014598069505299408987324767119246636953 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (19042207809610306157426528518906485353393235479139774648545800280258836316541090059683223061698835855152668773296896578251914615499149258569199844361697 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanH0) + ((q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanP6) / (13 : Rat))) = N3.frac (19042207809610306157426528518906485353393235479139774648545800280258836316541090059683223061698835855152668773296896578251914615499149258569199844361697) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((9087879653 : Int) * 274877906944 - (2271969913 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G036082P03AtanUp - q11EdgeS005G036082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((19042207809610306157426528518906485353393235479139774648545800280258836316541090059683223061698835855152668773296896578251914615499149258569199844361697 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (19042207811705694978923847711533319972677405991137200254444055769883138781954971450599575666897445511434363481180707636540187254540177490912300463850977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanH0) + ((q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G036082P03AtanUp - q11EdgeS005G036082P03AtanDown)) = N3.frac (19042207811705694978923847711533319972677405991137200254444055769883138781954971450599575666897445511434363481180707636540187254540177490912300463850977) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G036082P03AtanSeries.lo = N3.frac (19042207809610306157426528221077665475700891730962418139770683223962914860589373169680370758040267428515927866565731956580189711216988622432820650277407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6be4af659bab50d0
  have hBridge52 : q11EdgeS005G036082P03AtanSeries.hi = N3.frac (19042207811705694978923847711533319972677405991137200254444055769883138781954971450599575666897445511434363481180707636540187254540177490912300463850977) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a88bba1798e637f6
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (19042207809610306157426528221077665475700891730962418139770683223962914860589373169680370758040267428515927866565731956580189711216988622432820650277407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (19042207809610306157426528221077665475700891730962418139770683223962914860589373169680370758040267428515927866565731956580189711216988622432820650277407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanH0) - ((q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanP6) / (13 : Rat))) = q11EdgeS005G036082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (19042207811705694978923847711533319972677405991137200254444055769883138781954971450599575666897445511434363481180707636540187254540177490912300463850977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (19042207811705694978923847711533319972677405991137200254444055769883138781954971450599575666897445511434363481180707636540187254540177490912300463850977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanH0) + ((q11EdgeS005G036082P03AtanDown * q11EdgeS005G036082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G036082P03AtanUp - q11EdgeS005G036082P03AtanDown)) = q11EdgeS005G036082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_23b702f690ec9c38 : q11EdgeS005G036082P03AtanShifted.lo = N3.frac (55642091876179068305868731888034480296773253940184205480074267504623144506715991770431018187467210667395012953306048572519923263693604718998419120980764853492427934191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G036082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef6a1d300fb41712 : q11EdgeS005G036082P03AtanShifted.hi = N3.frac (55642091876378900156502842170775259978092230182187623185017526751072188909929176856279900695573675601678826313569454534860700219992158624455538899838781724497984468497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G036082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P03AtanShifted_exact : atanS q11EdgeS005G036082P03AtanReduced = q11EdgeS005G036082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G036082P03AtanReduced q11EdgeS005G036082P03AtanRatio q11EdgeS005G036082P03AtanIndex q11EdgeS005G036082P03AtanSeries q11EdgeS005G036082P03AtanShifted
    q11EdgeS005G036082P03AtanIndex_exact q11EdgeS005G036082P03AtanRatio_exact q11EdgeS005G036082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082P03AtanSeries.lo = N3.frac (19042207809610306157426528221077665475700891730962418139770683223962914860589373169680370758040267428515927866565731956580189711216988622432820650277407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6be4af659bab50d0
  have hBridge9 : q11EdgeS005G036082P03AtanSeries.hi = N3.frac (19042207811705694978923847711533319972677405991137200254444055769883138781954971450599575666897445511434363481180707636540187254540177490912300463850977) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a88bba1798e637f6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (19042207809610306157426528221077665475700891730962418139770683223962914860589373169680370758040267428515927866565731956580189711216988622432820650277407 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (55642091876179068305868731888034480296773253940184205480074267504623144506715991770431018187467210667395012953306048572519923263693604718998419120980764853492427934191 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G036082P03AtanSeries.lo) = N3.frac (55642091876179068305868731888034480296773253940184205480074267504623144506715991770431018187467210667395012953306048572519923263693604718998419120980764853492427934191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (19042207811705694978923847711533319972677405991137200254444055769883138781954971450599575666897445511434363481180707636540187254540177490912300463850977 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (55642091876378900156502842170775259978092230182187623185017526751072188909929176856279900695573675601678826313569454534860700219992158624455538899838781724497984468497 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G036082P03AtanSeries.hi) = N3.frac (55642091876378900156502842170775259978092230182187623185017526751072188909929176856279900695573675601678826313569454534860700219992158624455538899838781724497984468497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G036082P03AtanShifted.lo = N3.frac (55642091876179068305868731888034480296773253940184205480074267504623144506715991770431018187467210667395012953306048572519923263693604718998419120980764853492427934191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_23b702f690ec9c38
  have hBridge21 : q11EdgeS005G036082P03AtanShifted.hi = N3.frac (55642091876378900156502842170775259978092230182187623185017526751072188909929176856279900695573675601678826313569454534860700219992158624455538899838781724497984468497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ef6a1d300fb41712
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (55642091876179068305868731888034480296773253940184205480074267504623144506715991770431018187467210667395012953306048572519923263693604718998419120980764853492427934191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (55642091876179068305868731888034480296773253940184205480074267504623144506715991770431018187467210667395012953306048572519923263693604718998419120980764853492427934191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G036082P03AtanSeries.lo) = q11EdgeS005G036082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (55642091876378900156502842170775259978092230182187623185017526751072188909929176856279900695573675601678826313569454534860700219992158624455538899838781724497984468497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (55642091876378900156502842170775259978092230182187623185017526751072188909929176856279900695573675601678826313569454534860700219992158624455538899838781724497984468497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G036082P03AtanSeries.hi) = q11EdgeS005G036082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G036082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7d6c208c19662421 : q11EdgeS005G036082P03AtanPositive.lo = N3.frac (289489260346488364143679152086576473124250745165032180116790447925307628131597582598456301480339887046120975900305795900167215249709907788218407897690303913779023464943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G036082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da22ba25c2f5d624 : q11EdgeS005G036082P03AtanPositive.hi = N3.frac (289489260346688195995411849583762439290433659275910857011127813447821857108954913975292097035127104655079157920041819017514979738136303579053070286427020322375375631889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G036082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P03AtanPositive_exact : atanP q11EdgeS005G036082P03AtanMagnitude = q11EdgeS005G036082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G036082P03AtanMagnitude q11EdgeS005G036082P03AtanReduced q11EdgeS005G036082P03AtanShifted q11EdgeS005G036082P03AtanPositive
    q11EdgeS005G036082P03AtanReduced_exact q11EdgeS005G036082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P03AtanMagnitude = N3.frac (128440775280438520304049) (33240491739612500000000) := by simp only [q11EdgeS005G036082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (33240491739612500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 33240491739612500000000 < (128440775280438520304049 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G036082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G036082P03AtanShifted.lo = N3.frac (55642091876179068305868731888034480296773253940184205480074267504623144506715991770431018187467210667395012953306048572519923263693604718998419120980764853492427934191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_23b702f690ec9c38
  have hBridge24 : q11EdgeS005G036082P03AtanShifted.hi = N3.frac (55642091876378900156502842170775259978092230182187623185017526751072188909929176856279900695573675601678826313569454534860700219992158624455538899838781724497984468497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ef6a1d300fb41712
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (55642091876378900156502842170775259978092230182187623185017526751072188909929176856279900695573675601678826313569454534860700219992158624455538899838781724497984468497 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (289489260346488364143679152086576473124250745165032180116790447925307628131597582598456301480339887046120975900305795900167215249709907788218407897690303913779023464943 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082P03AtanShifted.hi) = N3.frac (289489260346488364143679152086576473124250745165032180116790447925307628131597582598456301480339887046120975900305795900167215249709907788218407897690303913779023464943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (55642091876179068305868731888034480296773253940184205480074267504623144506715991770431018187467210667395012953306048572519923263693604718998419120980764853492427934191 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (289489260346688195995411849583762439290433659275910857011127813447821857108954913975292097035127104655079157920041819017514979738136303579053070286427020322375375631889 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082P03AtanShifted.lo) = N3.frac (289489260346688195995411849583762439290433659275910857011127813447821857108954913975292097035127104655079157920041819017514979738136303579053070286427020322375375631889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G036082P03AtanPositive.lo = N3.frac (289489260346488364143679152086576473124250745165032180116790447925307628131597582598456301480339887046120975900305795900167215249709907788218407897690303913779023464943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7d6c208c19662421
  have hBridge46 : q11EdgeS005G036082P03AtanPositive.hi = N3.frac (289489260346688195995411849583762439290433659275910857011127813447821857108954913975292097035127104655079157920041819017514979738136303579053070286427020322375375631889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da22ba25c2f5d624
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (289489260346488364143679152086576473124250745165032180116790447925307628131597582598456301480339887046120975900305795900167215249709907788218407897690303913779023464943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (289489260346488364143679152086576473124250745165032180116790447925307628131597582598456301480339887046120975900305795900167215249709907788218407897690303913779023464943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082P03AtanShifted.hi) = q11EdgeS005G036082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (289489260346688195995411849583762439290433659275910857011127813447821857108954913975292097035127104655079157920041819017514979738136303579053070286427020322375375631889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (289489260346688195995411849583762439290433659275910857011127813447821857108954913975292097035127104655079157920041819017514979738136303579053070286427020322375375631889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082P03AtanShifted.lo) = q11EdgeS005G036082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G036082P03AtanValue_exact : atanI q11EdgeS005G036082P03AtanArgument = q11EdgeS005G036082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G036082P03AtanArgument q11EdgeS005G036082P03AtanMagnitude q11EdgeS005G036082P03AtanPositive q11EdgeS005G036082P03AtanValue
    q11EdgeS005G036082P03AtanMagnitude_exact q11EdgeS005G036082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P03AtanArgument = N3.frac (-128440775280438520304049) (33240491739612500000000) := by simp only [q11EdgeS005G036082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (33240491739612500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-128440775280438520304049 : Int) * 1 < (0 : Int) * 33240491739612500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G036082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082P03AtanPositive.lo = N3.frac (289489260346488364143679152086576473124250745165032180116790447925307628131597582598456301480339887046120975900305795900167215249709907788218407897690303913779023464943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7d6c208c19662421
  have hBridge10 : q11EdgeS005G036082P03AtanPositive.hi = N3.frac (289489260346688195995411849583762439290433659275910857011127813447821857108954913975292097035127104655079157920041819017514979738136303579053070286427020322375375631889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da22ba25c2f5d624
  have hBridge11 : (-q11EdgeS005G036082P03AtanPositive.hi) = N3.frac (-289489260346688195995411849583762439290433659275910857011127813447821857108954913975292097035127104655079157920041819017514979738136303579053070286427020322375375631889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (289489260346688195995411849583762439290433659275910857011127813447821857108954913975292097035127104655079157920041819017514979738136303579053070286427020322375375631889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1448664264804 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (-289489260346688195995411849583762439290433659275910857011127813447821857108954913975292097035127104655079157920041819017514979738136303579053070286427020322375375631889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4685100778517993940873914998501389925666719241978520953695119511366339732708179390445955227148191758336041983112156080025275952607303848021446827618464082281036251136 rfl
  have hInt14 : (-289489260346688195995411849583762439290433659275910857011127813447821857108954913975292097035127104655079157920041819017514979738136303579053070286427020322375375631889 : Int) * 1099511627776 < ((-1448664264804 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 215032342110519303031913658776550447953154535971058393875134138686016269603442355544427776667375239243061464442456220995483246023132603670137679700381535917718963748863 rfl
  have hBridge15 : (rdn (-q11EdgeS005G036082P03AtanPositive.hi)) = N3.frac (-1448664264804) 1099511627776 := root129_rdn_cert (-1448664264804 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G036082P03AtanPositive.lo) = N3.frac (-289489260346488364143679152086576473124250745165032180116790447925307628131597582598456301480339887046120975900305795900167215249709907788218407897690303913779023464943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (289489260346488364143679152086576473124250745165032180116790447925307628131597582598456301480339887046120975900305795900167215249709907788218407897690303913779023464943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1448664264802 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-289489260346488364143679152086576473124250745165032180116790447925307628131597582598456301480339887046120975900305795900167215249709907788218407897690303913779023464943 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4685102469591208142429179986487570658259245770978728683986540329730999348722475163610845876166112790588671137350175548911102722321861053173867012682354496822398943231 rfl
  have hInt19 : (-289489260346488364143679152086576473124250745165032180116790447925307628131597582598456301480339887046120975900305795900167215249709907788218407897690303913779023464943 : Int) * 1099511627776 ≤ (-1448664264802 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 215032340419446088830358393788564267220562009442058186144842717867651609987428059771262886018357318210808835288218201526597419253418046464985259515317645503177601056768 rfl
  have hBridge20 : (rup (-q11EdgeS005G036082P03AtanPositive.lo)) = N3.frac (-1448664264802) 1099511627776 := root129_rup_cert (-1448664264802 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G036082P03AtanValue.lo = N3.frac (-362166066201) (274877906944) := by simp only [q11EdgeS005G036082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G036082P03AtanValue.hi = N3.frac (-724332132401) (549755813888) := by simp only [q11EdgeS005G036082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1448664264804 : Int) * 274877906944 = (-362166066201 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G036082P03AtanPositive.hi)) = q11EdgeS005G036082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1448664264802 : Int) * 549755813888 = (-724332132401 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G036082P03AtanPositive.lo)) = q11EdgeS005G036082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G036082P03 : EV := ⟨⟨((753318621871 : Rat) / 1099511627776), ((753318621873 : Rat) / 1099511627776)⟩, ⟨((-135677475791 : Rat) / 549755813888), ((-271354951581 : Rat) / 1099511627776)⟩, ⟨((-362166066201 : Rat) / 274877906944), ((-724332132401 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G036082P03AtU_exact : edge q11EdgeS005G036082P03U q11EdgeS005G036082Y = q11EdgeS005G036082P03 := by
  refine q11Edge082_exact q11EdgeS005G036082P03U q11EdgeS005G036082Y q11EdgeS005G036082P03LogArgument q11EdgeS005G036082P03AtanArgument q11EdgeS005G036082P03LogValue q11EdgeS005G036082P03AtanValue q11EdgeS005G036082P03
    q11EdgeS005G036082P03LogArgument_exact q11EdgeS005G036082P03AtanArgument_exact q11EdgeS005G036082P03LogValue_exact q11EdgeS005G036082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P03U = N3.frac (-128440775280438520304049) (169809759133692621651250) := by simp only [q11EdgeS005G036082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (169809759133692621651250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-128440775280438520304049 : Int) * 1 < (0 : Int) * 169809759133692621651250 := by decide +kernel
  have hBridge19 : q11EdgeS005G036082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (135847807306954097321 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 135847807306954097321 ≤ (26592393391690000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G036082P03LogValue.lo = N3.frac (-135677475791) (274877906944) := by simp only [q11EdgeS005G036082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G036082P03LogValue.hi = N3.frac (-271354951581) (549755813888) := by simp only [q11EdgeS005G036082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-135677475791 : Int) * (549755813888 : Int) = (-135677475791 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P03LogValue.lo) = N3.frac (-135677475791) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-271354951581 : Int) * (1099511627776 : Int) = (-271354951581 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P03LogValue.hi) = N3.frac (-271354951581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G036082P03AtanValue.lo = N3.frac (-362166066201) (274877906944) := by simp only [q11EdgeS005G036082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G036082P03AtanValue.hi = N3.frac (-724332132401) (549755813888) := by simp only [q11EdgeS005G036082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-271354951581 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1370866579357 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1370866579357) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (169809759133692621651250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (186707804677336858037406788485120000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-128440775280438520304049 : Int) * (-1370866579357 : Int) * (186707804677336858037406788485120000 : Int) = (176075166258655876724150244226916493 : Int) * 169809759133692621651250 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P03LogValue.hi) - (1 : Rat))) = N3.frac (176075166258655876724150244226916493) (186707804677336858037406788485120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (291730944808338840683448107008 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (26592393391690000000 : Int) * (-362166066201 : Int) * (291730944808338840683448107008 : Int) = (-75241113324514339556794453125 : Int) * 135847807306954097321 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G036082Y * q11EdgeS005G036082P03AtanValue.lo) = N3.frac (-75241113324514339556794453125) (291730944808338840683448107008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (186707804677336858037406788485120000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (291730944808338840683448107008 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (186707804677336858037406788485120000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((176075166258655876724150244226916493 : Int) * 291730944808338840683448107008 + (-75241113324514339556794453125 : Int) * 186707804677336858037406788485120000) * (186707804677336858037406788485120000 : Int) = (127920853730966699407801794226916493 : Int) * 186707804677336858037406788485120000 * 291730944808338840683448107008 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P03AtanValue.lo)) = N3.frac (127920853730966699407801794226916493) (186707804677336858037406788485120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-135677475791 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-685433289679 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P03LogValue.lo) - (1 : Rat)) = N3.frac (-685433289679) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (169809759133692621651250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (93353902338668429018703394242560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-128440775280438520304049 : Int) * (-685433289679 : Int) * (93353902338668429018703394242560000 : Int) = (88037583129392158749715341373610271 : Int) * 169809759133692621651250 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P03LogValue.lo) - (1 : Rat))) = N3.frac (88037583129392158749715341373610271) (93353902338668429018703394242560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (26592393391690000000 : Int) * (-724332132401 : Int) * (583461889616677681366896214016 : Int) = (-150482226648820926040216328125 : Int) * 135847807306954097321 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G036082Y * q11EdgeS005G036082P03AtanValue.hi) = N3.frac (-150482226648820926040216328125) (583461889616677681366896214016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (93353902338668429018703394242560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (93353902338668429018703394242560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((88037583129392158749715341373610271 : Int) * 583461889616677681366896214016 + (-150482226648820926040216328125 : Int) * 93353902338668429018703394242560000) * (93353902338668429018703394242560000 : Int) = (63960426865580810583280728873610271 : Int) * 93353902338668429018703394242560000 * 583461889616677681366896214016 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P03AtanValue.hi)) = N3.frac (63960426865580810583280728873610271) (93353902338668429018703394242560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (186707804677336858037406788485120000 : Nat) := by decide +kernel
  have hInt79 : (753318621871 : Int) * 186707804677336858037406788485120000 ≤ (127920853730966699407801794226916493 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (127920853730966699407801794226916493 : Int) * 1099511627776 < ((753318621871 : Int)+1) * 186707804677336858037406788485120000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P03AtanValue.lo))) = N3.frac (753318621871) 1099511627776 := root129_rdn_cert (753318621871 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (93353902338668429018703394242560000 : Nat) := by decide +kernel
  have hInt83 : ((753318621873 : Int)-1) * 93353902338668429018703394242560000 < (63960426865580810583280728873610271 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (63960426865580810583280728873610271 : Int) * 1099511627776 ≤ (753318621873 : Int) * 93353902338668429018703394242560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P03AtanValue.hi))) = N3.frac (753318621873) 1099511627776 := root129_rup_cert (753318621873 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G036082P03.g.lo = N3.frac (753318621871) (1099511627776) := by simp only [q11EdgeS005G036082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (753318621871 : Int) * 1099511627776 = (753318621871 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P03AtanValue.lo))) = q11EdgeS005G036082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G036082P03.g.hi = N3.frac (753318621873) (1099511627776) := by simp only [q11EdgeS005G036082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (753318621873 : Int) * 1099511627776 = (753318621873 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P03AtanValue.hi))) = q11EdgeS005G036082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G036082P03.l.lo = N3.frac (-135677475791) (549755813888) := by simp only [q11EdgeS005G036082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-135677475791 : Int) * 549755813888 = (-135677475791 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P03LogValue.lo) = q11EdgeS005G036082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G036082P03.l.hi = N3.frac (-271354951581) (1099511627776) := by simp only [q11EdgeS005G036082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-271354951581 : Int) * 1099511627776 = (-271354951581 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P03LogValue.hi) = q11EdgeS005G036082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G036082P03.a.lo = N3.frac (-362166066201) (274877906944) := by simp only [q11EdgeS005G036082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-362166066201 : Int) * 274877906944 = (-362166066201 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G036082P03AtanValue.lo = q11EdgeS005G036082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G036082P03.a.hi = N3.frac (-724332132401) (549755813888) := by simp only [q11EdgeS005G036082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-724332132401 : Int) * 549755813888 = (-724332132401 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G036082P03AtanValue.hi = q11EdgeS005G036082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G036082P03_exact : edge (q11EdgeS005G036082X - pinnedEdge 3) q11EdgeS005G036082Y = q11EdgeS005G036082P03 := by
  rw [q11EdgeS005G036082P03U_exact]
  exact q11EdgeS005G036082P03AtU_exact

end Li2Lean.P0.Q11Data
end
