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

def q11EdgeS005G036082P05U : Rat := ((-341786430127723351433723 : Rat) / 339619518267385243302500)
def q11EdgeS005G036082P05LogArgument : Rat := ((121237684983818104030654986684242311119661640729 : Rat) / 115341417188170818972910424725937121106506250000)
def q11EdgeS005G036082P05AtanArgument : Rat := ((-341786430127723351433723 : Rat) / 66480983479225000000000)
theorem q11EdgeS005G036082P05U_exact : q11EdgeS005G036082X - pinnedEdge 5 = q11EdgeS005G036082P05U := by
  have hBridge1 : q11EdgeS005G036082X = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (339619518267385243302500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-89238703287522527088071 : Int) * 32 - (28 : Int) * 679239036534770486605000) * (339619518267385243302500 : Int) = (-341786430127723351433723 : Int) * 679239036534770486605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082X - pinnedEdge 5) = N3.frac (-341786430127723351433723) (339619518267385243302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G036082P05U = N3.frac (-341786430127723351433723) (339619518267385243302500) := by simp only [q11EdgeS005G036082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (339619518267385243302500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (339619518267385243302500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-341786430127723351433723 : Int) * 339619518267385243302500 = (-341786430127723351433723 : Int) * 339619518267385243302500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G036082X - pinnedEdge 5) = q11EdgeS005G036082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G036082P05LogArgument_exact : q11EdgeS005G036082P05U ^ 2 + q11EdgeS005G036082Y ^ 2 = q11EdgeS005G036082P05LogArgument := by
  have hBridge1 : q11EdgeS005G036082P05U = N3.frac (-341786430127723351433723) (339619518267385243302500) := by simp only [q11EdgeS005G036082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (339619518267385243302500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (339619518267385243302500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-341786430127723351433723 : Int) * (-341786430127723351433723 : Int) * (115341417188170818972910424725937121106506250000 : Int) = (116817963819453116644648386059242311119661640729 : Int) * 339619518267385243302500 * 339619518267385243302500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P05U * q11EdgeS005G036082P05U) = N3.frac (116817963819453116644648386059242311119661640729) (115341417188170818972910424725937121106506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P05U ^ 2) = (q11EdgeS005G036082P05U * q11EdgeS005G036082P05U) := pow_two q11EdgeS005G036082P05U
  have hBridge8 : (q11EdgeS005G036082P05U ^ 2) = N3.frac (116817963819453116644648386059242311119661640729) (115341417188170818972910424725937121106506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18454626750107331035665667956149939377041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26592393391690000000 : Int) * (26592393391690000000 : Int) * (18454626750107331035665667956149939377041 : Int) = (707155386298397981761056100000000000000 : Int) * 135847807306954097321 * 135847807306954097321 := by decide +kernel
  have hBridge14 : (q11EdgeS005G036082Y * q11EdgeS005G036082Y) = N3.frac (707155386298397981761056100000000000000) (18454626750107331035665667956149939377041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G036082Y ^ 2) = (q11EdgeS005G036082Y * q11EdgeS005G036082Y) := pow_two q11EdgeS005G036082Y
  have hBridge16 : (q11EdgeS005G036082Y ^ 2) = N3.frac (707155386298397981761056100000000000000) (18454626750107331035665667956149939377041) := hBridge15.trans hBridge14
  have hInt17 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18454626750107331035665667956149939377041 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((116817963819453116644648386059242311119661640729 : Int) * 18454626750107331035665667956149939377041 + (707155386298397981761056100000000000000 : Int) * 115341417188170818972910424725937121106506250000) * (115341417188170818972910424725937121106506250000 : Int) = (121237684983818104030654986684242311119661640729 : Int) * 115341417188170818972910424725937121106506250000 * 18454626750107331035665667956149939377041 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G036082P05U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = N3.frac (121237684983818104030654986684242311119661640729) (115341417188170818972910424725937121106506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082P05LogArgument = N3.frac (121237684983818104030654986684242311119661640729) (115341417188170818972910424725937121106506250000) := by simp only [q11EdgeS005G036082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (121237684983818104030654986684242311119661640729 : Int) * 115341417188170818972910424725937121106506250000 = (121237684983818104030654986684242311119661640729 : Int) * 115341417188170818972910424725937121106506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G036082P05U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = q11EdgeS005G036082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G036082P05AtanArgument_exact : q11EdgeS005G036082P05U / q11EdgeS005G036082Y = q11EdgeS005G036082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G036082P05U = N3.frac (-341786430127723351433723) (339619518267385243302500) := by simp only [q11EdgeS005G036082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (339619518267385243302500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (66480983479225000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (26592393391690000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-341786430127723351433723 : Int) * 135847807306954097321 * (66480983479225000000000 : Int) = (-341786430127723351433723 : Int) * 339619518267385243302500 * (26592393391690000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P05U / q11EdgeS005G036082Y) = N3.frac (-341786430127723351433723) (66480983479225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G036082P05AtanArgument = N3.frac (-341786430127723351433723) (66480983479225000000000) := by simp only [q11EdgeS005G036082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (66480983479225000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (66480983479225000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-341786430127723351433723 : Int) * 66480983479225000000000 = (-341786430127723351433723 : Int) * 66480983479225000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082P05U / q11EdgeS005G036082Y) = q11EdgeS005G036082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G036082P05LogK : Int := 0
def q11EdgeS005G036082P05LogDown : Rat := ((577859400439 : Rat) / 549755813888)
def q11EdgeS005G036082P05LogUp : Rat := ((1155718800879 : Rat) / 1099511627776)
def q11EdgeS005G036082P05LogY : Rat := ((28103586551 : Rat) / 1127615214327)
theorem q11EdgeS005G036082P05LogK_exact : logRed q11EdgeS005G036082P05LogArgument = q11EdgeS005G036082P05LogK := by
  have hBridge1 : q11EdgeS005G036082P05LogArgument = N3.frac (121237684983818104030654986684242311119661640729) (115341417188170818972910424725937121106506250000) := by simp only [q11EdgeS005G036082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (115341417188170818972910424725937121106506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-392159149027963976933975774556115222678050631 : Int) * 121237684983818104030654986684242311119661640729 + (412206374192622093902241312965569528176709647 : Int) * 115341417188170818972910424725937121106506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G036082P05LogArgument.num = (121237684983818104030654986684242311119661640729 : Int) ∧ q11EdgeS005G036082P05LogArgument.den = (115341417188170818972910424725937121106506250000 : Nat) := N3.canonical hInt2 (-392159149027963976933975774556115222678050631) (412206374192622093902241312965569528176709647) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 156 ≤ 121237684983818104030654986684242311119661640729 := by decide +kernel
  have hInt6 : (121237684983818104030654986684242311119661640729 : Nat) < 2 ^ (156 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 121237684983818104030654986684242311119661640729 = 156 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 156 ≤ 115341417188170818972910424725937121106506250000 := by decide +kernel
  have hInt9 : (115341417188170818972910424725937121106506250000 : Nat) < 2 ^ (156 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 115341417188170818972910424725937121106506250000 = 156 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (121237684983818104030654986684242311119661640729 : Int) * 1 * (115341417188170818972910424725937121106506250000 : Int) = (121237684983818104030654986684242311119661640729 : Int) * 115341417188170818972910424725937121106506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P05LogArgument / pow2z (0 : Int)) = N3.frac (121237684983818104030654986684242311119661640729) (115341417188170818972910424725937121106506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (115341417188170818972910424725937121106506250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (121237684983818104030654986684242311119661640729 : Int) * 3 ≤ (4 : Int) * 115341417188170818972910424725937121106506250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G036082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (115341417188170818972910424725937121106506250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 115341417188170818972910424725937121106506250000 ≤ (121237684983818104030654986684242311119661640729 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G036082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (156 : Int) - 156 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G036082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G036082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 121237684983818104030654986684242311119661640729 : Int) - (Nat.log2 115341417188170818972910424725937121106506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G036082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G036082P05LogDown_exact : rdn (q11EdgeS005G036082P05LogArgument / pow2z q11EdgeS005G036082P05LogK) = q11EdgeS005G036082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G036082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G036082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P05LogArgument = N3.frac (121237684983818104030654986684242311119661640729) (115341417188170818972910424725937121106506250000) := by simp only [q11EdgeS005G036082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (121237684983818104030654986684242311119661640729 : Int) * 1 * (115341417188170818972910424725937121106506250000 : Int) = (121237684983818104030654986684242311119661640729 : Int) * 115341417188170818972910424725937121106506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P05LogArgument / pow2z q11EdgeS005G036082P05LogK) = N3.frac (121237684983818104030654986684242311119661640729) (115341417188170818972910424725937121106506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (115341417188170818972910424725937121106506250000 : Nat) := by decide +kernel
  have hInt17 : (1155718800878 : Int) * 115341417188170818972910424725937121106506250000 ≤ (121237684983818104030654986684242311119661640729 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (121237684983818104030654986684242311119661640729 : Int) * 1099511627776 < ((1155718800878 : Int)+1) * 115341417188170818972910424725937121106506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G036082P05LogArgument / pow2z q11EdgeS005G036082P05LogK)) = N3.frac (1155718800878) 1099511627776 := root129_rdn_cert (1155718800878 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082P05LogDown = N3.frac (577859400439) (549755813888) := by simp only [q11EdgeS005G036082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1155718800878 : Int) * 549755813888 = (577859400439 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G036082P05LogArgument / pow2z q11EdgeS005G036082P05LogK)) = q11EdgeS005G036082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082P05LogUp_exact : rup (q11EdgeS005G036082P05LogArgument / pow2z q11EdgeS005G036082P05LogK) = q11EdgeS005G036082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G036082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G036082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P05LogArgument = N3.frac (121237684983818104030654986684242311119661640729) (115341417188170818972910424725937121106506250000) := by simp only [q11EdgeS005G036082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (121237684983818104030654986684242311119661640729 : Int) * 1 * (115341417188170818972910424725937121106506250000 : Int) = (121237684983818104030654986684242311119661640729 : Int) * 115341417188170818972910424725937121106506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P05LogArgument / pow2z q11EdgeS005G036082P05LogK) = N3.frac (121237684983818104030654986684242311119661640729) (115341417188170818972910424725937121106506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (115341417188170818972910424725937121106506250000 : Nat) := by decide +kernel
  have hInt17 : ((1155718800879 : Int)-1) * 115341417188170818972910424725937121106506250000 < (121237684983818104030654986684242311119661640729 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (121237684983818104030654986684242311119661640729 : Int) * 1099511627776 ≤ (1155718800879 : Int) * 115341417188170818972910424725937121106506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G036082P05LogArgument / pow2z q11EdgeS005G036082P05LogK)) = N3.frac (1155718800879) 1099511627776 := root129_rup_cert (1155718800879 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082P05LogUp = N3.frac (1155718800879) (1099511627776) := by simp only [q11EdgeS005G036082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1155718800879 : Int) * 1099511627776 = (1155718800879 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G036082P05LogArgument / pow2z q11EdgeS005G036082P05LogK)) = q11EdgeS005G036082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082P05LogY_exact : logCoordinate q11EdgeS005G036082P05LogDown = q11EdgeS005G036082P05LogY := by
  have hBridge1 : q11EdgeS005G036082P05LogDown = N3.frac (577859400439) (549755813888) := by simp only [q11EdgeS005G036082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((577859400439 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (28103586551 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082P05LogDown - (1 : Rat)) = N3.frac (28103586551) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((577859400439 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1127615214327 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082P05LogDown + (1 : Rat)) = N3.frac (1127615214327) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28103586551 : Int) * 549755813888 * (1127615214327 : Int) = (28103586551 : Int) * 549755813888 * (1127615214327 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G036082P05LogDown - (1 : Rat)) / (q11EdgeS005G036082P05LogDown + (1 : Rat))) = N3.frac (28103586551) (1127615214327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G036082P05LogDown = ((q11EdgeS005G036082P05LogDown - (1 : Rat)) / (q11EdgeS005G036082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G036082P05LogDown = N3.frac (28103586551) (1127615214327) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G036082P05LogY = N3.frac (28103586551) (1127615214327) := by simp only [q11EdgeS005G036082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (28103586551 : Int) * 1127615214327 = (28103586551 : Int) * 1127615214327 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G036082P05LogDown = q11EdgeS005G036082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G036082P05LogH0 : Rat := ((60945360488646404052285077882374051995524458248538046649612796572594729687862910182708962326910725779924616147748648393628 : Rat) / 60932739511167728009483854426489480368016366336953866163403846746735526533025134692110363298111056696551773391010946903565)
def q11EdgeS005G036082P05LogH1 : Rat := ((15979732186432451428215791756229152954967106046847583257201849323354768660540909239259606988407263 : Rat) / 47921328619440342250681377477758104935832788879528397877856718006276396232013899173025103333727485)
def q11EdgeS005G036082P05LogH2 : Rat := ((7541013737399954839243542197011067239675871477405546072997166627505183968 : Rat) / 37688338897539620725959409090363549907969928913339632193329191609412169965)
def q11EdgeS005G036082P05LogH3 : Rat := ((847280032185579518146058488083259292122388127995 : Rat) / 5928094774398959538266808539149536086053169549817)
def q11EdgeS005G036082P05LogH4 : Rat := ((518288336725639019976764 : Rat) / 4662225595799662535564073)
def q11EdgeS005G036082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082P05LogP1 : Rat := ((789811577029548075601 : Rat) / 1271516071581726146062929)
def q11EdgeS005G036082P05LogP2 : Rat := ((623802327209901753376355154325722411511201 : Rat) / 1616753120290625328618220510677146205287228059041)
def q11EdgeS005G036082P05LogP3 : Rat := ((492686299808354672173722055354624188605747082968249999806306801 : Rat) / 2055727576229433857779604132201648176798359758909434483272501360513391089)
def q11EdgeS005G036082P05LogP4 : Rat := ((389129343432489333439159650164127734942230077252169270867899939520580165712548462401 : Rat) / 2613890651969473213673529680604987541954515757065185338792184618524167067200758136710460181839681)
def q11EdgeS005G036082P05LogP5 : Rat := ((307338860404887016737572204514984421841119099581661542185299377867807798933406660209714506378401053978001 : Rat) / 3323603973336421527790028423263062565528165436561119972549300731640119629074098255933292543533330365266460366782415285649)
def q11EdgeS005G036082P05LogP6 : Rat := ((242739790018847945078696085039771502220972512719310805678507310572577651976549083309559472162855057929922484174017055338853601 : Rat) / 4226015867670142792663828584956587114965129784783288416902744457924555525094816778793858388034496517176412216051634794684693114192332490264605921)
theorem q11EdgeS005G036082P05LogH6_exact : hsum (q11EdgeS005G036082P05LogY ^ 2) 6 0 = q11EdgeS005G036082P05LogH6 := by
  have hBridge1 : q11EdgeS005G036082P05LogY = N3.frac (28103586551) (1127615214327) := by simp only [q11EdgeS005G036082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28103586551 : Int) * (28103586551 : Int) * (1271516071581726146062929 : Int) = (789811577029548075601 : Int) * 1127615214327 * 1127615214327 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) = N3.frac (789811577029548075601) (1271516071581726146062929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P05LogY ^ 2) = (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) := pow_two q11EdgeS005G036082P05LogY
  have hBridge8 : (q11EdgeS005G036082P05LogY ^ 2) = N3.frac (789811577029548075601) (1271516071581726146062929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G036082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G036082P05LogH5_exact : hsum (q11EdgeS005G036082P05LogY ^ 2) 5 1 = q11EdgeS005G036082P05LogH5 := by
  have hBridge1 : q11EdgeS005G036082P05LogY = N3.frac (28103586551) (1127615214327) := by simp only [q11EdgeS005G036082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28103586551 : Int) * (28103586551 : Int) * (1271516071581726146062929 : Int) = (789811577029548075601 : Int) * 1127615214327 * 1127615214327 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) = N3.frac (789811577029548075601) (1271516071581726146062929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P05LogY ^ 2) = (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) := pow_two q11EdgeS005G036082P05LogY
  have hBridge8 : (q11EdgeS005G036082P05LogY ^ 2) = N3.frac (789811577029548075601) (1271516071581726146062929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (789811577029548075601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1271516071581726146062929 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P05LogY ^ 2) * q11EdgeS005G036082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082P05LogY ^ 2) * q11EdgeS005G036082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082P05LogY ^ 2) * q11EdgeS005G036082P05LogH6)) = q11EdgeS005G036082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P05LogY ^ 2) 5 0 q11EdgeS005G036082P05LogH6 q11EdgeS005G036082P05LogH5 q11EdgeS005G036082P05LogH6_exact hBridge32
theorem q11EdgeS005G036082P05LogH4_exact : hsum (q11EdgeS005G036082P05LogY ^ 2) 4 2 = q11EdgeS005G036082P05LogH4 := by
  have hBridge1 : q11EdgeS005G036082P05LogY = N3.frac (28103586551) (1127615214327) := by simp only [q11EdgeS005G036082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28103586551 : Int) * (28103586551 : Int) * (1271516071581726146062929 : Int) = (789811577029548075601 : Int) * 1127615214327 * 1127615214327 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) = N3.frac (789811577029548075601) (1271516071581726146062929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P05LogY ^ 2) = (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) := pow_two q11EdgeS005G036082P05LogY
  have hBridge8 : (q11EdgeS005G036082P05LogY ^ 2) = N3.frac (789811577029548075601) (1271516071581726146062929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P05LogH4 = N3.frac (518288336725639019976764) (4662225595799662535564073) := by simp only [q11EdgeS005G036082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13986676787398987606692219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (789811577029548075601 : Int) * (1 : Int) * (13986676787398987606692219 : Int) = (789811577029548075601 : Int) * 1271516071581726146062929 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P05LogY ^ 2) * q11EdgeS005G036082P05LogH5) = N3.frac (789811577029548075601) (13986676787398987606692219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13986676787398987606692219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4662225595799662535564073 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13986676787398987606692219 + (789811577029548075601 : Int) * 9) * (4662225595799662535564073 : Int) = (518288336725639019976764 : Int) * 9 * 13986676787398987606692219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082P05LogY ^ 2) * q11EdgeS005G036082P05LogH5)) = N3.frac (518288336725639019976764) (4662225595799662535564073) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4662225595799662535564073 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4662225595799662535564073 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (518288336725639019976764 : Int) * 4662225595799662535564073 = (518288336725639019976764 : Int) * 4662225595799662535564073 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082P05LogY ^ 2) * q11EdgeS005G036082P05LogH5)) = q11EdgeS005G036082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P05LogY ^ 2) 4 1 q11EdgeS005G036082P05LogH5 q11EdgeS005G036082P05LogH4 q11EdgeS005G036082P05LogH5_exact hBridge32
theorem q11EdgeS005G036082P05LogH3_exact : hsum (q11EdgeS005G036082P05LogY ^ 2) 3 3 = q11EdgeS005G036082P05LogH3 := by
  have hBridge1 : q11EdgeS005G036082P05LogY = N3.frac (28103586551) (1127615214327) := by simp only [q11EdgeS005G036082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28103586551 : Int) * (28103586551 : Int) * (1271516071581726146062929 : Int) = (789811577029548075601 : Int) * 1127615214327 * 1127615214327 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) = N3.frac (789811577029548075601) (1271516071581726146062929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P05LogY ^ 2) = (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) := pow_two q11EdgeS005G036082P05LogY
  have hBridge8 : (q11EdgeS005G036082P05LogY ^ 2) = N3.frac (789811577029548075601) (1271516071581726146062929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P05LogH3 = N3.frac (847280032185579518146058488083259292122388127995) (5928094774398959538266808539149536086053169549817) := by simp only [q11EdgeS005G036082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P05LogH4 = N3.frac (518288336725639019976764) (4662225595799662535564073) := by simp only [q11EdgeS005G036082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4662225595799662535564073 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5928094774398959538266808539149536086053169549817 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (789811577029548075601 : Int) * (518288336725639019976764 : Int) * (5928094774398959538266808539149536086053169549817 : Int) = (409350128585298393657268204754136971935335164 : Int) * 1271516071581726146062929 * 4662225595799662535564073 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P05LogY ^ 2) * q11EdgeS005G036082P05LogH4) = N3.frac (409350128585298393657268204754136971935335164) (5928094774398959538266808539149536086053169549817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5928094774398959538266808539149536086053169549817 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5928094774398959538266808539149536086053169549817 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5928094774398959538266808539149536086053169549817 + (409350128585298393657268204754136971935335164 : Int) * 7) * (5928094774398959538266808539149536086053169549817 : Int) = (847280032185579518146058488083259292122388127995 : Int) * 7 * 5928094774398959538266808539149536086053169549817 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082P05LogY ^ 2) * q11EdgeS005G036082P05LogH4)) = N3.frac (847280032185579518146058488083259292122388127995) (5928094774398959538266808539149536086053169549817) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5928094774398959538266808539149536086053169549817 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5928094774398959538266808539149536086053169549817 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (847280032185579518146058488083259292122388127995 : Int) * 5928094774398959538266808539149536086053169549817 = (847280032185579518146058488083259292122388127995 : Int) * 5928094774398959538266808539149536086053169549817 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082P05LogY ^ 2) * q11EdgeS005G036082P05LogH4)) = q11EdgeS005G036082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P05LogY ^ 2) 3 2 q11EdgeS005G036082P05LogH4 q11EdgeS005G036082P05LogH3 q11EdgeS005G036082P05LogH4_exact hBridge32
theorem q11EdgeS005G036082P05LogH2_exact : hsum (q11EdgeS005G036082P05LogY ^ 2) 2 4 = q11EdgeS005G036082P05LogH2 := by
  have hBridge1 : q11EdgeS005G036082P05LogY = N3.frac (28103586551) (1127615214327) := by simp only [q11EdgeS005G036082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28103586551 : Int) * (28103586551 : Int) * (1271516071581726146062929 : Int) = (789811577029548075601 : Int) * 1127615214327 * 1127615214327 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) = N3.frac (789811577029548075601) (1271516071581726146062929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P05LogY ^ 2) = (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) := pow_two q11EdgeS005G036082P05LogY
  have hBridge8 : (q11EdgeS005G036082P05LogY ^ 2) = N3.frac (789811577029548075601) (1271516071581726146062929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P05LogH2 = N3.frac (7541013737399954839243542197011067239675871477405546072997166627505183968) (37688338897539620725959409090363549907969928913339632193329191609412169965) := by simp only [q11EdgeS005G036082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P05LogH3 = N3.frac (847280032185579518146058488083259292122388127995) (5928094774398959538266808539149536086053169549817) := by simp only [q11EdgeS005G036082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5928094774398959538266808539149536086053169549817 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7537667779507924145191881818072709981593985782667926438665838321882433993 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (789811577029548075601 : Int) * (847280032185579518146058488083259292122388127995 : Int) * (7537667779507924145191881818072709981593985782667926438665838321882433993 : Int) = (669191578406138810332075787671451616377138947523926866265661124549995 : Int) * 1271516071581726146062929 * 5928094774398959538266808539149536086053169549817 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P05LogY ^ 2) * q11EdgeS005G036082P05LogH3) = N3.frac (669191578406138810332075787671451616377138947523926866265661124549995) (7537667779507924145191881818072709981593985782667926438665838321882433993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7537667779507924145191881818072709981593985782667926438665838321882433993 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (37688338897539620725959409090363549907969928913339632193329191609412169965 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7537667779507924145191881818072709981593985782667926438665838321882433993 + (669191578406138810332075787671451616377138947523926866265661124549995 : Int) * 5) * (37688338897539620725959409090363549907969928913339632193329191609412169965 : Int) = (7541013737399954839243542197011067239675871477405546072997166627505183968 : Int) * 5 * 7537667779507924145191881818072709981593985782667926438665838321882433993 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082P05LogY ^ 2) * q11EdgeS005G036082P05LogH3)) = N3.frac (7541013737399954839243542197011067239675871477405546072997166627505183968) (37688338897539620725959409090363549907969928913339632193329191609412169965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37688338897539620725959409090363549907969928913339632193329191609412169965 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37688338897539620725959409090363549907969928913339632193329191609412169965 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7541013737399954839243542197011067239675871477405546072997166627505183968 : Int) * 37688338897539620725959409090363549907969928913339632193329191609412169965 = (7541013737399954839243542197011067239675871477405546072997166627505183968 : Int) * 37688338897539620725959409090363549907969928913339632193329191609412169965 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082P05LogY ^ 2) * q11EdgeS005G036082P05LogH3)) = q11EdgeS005G036082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P05LogY ^ 2) 2 3 q11EdgeS005G036082P05LogH3 q11EdgeS005G036082P05LogH2 q11EdgeS005G036082P05LogH3_exact hBridge32
theorem q11EdgeS005G036082P05LogH1_exact : hsum (q11EdgeS005G036082P05LogY ^ 2) 1 5 = q11EdgeS005G036082P05LogH1 := by
  have hBridge1 : q11EdgeS005G036082P05LogY = N3.frac (28103586551) (1127615214327) := by simp only [q11EdgeS005G036082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28103586551 : Int) * (28103586551 : Int) * (1271516071581726146062929 : Int) = (789811577029548075601 : Int) * 1127615214327 * 1127615214327 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) = N3.frac (789811577029548075601) (1271516071581726146062929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P05LogY ^ 2) = (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) := pow_two q11EdgeS005G036082P05LogY
  have hBridge8 : (q11EdgeS005G036082P05LogY ^ 2) = N3.frac (789811577029548075601) (1271516071581726146062929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P05LogH1 = N3.frac (15979732186432451428215791756229152954967106046847583257201849323354768660540909239259606988407263) (47921328619440342250681377477758104935832788879528397877856718006276396232013899173025103333727485) := by simp only [q11EdgeS005G036082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P05LogH2 = N3.frac (7541013737399954839243542197011067239675871477405546072997166627505183968) (37688338897539620725959409090363549907969928913339632193329191609412169965) := by simp only [q11EdgeS005G036082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (37688338897539620725959409090363549907969928913339632193329191609412169965 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47921328619440342250681377477758104935832788879528397877856718006276396232013899173025103333727485 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (789811577029548075601 : Int) * (7541013737399954839243542197011067239675871477405546072997166627505183968 : Int) * (47921328619440342250681377477758104935832788879528397877856718006276396232013899173025103333727485 : Int) = (5955979952337344655332596976451309689509753671450631249609987929303249869609514917905877164768 : Int) * 1271516071581726146062929 * 37688338897539620725959409090363549907969928913339632193329191609412169965 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P05LogY ^ 2) * q11EdgeS005G036082P05LogH2) = N3.frac (5955979952337344655332596976451309689509753671450631249609987929303249869609514917905877164768) (47921328619440342250681377477758104935832788879528397877856718006276396232013899173025103333727485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47921328619440342250681377477758104935832788879528397877856718006276396232013899173025103333727485 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (47921328619440342250681377477758104935832788879528397877856718006276396232013899173025103333727485 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47921328619440342250681377477758104935832788879528397877856718006276396232013899173025103333727485 + (5955979952337344655332596976451309689509753671450631249609987929303249869609514917905877164768 : Int) * 3) * (47921328619440342250681377477758104935832788879528397877856718006276396232013899173025103333727485 : Int) = (15979732186432451428215791756229152954967106046847583257201849323354768660540909239259606988407263 : Int) * 3 * 47921328619440342250681377477758104935832788879528397877856718006276396232013899173025103333727485 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082P05LogY ^ 2) * q11EdgeS005G036082P05LogH2)) = N3.frac (15979732186432451428215791756229152954967106046847583257201849323354768660540909239259606988407263) (47921328619440342250681377477758104935832788879528397877856718006276396232013899173025103333727485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47921328619440342250681377477758104935832788879528397877856718006276396232013899173025103333727485 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (47921328619440342250681377477758104935832788879528397877856718006276396232013899173025103333727485 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15979732186432451428215791756229152954967106046847583257201849323354768660540909239259606988407263 : Int) * 47921328619440342250681377477758104935832788879528397877856718006276396232013899173025103333727485 = (15979732186432451428215791756229152954967106046847583257201849323354768660540909239259606988407263 : Int) * 47921328619440342250681377477758104935832788879528397877856718006276396232013899173025103333727485 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082P05LogY ^ 2) * q11EdgeS005G036082P05LogH2)) = q11EdgeS005G036082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P05LogY ^ 2) 1 4 q11EdgeS005G036082P05LogH2 q11EdgeS005G036082P05LogH1 q11EdgeS005G036082P05LogH2_exact hBridge32
theorem q11EdgeS005G036082P05LogH0_exact : hsum (q11EdgeS005G036082P05LogY ^ 2) 0 6 = q11EdgeS005G036082P05LogH0 := by
  have hBridge1 : q11EdgeS005G036082P05LogY = N3.frac (28103586551) (1127615214327) := by simp only [q11EdgeS005G036082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28103586551 : Int) * (28103586551 : Int) * (1271516071581726146062929 : Int) = (789811577029548075601 : Int) * 1127615214327 * 1127615214327 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) = N3.frac (789811577029548075601) (1271516071581726146062929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P05LogY ^ 2) = (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) := pow_two q11EdgeS005G036082P05LogY
  have hBridge8 : (q11EdgeS005G036082P05LogY ^ 2) = N3.frac (789811577029548075601) (1271516071581726146062929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P05LogH0 = N3.frac (60945360488646404052285077882374051995524458248538046649612796572594729687862910182708962326910725779924616147748648393628) (60932739511167728009483854426489480368016366336953866163403846746735526533025134692110363298111056696551773391010946903565) := by simp only [q11EdgeS005G036082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P05LogH1 = N3.frac (15979732186432451428215791756229152954967106046847583257201849323354768660540909239259606988407263) (47921328619440342250681377477758104935832788879528397877856718006276396232013899173025103333727485) := by simp only [q11EdgeS005G036082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (47921328619440342250681377477758104935832788879528397877856718006276396232013899173025103333727485 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (60932739511167728009483854426489480368016366336953866163403846746735526533025134692110363298111056696551773391010946903565 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (789811577029548075601 : Int) * (15979732186432451428215791756229152954967106046847583257201849323354768660540909239259606988407263 : Int) * (60932739511167728009483854426489480368016366336953866163403846746735526533025134692110363298111056696551773391010946903565 : Int) = (12620977478676042801223455884571627508091911584180486208949825859203154837775490598599028799669083372842756737701490063 : Int) * 1271516071581726146062929 * 47921328619440342250681377477758104935832788879528397877856718006276396232013899173025103333727485 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P05LogY ^ 2) * q11EdgeS005G036082P05LogH1) = N3.frac (12620977478676042801223455884571627508091911584180486208949825859203154837775490598599028799669083372842756737701490063) (60932739511167728009483854426489480368016366336953866163403846746735526533025134692110363298111056696551773391010946903565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (60932739511167728009483854426489480368016366336953866163403846746735526533025134692110363298111056696551773391010946903565 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (60932739511167728009483854426489480368016366336953866163403846746735526533025134692110363298111056696551773391010946903565 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 60932739511167728009483854426489480368016366336953866163403846746735526533025134692110363298111056696551773391010946903565 + (12620977478676042801223455884571627508091911584180486208949825859203154837775490598599028799669083372842756737701490063 : Int) * 1) * (60932739511167728009483854426489480368016366336953866163403846746735526533025134692110363298111056696551773391010946903565 : Int) = (60945360488646404052285077882374051995524458248538046649612796572594729687862910182708962326910725779924616147748648393628 : Int) * 1 * 60932739511167728009483854426489480368016366336953866163403846746735526533025134692110363298111056696551773391010946903565 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082P05LogY ^ 2) * q11EdgeS005G036082P05LogH1)) = N3.frac (60945360488646404052285077882374051995524458248538046649612796572594729687862910182708962326910725779924616147748648393628) (60932739511167728009483854426489480368016366336953866163403846746735526533025134692110363298111056696551773391010946903565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60932739511167728009483854426489480368016366336953866163403846746735526533025134692110363298111056696551773391010946903565 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (60932739511167728009483854426489480368016366336953866163403846746735526533025134692110363298111056696551773391010946903565 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (60945360488646404052285077882374051995524458248538046649612796572594729687862910182708962326910725779924616147748648393628 : Int) * 60932739511167728009483854426489480368016366336953866163403846746735526533025134692110363298111056696551773391010946903565 = (60945360488646404052285077882374051995524458248538046649612796572594729687862910182708962326910725779924616147748648393628 : Int) * 60932739511167728009483854426489480368016366336953866163403846746735526533025134692110363298111056696551773391010946903565 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082P05LogY ^ 2) * q11EdgeS005G036082P05LogH1)) = q11EdgeS005G036082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P05LogY ^ 2) 0 5 q11EdgeS005G036082P05LogH1 q11EdgeS005G036082P05LogH0 q11EdgeS005G036082P05LogH1_exact hBridge32
theorem q11EdgeS005G036082P05LogP0_exact : (q11EdgeS005G036082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G036082P05LogP0 := by
  have hBridge1 : q11EdgeS005G036082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G036082P05LogP1_exact : (q11EdgeS005G036082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G036082P05LogP1 := by
  have hBridge1 : q11EdgeS005G036082P05LogP1 = N3.frac (789811577029548075601) (1271516071581726146062929) := by simp only [q11EdgeS005G036082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P05LogY = N3.frac (28103586551) (1127615214327) := by simp only [q11EdgeS005G036082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28103586551 : Int) * (28103586551 : Int) * (1271516071581726146062929 : Int) = (789811577029548075601 : Int) * 1127615214327 * 1127615214327 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) = N3.frac (789811577029548075601) (1271516071581726146062929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P05LogY ^ 2) = (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) := pow_two q11EdgeS005G036082P05LogY
  have hBridge10 : (q11EdgeS005G036082P05LogY ^ 2) = N3.frac (789811577029548075601) (1271516071581726146062929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (789811577029548075601 : Int) * (1271516071581726146062929 : Int) = (789811577029548075601 : Int) * 1 * 1271516071581726146062929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P05LogP0 * (q11EdgeS005G036082P05LogY ^ 2)) = N3.frac (789811577029548075601) (1271516071581726146062929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (789811577029548075601 : Int) * 1271516071581726146062929 = (789811577029548075601 : Int) * 1271516071581726146062929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P05LogP0 * (q11EdgeS005G036082P05LogY ^ 2)) = q11EdgeS005G036082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P05LogY ^ 2) 0 q11EdgeS005G036082P05LogP0 q11EdgeS005G036082P05LogP1 q11EdgeS005G036082P05LogP0_exact hBridge19
theorem q11EdgeS005G036082P05LogP2_exact : (q11EdgeS005G036082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G036082P05LogP2 := by
  have hBridge1 : q11EdgeS005G036082P05LogP2 = N3.frac (623802327209901753376355154325722411511201) (1616753120290625328618220510677146205287228059041) := by simp only [q11EdgeS005G036082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P05LogP1 = N3.frac (789811577029548075601) (1271516071581726146062929) := by simp only [q11EdgeS005G036082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P05LogY = N3.frac (28103586551) (1127615214327) := by simp only [q11EdgeS005G036082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28103586551 : Int) * (28103586551 : Int) * (1271516071581726146062929 : Int) = (789811577029548075601 : Int) * 1127615214327 * 1127615214327 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) = N3.frac (789811577029548075601) (1271516071581726146062929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P05LogY ^ 2) = (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) := pow_two q11EdgeS005G036082P05LogY
  have hBridge10 : (q11EdgeS005G036082P05LogY ^ 2) = N3.frac (789811577029548075601) (1271516071581726146062929) := hBridge9.trans hBridge8
  have hInt11 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1616753120290625328618220510677146205287228059041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (789811577029548075601 : Int) * (789811577029548075601 : Int) * (1616753120290625328618220510677146205287228059041 : Int) = (623802327209901753376355154325722411511201 : Int) * 1271516071581726146062929 * 1271516071581726146062929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P05LogP1 * (q11EdgeS005G036082P05LogY ^ 2)) = N3.frac (623802327209901753376355154325722411511201) (1616753120290625328618220510677146205287228059041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1616753120290625328618220510677146205287228059041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1616753120290625328618220510677146205287228059041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (623802327209901753376355154325722411511201 : Int) * 1616753120290625328618220510677146205287228059041 = (623802327209901753376355154325722411511201 : Int) * 1616753120290625328618220510677146205287228059041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P05LogP1 * (q11EdgeS005G036082P05LogY ^ 2)) = q11EdgeS005G036082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P05LogY ^ 2) 1 q11EdgeS005G036082P05LogP1 q11EdgeS005G036082P05LogP2 q11EdgeS005G036082P05LogP1_exact hBridge19
theorem q11EdgeS005G036082P05LogP3_exact : (q11EdgeS005G036082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G036082P05LogP3 := by
  have hBridge1 : q11EdgeS005G036082P05LogP3 = N3.frac (492686299808354672173722055354624188605747082968249999806306801) (2055727576229433857779604132201648176798359758909434483272501360513391089) := by simp only [q11EdgeS005G036082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P05LogP2 = N3.frac (623802327209901753376355154325722411511201) (1616753120290625328618220510677146205287228059041) := by simp only [q11EdgeS005G036082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P05LogY = N3.frac (28103586551) (1127615214327) := by simp only [q11EdgeS005G036082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28103586551 : Int) * (28103586551 : Int) * (1271516071581726146062929 : Int) = (789811577029548075601 : Int) * 1127615214327 * 1127615214327 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) = N3.frac (789811577029548075601) (1271516071581726146062929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P05LogY ^ 2) = (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) := pow_two q11EdgeS005G036082P05LogY
  have hBridge10 : (q11EdgeS005G036082P05LogY ^ 2) = N3.frac (789811577029548075601) (1271516071581726146062929) := hBridge9.trans hBridge8
  have hInt11 : (1616753120290625328618220510677146205287228059041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2055727576229433857779604132201648176798359758909434483272501360513391089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (623802327209901753376355154325722411511201 : Int) * (789811577029548075601 : Int) * (2055727576229433857779604132201648176798359758909434483272501360513391089 : Int) = (492686299808354672173722055354624188605747082968249999806306801 : Int) * 1616753120290625328618220510677146205287228059041 * 1271516071581726146062929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P05LogP2 * (q11EdgeS005G036082P05LogY ^ 2)) = N3.frac (492686299808354672173722055354624188605747082968249999806306801) (2055727576229433857779604132201648176798359758909434483272501360513391089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2055727576229433857779604132201648176798359758909434483272501360513391089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2055727576229433857779604132201648176798359758909434483272501360513391089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (492686299808354672173722055354624188605747082968249999806306801 : Int) * 2055727576229433857779604132201648176798359758909434483272501360513391089 = (492686299808354672173722055354624188605747082968249999806306801 : Int) * 2055727576229433857779604132201648176798359758909434483272501360513391089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P05LogP2 * (q11EdgeS005G036082P05LogY ^ 2)) = q11EdgeS005G036082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P05LogY ^ 2) 2 q11EdgeS005G036082P05LogP2 q11EdgeS005G036082P05LogP3 q11EdgeS005G036082P05LogP2_exact hBridge19
theorem q11EdgeS005G036082P05LogP4_exact : (q11EdgeS005G036082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G036082P05LogP4 := by
  have hBridge1 : q11EdgeS005G036082P05LogP4 = N3.frac (389129343432489333439159650164127734942230077252169270867899939520580165712548462401) (2613890651969473213673529680604987541954515757065185338792184618524167067200758136710460181839681) := by simp only [q11EdgeS005G036082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P05LogP3 = N3.frac (492686299808354672173722055354624188605747082968249999806306801) (2055727576229433857779604132201648176798359758909434483272501360513391089) := by simp only [q11EdgeS005G036082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P05LogY = N3.frac (28103586551) (1127615214327) := by simp only [q11EdgeS005G036082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28103586551 : Int) * (28103586551 : Int) * (1271516071581726146062929 : Int) = (789811577029548075601 : Int) * 1127615214327 * 1127615214327 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) = N3.frac (789811577029548075601) (1271516071581726146062929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P05LogY ^ 2) = (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) := pow_two q11EdgeS005G036082P05LogY
  have hBridge10 : (q11EdgeS005G036082P05LogY ^ 2) = N3.frac (789811577029548075601) (1271516071581726146062929) := hBridge9.trans hBridge8
  have hInt11 : (2055727576229433857779604132201648176798359758909434483272501360513391089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2613890651969473213673529680604987541954515757065185338792184618524167067200758136710460181839681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (492686299808354672173722055354624188605747082968249999806306801 : Int) * (789811577029548075601 : Int) * (2613890651969473213673529680604987541954515757065185338792184618524167067200758136710460181839681 : Int) = (389129343432489333439159650164127734942230077252169270867899939520580165712548462401 : Int) * 2055727576229433857779604132201648176798359758909434483272501360513391089 * 1271516071581726146062929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P05LogP3 * (q11EdgeS005G036082P05LogY ^ 2)) = N3.frac (389129343432489333439159650164127734942230077252169270867899939520580165712548462401) (2613890651969473213673529680604987541954515757065185338792184618524167067200758136710460181839681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2613890651969473213673529680604987541954515757065185338792184618524167067200758136710460181839681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2613890651969473213673529680604987541954515757065185338792184618524167067200758136710460181839681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (389129343432489333439159650164127734942230077252169270867899939520580165712548462401 : Int) * 2613890651969473213673529680604987541954515757065185338792184618524167067200758136710460181839681 = (389129343432489333439159650164127734942230077252169270867899939520580165712548462401 : Int) * 2613890651969473213673529680604987541954515757065185338792184618524167067200758136710460181839681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P05LogP3 * (q11EdgeS005G036082P05LogY ^ 2)) = q11EdgeS005G036082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P05LogY ^ 2) 3 q11EdgeS005G036082P05LogP3 q11EdgeS005G036082P05LogP4 q11EdgeS005G036082P05LogP3_exact hBridge19
theorem q11EdgeS005G036082P05LogP5_exact : (q11EdgeS005G036082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G036082P05LogP5 := by
  have hBridge1 : q11EdgeS005G036082P05LogP5 = N3.frac (307338860404887016737572204514984421841119099581661542185299377867807798933406660209714506378401053978001) (3323603973336421527790028423263062565528165436561119972549300731640119629074098255933292543533330365266460366782415285649) := by simp only [q11EdgeS005G036082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P05LogP4 = N3.frac (389129343432489333439159650164127734942230077252169270867899939520580165712548462401) (2613890651969473213673529680604987541954515757065185338792184618524167067200758136710460181839681) := by simp only [q11EdgeS005G036082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P05LogY = N3.frac (28103586551) (1127615214327) := by simp only [q11EdgeS005G036082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28103586551 : Int) * (28103586551 : Int) * (1271516071581726146062929 : Int) = (789811577029548075601 : Int) * 1127615214327 * 1127615214327 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) = N3.frac (789811577029548075601) (1271516071581726146062929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P05LogY ^ 2) = (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) := pow_two q11EdgeS005G036082P05LogY
  have hBridge10 : (q11EdgeS005G036082P05LogY ^ 2) = N3.frac (789811577029548075601) (1271516071581726146062929) := hBridge9.trans hBridge8
  have hInt11 : (2613890651969473213673529680604987541954515757065185338792184618524167067200758136710460181839681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3323603973336421527790028423263062565528165436561119972549300731640119629074098255933292543533330365266460366782415285649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (389129343432489333439159650164127734942230077252169270867899939520580165712548462401 : Int) * (789811577029548075601 : Int) * (3323603973336421527790028423263062565528165436561119972549300731640119629074098255933292543533330365266460366782415285649 : Int) = (307338860404887016737572204514984421841119099581661542185299377867807798933406660209714506378401053978001 : Int) * 2613890651969473213673529680604987541954515757065185338792184618524167067200758136710460181839681 * 1271516071581726146062929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P05LogP4 * (q11EdgeS005G036082P05LogY ^ 2)) = N3.frac (307338860404887016737572204514984421841119099581661542185299377867807798933406660209714506378401053978001) (3323603973336421527790028423263062565528165436561119972549300731640119629074098255933292543533330365266460366782415285649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3323603973336421527790028423263062565528165436561119972549300731640119629074098255933292543533330365266460366782415285649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3323603973336421527790028423263062565528165436561119972549300731640119629074098255933292543533330365266460366782415285649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (307338860404887016737572204514984421841119099581661542185299377867807798933406660209714506378401053978001 : Int) * 3323603973336421527790028423263062565528165436561119972549300731640119629074098255933292543533330365266460366782415285649 = (307338860404887016737572204514984421841119099581661542185299377867807798933406660209714506378401053978001 : Int) * 3323603973336421527790028423263062565528165436561119972549300731640119629074098255933292543533330365266460366782415285649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P05LogP4 * (q11EdgeS005G036082P05LogY ^ 2)) = q11EdgeS005G036082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P05LogY ^ 2) 4 q11EdgeS005G036082P05LogP4 q11EdgeS005G036082P05LogP5 q11EdgeS005G036082P05LogP4_exact hBridge19
theorem q11EdgeS005G036082P05LogP6_exact : (q11EdgeS005G036082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G036082P05LogP6 := by
  have hBridge1 : q11EdgeS005G036082P05LogP6 = N3.frac (242739790018847945078696085039771502220972512719310805678507310572577651976549083309559472162855057929922484174017055338853601) (4226015867670142792663828584956587114965129784783288416902744457924555525094816778793858388034496517176412216051634794684693114192332490264605921) := by simp only [q11EdgeS005G036082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P05LogP5 = N3.frac (307338860404887016737572204514984421841119099581661542185299377867807798933406660209714506378401053978001) (3323603973336421527790028423263062565528165436561119972549300731640119629074098255933292543533330365266460366782415285649) := by simp only [q11EdgeS005G036082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P05LogY = N3.frac (28103586551) (1127615214327) := by simp only [q11EdgeS005G036082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28103586551 : Int) * (28103586551 : Int) * (1271516071581726146062929 : Int) = (789811577029548075601 : Int) * 1127615214327 * 1127615214327 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) = N3.frac (789811577029548075601) (1271516071581726146062929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P05LogY ^ 2) = (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) := pow_two q11EdgeS005G036082P05LogY
  have hBridge10 : (q11EdgeS005G036082P05LogY ^ 2) = N3.frac (789811577029548075601) (1271516071581726146062929) := hBridge9.trans hBridge8
  have hInt11 : (3323603973336421527790028423263062565528165436561119972549300731640119629074098255933292543533330365266460366782415285649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4226015867670142792663828584956587114965129784783288416902744457924555525094816778793858388034496517176412216051634794684693114192332490264605921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (307338860404887016737572204514984421841119099581661542185299377867807798933406660209714506378401053978001 : Int) * (789811577029548075601 : Int) * (4226015867670142792663828584956587114965129784783288416902744457924555525094816778793858388034496517176412216051634794684693114192332490264605921 : Int) = (242739790018847945078696085039771502220972512719310805678507310572577651976549083309559472162855057929922484174017055338853601 : Int) * 3323603973336421527790028423263062565528165436561119972549300731640119629074098255933292543533330365266460366782415285649 * 1271516071581726146062929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P05LogP5 * (q11EdgeS005G036082P05LogY ^ 2)) = N3.frac (242739790018847945078696085039771502220972512719310805678507310572577651976549083309559472162855057929922484174017055338853601) (4226015867670142792663828584956587114965129784783288416902744457924555525094816778793858388034496517176412216051634794684693114192332490264605921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4226015867670142792663828584956587114965129784783288416902744457924555525094816778793858388034496517176412216051634794684693114192332490264605921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4226015867670142792663828584956587114965129784783288416902744457924555525094816778793858388034496517176412216051634794684693114192332490264605921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (242739790018847945078696085039771502220972512719310805678507310572577651976549083309559472162855057929922484174017055338853601 : Int) * 4226015867670142792663828584956587114965129784783288416902744457924555525094816778793858388034496517176412216051634794684693114192332490264605921 = (242739790018847945078696085039771502220972512719310805678507310572577651976549083309559472162855057929922484174017055338853601 : Int) * 4226015867670142792663828584956587114965129784783288416902744457924555525094816778793858388034496517176412216051634794684693114192332490264605921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P05LogP5 * (q11EdgeS005G036082P05LogY ^ 2)) = q11EdgeS005G036082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P05LogY ^ 2) 5 q11EdgeS005G036082P05LogP5 q11EdgeS005G036082P05LogP6 q11EdgeS005G036082P05LogP5_exact hBridge19
def q11EdgeS005G036082P05LogPositive : QI := ⟨((54817672117 : Rat) / 1099511627776), ((54817672119 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G036082P05LogPositive_exact : logPos q11EdgeS005G036082P05LogArgument q11EdgeS005G036082P05LogK = q11EdgeS005G036082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G036082P05LogArgument q11EdgeS005G036082P05LogK q11EdgeS005G036082P05LogDown q11EdgeS005G036082P05LogUp q11EdgeS005G036082P05LogY q11EdgeS005G036082P05LogH0 q11EdgeS005G036082P05LogP6 q11EdgeS005G036082P05LogPositive
    q11EdgeS005G036082P05LogDown_exact q11EdgeS005G036082P05LogUp_exact q11EdgeS005G036082P05LogY_exact q11EdgeS005G036082P05LogH0_exact q11EdgeS005G036082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P05LogDown = N3.frac (577859400439) (549755813888) := by simp only [q11EdgeS005G036082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082P05LogUp = N3.frac (1155718800879) (1099511627776) := by simp only [q11EdgeS005G036082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082P05LogY = N3.frac (28103586551) (1127615214327) := by simp only [q11EdgeS005G036082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G036082P05LogH0 = N3.frac (60945360488646404052285077882374051995524458248538046649612796572594729687862910182708962326910725779924616147748648393628) (60932739511167728009483854426489480368016366336953866163403846746735526533025134692110363298111056696551773391010946903565) := by simp only [q11EdgeS005G036082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082P05LogP6 = N3.frac (242739790018847945078696085039771502220972512719310805678507310572577651976549083309559472162855057929922484174017055338853601) (4226015867670142792663828584956587114965129784783288416902744457924555525094816778793858388034496517176412216051634794684693114192332490264605921) := by simp only [q11EdgeS005G036082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (577859400439 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G036082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1127615214327 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1127615214327 ≤ (28103586551 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G036082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (60932739511167728009483854426489480368016366336953866163403846746735526533025134692110363298111056696551773391010946903565 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (68708684123416658829459777597772003071391633762887981694157901853176442439122332499522070466337333791130676554156744467866664475375755 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28103586551 : Int) * (60945360488646404052285077882374051995524458248538046649612796572594729687862910182708962326910725779924616147748648393628 : Int) * (68708684123416658829459777597772003071391633762887981694157901853176442439122332499522070466337333791130676554156744467866664475375755 : Int) = (1712783213374569869118310815593074967612795877025174863233868799115072140429304510542500546397733938406338428163706343923591614897028 : Int) * 1127615214327 * 60932739511167728009483854426489480368016366336953866163403846746735526533025134692110363298111056696551773391010946903565 := by decide +kernel
  have hBridge21 : (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogH0) = N3.frac (1712783213374569869118310815593074967612795877025174863233868799115072140429304510542500546397733938406338428163706343923591614897028) (68708684123416658829459777597772003071391633762887981694157901853176442439122332499522070466337333791130676554156744467866664475375755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (68708684123416658829459777597772003071391633762887981694157901853176442439122332499522070466337333791130676554156744467866664475375755 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (68708684123416658829459777597772003071391633762887981694157901853176442439122332499522070466337333791130676554156744467866664475375755 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1712783213374569869118310815593074967612795877025174863233868799115072140429304510542500546397733938406338428163706343923591614897028 : Int) * (68708684123416658829459777597772003071391633762887981694157901853176442439122332499522070466337333791130676554156744467866664475375755 : Int) = (3425566426749139738236621631186149935225591754050349726467737598230144280858609021085001092795467876812676856327412687847183229794056 : Int) * 1 * 68708684123416658829459777597772003071391633762887981694157901853176442439122332499522070466337333791130676554156744467866664475375755 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogH0)) = N3.frac (3425566426749139738236621631186149935225591754050349726467737598230144280858609021085001092795467876812676856327412687847183229794056) (68708684123416658829459777597772003071391633762887981694157901853176442439122332499522070466337333791130676554156744467866664475375755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4226015867670142792663828584956587114965129784783288416902744457924555525094816778793858388034496517176412216051634794684693114192332490264605921 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4765319788372170935288317393086211107631851411399779151473644721437109112026003849016432374774805522485415097871965198707110866346208086509769246550608230167 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28103586551 : Int) * (242739790018847945078696085039771502220972512719310805678507310572577651976549083309559472162855057929922484174017055338853601 : Int) * (4765319788372170935288317393086211107631851411399779151473644721437109112026003849016432374774805522485415097871965198707110866346208086509769246550608230167 : Int) = (6821858698166259145827629932140074689930389738599099596455472483162673409491303385089914151610672287801695426705416060065628808821520151 : Int) * 1127615214327 * 4226015867670142792663828584956587114965129784783288416902744457924555525094816778793858388034496517176412216051634794684693114192332490264605921 := by decide +kernel
  have hBridge31 : (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogP6) = N3.frac (6821858698166259145827629932140074689930389738599099596455472483162673409491303385089914151610672287801695426705416060065628808821520151) (4765319788372170935288317393086211107631851411399779151473644721437109112026003849016432374774805522485415097871965198707110866346208086509769246550608230167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1127615214327 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (28103586551 : Int) * (28103586551 : Int) * (1271516071581726146062929 : Int) = (789811577029548075601 : Int) * 1127615214327 * 1127615214327 := by decide +kernel
  have hBridge36 : (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) = N3.frac (789811577029548075601) (1271516071581726146062929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G036082P05LogY ^ 2) = (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogY) := pow_two q11EdgeS005G036082P05LogY
  have hBridge38 : (q11EdgeS005G036082P05LogY ^ 2) = N3.frac (789811577029548075601) (1271516071581726146062929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1271516071581726146062929 - (789811577029548075601 : Int) * 1) * (1271516071581726146062929 : Int) = (1270726260004696597987328 : Int) * 1 * 1271516071581726146062929 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G036082P05LogY ^ 2)) = N3.frac (1270726260004696597987328) (1271516071581726146062929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4765319788372170935288317393086211107631851411399779151473644721437109112026003849016432374774805522485415097871965198707110866346208086509769246550608230167 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1271516071581726146062929 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4762359774872363256197530636094279401498758014136354368650503919491243923469308460028220595334326994169957514610506404229250268287042615667520788069974278144 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1270726260004696597987328 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (6821858698166259145827629932140074689930389738599099596455472483162673409491303385089914151610672287801695426705416060065628808821520151 : Int) * 1271516071581726146062929 * (4762359774872363256197530636094279401498758014136354368650503919491243923469308460028220595334326994169957514610506404229250268287042615667520788069974278144 : Int) = (6821858698166259145827629932140074689930389738599099596455472483162673409491303385089914151610672287801695426705416060065628808821520151 : Int) * 4765319788372170935288317393086211107631851411399779151473644721437109112026003849016432374774805522485415097871965198707110866346208086509769246550608230167 * (1270726260004696597987328 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogP6) / ((1 : Rat) - (q11EdgeS005G036082P05LogY ^ 2))) = N3.frac (6821858698166259145827629932140074689930389738599099596455472483162673409491303385089914151610672287801695426705416060065628808821520151) (4762359774872363256197530636094279401498758014136354368650503919491243923469308460028220595334326994169957514610506404229250268287042615667520788069974278144) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4762359774872363256197530636094279401498758014136354368650503919491243923469308460028220595334326994169957514610506404229250268287042615667520788069974278144 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2381179887436181628098765318047139700749379007068177184325251959745621961734654230014110297667163497084978757305253202114625134143521307833760394034987139072 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (6821858698166259145827629932140074689930389738599099596455472483162673409491303385089914151610672287801695426705416060065628808821520151 : Int) * (2381179887436181628098765318047139700749379007068177184325251959745621961734654230014110297667163497084978757305253202114625134143521307833760394034987139072 : Int) = (6821858698166259145827629932140074689930389738599099596455472483162673409491303385089914151610672287801695426705416060065628808821520151 : Int) * 1 * 4762359774872363256197530636094279401498758014136354368650503919491243923469308460028220595334326994169957514610506404229250268287042615667520788069974278144 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogP6) / ((1 : Rat) - (q11EdgeS005G036082P05LogY ^ 2)))) = N3.frac (6821858698166259145827629932140074689930389738599099596455472483162673409491303385089914151610672287801695426705416060065628808821520151) (2381179887436181628098765318047139700749379007068177184325251959745621961734654230014110297667163497084978757305253202114625134143521307833760394034987139072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G036082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G036082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G036082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G036082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1155718800879 : Int) * 549755813888 - (577859400439 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G036082P05LogUp - q11EdgeS005G036082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1155718800878 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (577859400439 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1155718800878 : Int) = (1 : Int) * 1099511627776 * (577859400439 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G036082P05LogUp - q11EdgeS005G036082P05LogDown) / q11EdgeS005G036082P05LogDown) = N3.frac (1) (1155718800878) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (68708684123416658829459777597772003071391633762887981694157901853176442439122332499522070466337333791130676554156744467866664475375755 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2381179887436181628098765318047139700749379007068177184325251959745621961734654230014110297667163497084978757305253202114625134143521307833760394034987139072 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((3425566426749139738236621631186149935225591754050349726467737598230144280858609021085001092795467876812676856327412687847183229794056 : Int) * 2381179887436181628098765318047139700749379007068177184325251959745621961734654230014110297667163497084978757305253202114625134143521307833760394034987139072 - (6821858698166259145827629932140074689930389738599099596455472483162673409491303385089914151610672287801695426705416060065628808821520151 : Int) * 68708684123416658829459777597772003071391633762887981694157901853176442439122332499522070466337333791130676554156744467866664475375755) * (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 : Int) = (6529435820790880208882992139904105566337444762753791659165951376243564651710583751161089223220079294569372907492746457972459706204889240585657612415122975247 : Int) * 68708684123416658829459777597772003071391633762887981694157901853176442439122332499522070466337333791130676554156744467866664475375755 * 2381179887436181628098765318047139700749379007068177184325251959745621961734654230014110297667163497084978757305253202114625134143521307833760394034987139072 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogP6) / ((1 : Rat) - (q11EdgeS005G036082P05LogY ^ 2))))) = N3.frac (6529435820790880208882992139904105566337444762753791659165951376243564651710583751161089223220079294569372907492746457972459706204889240585657612415122975247) (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G036082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((6529435820790880208882992139904105566337444762753791659165951376243564651710583751161089223220079294569372907492746457972459706204889240585657612415122975247 : Int) * 1 + (0 : Int) * 130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960) * (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 : Int) = (6529435820790880208882992139904105566337444762753791659165951376243564651710583751161089223220079294569372907492746457972459706204889240585657612415122975247 : Int) * 130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogP6) / ((1 : Rat) - (q11EdgeS005G036082P05LogY ^ 2))))) + ((q11EdgeS005G036082P05LogK : Rat) * L2.lo)) = N3.frac (6529435820790880208882992139904105566337444762753791659165951376243564651710583751161089223220079294569372907492746457972459706204889240585657612415122975247) (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (68708684123416658829459777597772003071391633762887981694157901853176442439122332499522070466337333791130676554156744467866664475375755 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (2381179887436181628098765318047139700749379007068177184325251959745621961734654230014110297667163497084978757305253202114625134143521307833760394034987139072 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((3425566426749139738236621631186149935225591754050349726467737598230144280858609021085001092795467876812676856327412687847183229794056 : Int) * 2381179887436181628098765318047139700749379007068177184325251959745621961734654230014110297667163497084978757305253202114625134143521307833760394034987139072 + (6821858698166259145827629932140074689930389738599099596455472483162673409491303385089914151610672287801695426705416060065628808821520151 : Int) * 68708684123416658829459777597772003071391633762887981694157901853176442439122332499522070466337333791130676554156744467866664475375755) * (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 : Int) = (6529435820790880209633396596702394072378484055289199875058294247489465607320685724308983298264122666929263464169920409630646203142485007192876781385490191857 : Int) * 68708684123416658829459777597772003071391633762887981694157901853176442439122332499522070466337333791130676554156744467866664475375755 * 2381179887436181628098765318047139700749379007068177184325251959745621961734654230014110297667163497084978757305253202114625134143521307833760394034987139072 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogP6) / ((1 : Rat) - (q11EdgeS005G036082P05LogY ^ 2))))) = N3.frac (6529435820790880209633396596702394072378484055289199875058294247489465607320685724308983298264122666929263464169920409630646203142485007192876781385490191857) (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1155718800878 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((6529435820790880209633396596702394072378484055289199875058294247489465607320685724308983298264122666929263464169920409630646203142485007192876781385490191857 : Int) * 1155718800878 + (1 : Int) * 130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960) * (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 : Int) = (6529435820904199205317723884044775916652351906421118705222625754646401874604924040082547543651137794589983970104029318685029764235854445968048825559432648177 : Int) * 130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 * 1155718800878 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogP6) / ((1 : Rat) - (q11EdgeS005G036082P05LogY ^ 2))))) + ((q11EdgeS005G036082P05LogUp - q11EdgeS005G036082P05LogDown) / q11EdgeS005G036082P05LogDown)) = N3.frac (6529435820904199205317723884044775916652351906421118705222625754646401874604924040082547543651137794589983970104029318685029764235854445968048825559432648177) (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G036082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((6529435820904199205317723884044775916652351906421118705222625754646401874604924040082547543651137794589983970104029318685029764235854445968048825559432648177 : Int) * 1 + (0 : Int) * 130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960) * (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 : Int) = (6529435820904199205317723884044775916652351906421118705222625754646401874604924040082547543651137794589983970104029318685029764235854445968048825559432648177 : Int) * 130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogP6) / ((1 : Rat) - (q11EdgeS005G036082P05LogY ^ 2))))) + ((q11EdgeS005G036082P05LogUp - q11EdgeS005G036082P05LogDown) / q11EdgeS005G036082P05LogDown)) + ((q11EdgeS005G036082P05LogK : Rat) * L2.hi)) = N3.frac (6529435820904199205317723884044775916652351906421118705222625754646401874604924040082547543651137794589983970104029318685029764235854445968048825559432648177) (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 : Nat) := by decide +kernel
  have hInt113 : (54817672117 : Int) * 130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 ≤ (6529435820790880208882992139904105566337444762753791659165951376243564651710583751161089223220079294569372907492746457972459706204889240585657612415122975247 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (6529435820790880208882992139904105566337444762753791659165951376243564651710583751161089223220079294569372907492746457972459706204889240585657612415122975247 : Int) * 1099511627776 < ((54817672117 : Int)+1) * 130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogP6) / ((1 : Rat) - (q11EdgeS005G036082P05LogY ^ 2))))) + ((q11EdgeS005G036082P05LogK : Rat) * L2.lo))) = N3.frac (54817672117) 1099511627776 := root129_rdn_cert (54817672117 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 : Nat) := by decide +kernel
  have hInt117 : ((54817672119 : Int)-1) * 130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 < (6529435820904199205317723884044775916652351906421118705222625754646401874604924040082547543651137794589983970104029318685029764235854445968048825559432648177 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (6529435820904199205317723884044775916652351906421118705222625754646401874604924040082547543651137794589983970104029318685029764235854445968048825559432648177 : Int) * 1099511627776 ≤ (54817672119 : Int) * 130964893808989989545432092492592683541215845388749745137888857786009207895405982650776066371693992339673831651788926116304382377893671930856821671924292648960 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogP6) / ((1 : Rat) - (q11EdgeS005G036082P05LogY ^ 2))))) + ((q11EdgeS005G036082P05LogUp - q11EdgeS005G036082P05LogDown) / q11EdgeS005G036082P05LogDown)) + ((q11EdgeS005G036082P05LogK : Rat) * L2.hi))) = N3.frac (54817672119) 1099511627776 := root129_rup_cert (54817672119 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G036082P05LogPositive.lo = N3.frac (54817672117) (1099511627776) := by simp only [q11EdgeS005G036082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G036082P05LogPositive.hi = N3.frac (54817672119) (1099511627776) := by simp only [q11EdgeS005G036082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (54817672117 : Int) * 1099511627776 = (54817672117 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogP6) / ((1 : Rat) - (q11EdgeS005G036082P05LogY ^ 2))))) + ((q11EdgeS005G036082P05LogK : Rat) * L2.lo))) = q11EdgeS005G036082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (54817672119 : Int) * 1099511627776 = (54817672119 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P05LogY * q11EdgeS005G036082P05LogP6) / ((1 : Rat) - (q11EdgeS005G036082P05LogY ^ 2))))) + ((q11EdgeS005G036082P05LogUp - q11EdgeS005G036082P05LogDown) / q11EdgeS005G036082P05LogDown)) + ((q11EdgeS005G036082P05LogK : Rat) * L2.hi))) = q11EdgeS005G036082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G036082P05LogValue : QI := ⟨((54817672117 : Rat) / 1099511627776), ((54817672119 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G036082P05LogValue_exact : logI q11EdgeS005G036082P05LogArgument = q11EdgeS005G036082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G036082P05LogArgument q11EdgeS005G036082P05LogK q11EdgeS005G036082P05LogPositive q11EdgeS005G036082P05LogValue q11EdgeS005G036082P05LogK_exact q11EdgeS005G036082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P05LogArgument = N3.frac (121237684983818104030654986684242311119661640729) (115341417188170818972910424725937121106506250000) := by simp only [q11EdgeS005G036082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (115341417188170818972910424725937121106506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 115341417188170818972910424725937121106506250000 < (121237684983818104030654986684242311119661640729 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G036082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082P05LogPositive.lo = N3.frac (54817672117) (1099511627776) := by simp only [q11EdgeS005G036082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G036082P05LogPositive.hi = N3.frac (54817672119) (1099511627776) := by simp only [q11EdgeS005G036082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G036082P05LogValue.lo = N3.frac (54817672117) (1099511627776) := by simp only [q11EdgeS005G036082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G036082P05LogValue.hi = N3.frac (54817672119) (1099511627776) := by simp only [q11EdgeS005G036082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (54817672117 : Int) * 1099511627776 = (54817672117 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082P05LogPositive.lo = q11EdgeS005G036082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (54817672119 : Int) * 1099511627776 = (54817672119 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G036082P05LogPositive.hi = q11EdgeS005G036082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G036082P05AtanMagnitude : Rat := ((341786430127723351433723 : Rat) / 66480983479225000000000)
def q11EdgeS005G036082P05AtanReduced : Rat := ((66480983479225000000000 : Rat) / 341786430127723351433723)
def q11EdgeS005G036082P05AtanRatio : Rat := ((-75862496210823351433723 : Rat) / 1433626703990118405734892)
def q11EdgeS005G036082P05AtanDown : Rat := ((-7272787301 : Rat) / 137438953472)
def q11EdgeS005G036082P05AtanUp : Rat := ((-58182298407 : Rat) / 1099511627776)
def q11EdgeS005G036082P05AtanIndex : Nat := 1
theorem q11EdgeS005G036082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G036082P05AtanArgument = q11EdgeS005G036082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G036082P05AtanArgument = N3.frac (-341786430127723351433723) (66480983479225000000000) := by simp only [q11EdgeS005G036082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (66480983479225000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-341786430127723351433723 : Int) * 1 < (0 : Int) * 66480983479225000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G036082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G036082P05AtanArgument) = N3.frac (341786430127723351433723) (66480983479225000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-341786430127723351433723) (66480983479225000000000))
  have hBridge8 : q11EdgeS005G036082P05AtanMagnitude = N3.frac (341786430127723351433723) (66480983479225000000000) := by simp only [q11EdgeS005G036082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (66480983479225000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (66480983479225000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (341786430127723351433723 : Int) * 66480983479225000000000 = (341786430127723351433723 : Int) * 66480983479225000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G036082P05AtanArgument) = q11EdgeS005G036082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G036082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G036082P05AtanMagnitude = q11EdgeS005G036082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G036082P05AtanMagnitude = N3.frac (341786430127723351433723) (66480983479225000000000) := by simp only [q11EdgeS005G036082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (66480983479225000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 66480983479225000000000 < (341786430127723351433723 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G036082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (66480983479225000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (341786430127723351433723 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (341786430127723351433723 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 66480983479225000000000 * (341786430127723351433723 : Int) = (66480983479225000000000 : Int) * 1 * (341786430127723351433723 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G036082P05AtanMagnitude) = N3.frac (66480983479225000000000) (341786430127723351433723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G036082P05AtanReduced = N3.frac (66480983479225000000000) (341786430127723351433723) := by simp only [q11EdgeS005G036082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (341786430127723351433723 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (341786430127723351433723 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (66480983479225000000000 : Int) * 341786430127723351433723 = (66480983479225000000000 : Int) * 341786430127723351433723 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G036082P05AtanMagnitude) = q11EdgeS005G036082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G036082P05AtanIndex_exact : atIdx q11EdgeS005G036082P05AtanReduced = q11EdgeS005G036082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G036082P05AtanReduced = N3.frac (66480983479225000000000) (341786430127723351433723) := by simp only [q11EdgeS005G036082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (341786430127723351433723 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 341786430127723351433723 ≤ (66480983479225000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G036082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (341786430127723351433723 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (66480983479225000000000 : Int) * 8 < (3 : Int) * 341786430127723351433723 := by decide +kernel
  have hBridge25 : q11EdgeS005G036082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G036082P05AtanIndex]
theorem q11EdgeS005G036082P05AtanRatio_exact : (q11EdgeS005G036082P05AtanReduced - (q11EdgeS005G036082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G036082P05AtanReduced * ((q11EdgeS005G036082P05AtanIndex : Rat) / 4)) = q11EdgeS005G036082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G036082P05AtanReduced = N3.frac (66480983479225000000000) (341786430127723351433723) := by simp only [q11EdgeS005G036082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G036082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G036082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G036082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G036082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (341786430127723351433723 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1367145720510893405734892 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((66480983479225000000000 : Int) * 4 - (1 : Int) * 341786430127723351433723) * (1367145720510893405734892 : Int) = (-75862496210823351433723 : Int) * 341786430127723351433723 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082P05AtanReduced - ((q11EdgeS005G036082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-75862496210823351433723) (1367145720510893405734892) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (341786430127723351433723 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (341786430127723351433723 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66480983479225000000000 : Int) * (1 : Int) * (341786430127723351433723 : Int) = (16620245869806250000000 : Int) * 341786430127723351433723 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P05AtanReduced * ((q11EdgeS005G036082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (16620245869806250000000) (341786430127723351433723) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (341786430127723351433723 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (341786430127723351433723 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 341786430127723351433723 + (16620245869806250000000 : Int) * 1) * (341786430127723351433723 : Int) = (358406675997529601433723 : Int) * 1 * 341786430127723351433723 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G036082P05AtanReduced * ((q11EdgeS005G036082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (358406675997529601433723) (341786430127723351433723) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1367145720510893405734892 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (341786430127723351433723 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1433626703990118405734892 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (358406675997529601433723 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-75862496210823351433723 : Int) * 341786430127723351433723 * (1433626703990118405734892 : Int) = (-75862496210823351433723 : Int) * 1367145720510893405734892 * (358406675997529601433723 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G036082P05AtanReduced - ((q11EdgeS005G036082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082P05AtanReduced * ((q11EdgeS005G036082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-75862496210823351433723) (1433626703990118405734892) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G036082P05AtanRatio = N3.frac (-75862496210823351433723) (1433626703990118405734892) := by simp only [q11EdgeS005G036082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1433626703990118405734892 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1433626703990118405734892 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-75862496210823351433723 : Int) * 1433626703990118405734892 = (-75862496210823351433723 : Int) * 1433626703990118405734892 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G036082P05AtanReduced - ((q11EdgeS005G036082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082P05AtanReduced * ((q11EdgeS005G036082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G036082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G036082P05AtanDown_exact : rdn q11EdgeS005G036082P05AtanRatio = q11EdgeS005G036082P05AtanDown := by
  have hBridge1 : q11EdgeS005G036082P05AtanRatio = N3.frac (-75862496210823351433723) (1433626703990118405734892) := by simp only [q11EdgeS005G036082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1433626703990118405734892 : Nat) := by decide +kernel
  have hInt3 : (-58182298408 : Int) * 1433626703990118405734892 ≤ (-75862496210823351433723 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-75862496210823351433723 : Int) * 1099511627776 < ((-58182298408 : Int)+1) * 1433626703990118405734892 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G036082P05AtanRatio) = N3.frac (-58182298408) 1099511627776 := root129_rdn_cert (-58182298408 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082P05AtanDown = N3.frac (-7272787301) (137438953472) := by simp only [q11EdgeS005G036082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-58182298408 : Int) * 137438953472 = (-7272787301 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G036082P05AtanRatio) = q11EdgeS005G036082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G036082P05AtanUp_exact : rup q11EdgeS005G036082P05AtanRatio = q11EdgeS005G036082P05AtanUp := by
  have hBridge1 : q11EdgeS005G036082P05AtanRatio = N3.frac (-75862496210823351433723) (1433626703990118405734892) := by simp only [q11EdgeS005G036082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1433626703990118405734892 : Nat) := by decide +kernel
  have hInt3 : ((-58182298407 : Int)-1) * 1433626703990118405734892 < (-75862496210823351433723 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-75862496210823351433723 : Int) * 1099511627776 ≤ (-58182298407 : Int) * 1433626703990118405734892 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G036082P05AtanRatio) = N3.frac (-58182298407) 1099511627776 := root129_rup_cert (-58182298407 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082P05AtanUp = N3.frac (-58182298407) (1099511627776) := by simp only [q11EdgeS005G036082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-58182298407 : Int) * 1099511627776 = (-58182298407 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G036082P05AtanRatio) = q11EdgeS005G036082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G036082P05AtanH0 : Rat := ((8325239989892423053760181921845939655122302602045619936061053632305883928764831482006840949641765594989096548868957 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G036082P05AtanH1 : Rat := ((146801972379836035979348712463000006461004615322184777313566260649486335859803735028600541403 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G036082P05AtanH2 : Rat := ((4661488920586394043910469394482747650762331089449117272651113085842477 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G036082P05AtanH3 : Rat := ((35247623737505827581231128868604347192672207439 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G036082P05AtanH4 : Rat := ((207308084330134107621215 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G036082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082P05AtanP1 : Rat := ((52893435125586864601 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G036082P05AtanP2 : Rat := ((2797715479384666335025649430309906889201 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G036082P05AtanP3 : Rat := ((147980782208683003889971309287313228766428357398003096073801 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G036082P05AtanP4 : Rat := ((7827211903588573360650886735713181711637708772353622266888199890834240890418401 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G036082P05AtanP5 : Rat := ((414008125036683473333632863902625809216296115289770473947647944916435061606510607737028404625923001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G036082P05AtanP6 : Rat := ((21898311903093672255042588724342729147487487465247018882287800369351898783441200748734950247175366834245268981238587601 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G036082P05AtanH6_exact : hsum (-q11EdgeS005G036082P05AtanDown ^ 2) 6 0 = q11EdgeS005G036082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G036082P05AtanDown = N3.frac (-7272787301) (137438953472) := by simp only [q11EdgeS005G036082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7272787301 : Int) * (-7272787301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52893435125586864601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P05AtanDown ^ 2) = (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) := pow_two q11EdgeS005G036082P05AtanDown
  have hBridge8 : (q11EdgeS005G036082P05AtanDown ^ 2) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P05AtanDown ^ 2)) = N3.frac (-52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G036082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G036082P05AtanH5_exact : hsum (-q11EdgeS005G036082P05AtanDown ^ 2) 5 1 = q11EdgeS005G036082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G036082P05AtanDown = N3.frac (-7272787301) (137438953472) := by simp only [q11EdgeS005G036082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7272787301 : Int) * (-7272787301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52893435125586864601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P05AtanDown ^ 2) = (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) := pow_two q11EdgeS005G036082P05AtanDown
  have hBridge8 : (q11EdgeS005G036082P05AtanDown ^ 2) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P05AtanDown ^ 2)) = N3.frac (-52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-52893435125586864601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P05AtanDown ^ 2)) * q11EdgeS005G036082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082P05AtanDown ^ 2)) * q11EdgeS005G036082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082P05AtanDown ^ 2)) * q11EdgeS005G036082P05AtanH6)) = q11EdgeS005G036082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P05AtanDown ^ 2) 5 0 q11EdgeS005G036082P05AtanH6 q11EdgeS005G036082P05AtanH5 q11EdgeS005G036082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7c5148cf7b46ede8 : q11EdgeS005G036082P05AtanH4 = N3.frac (207308084330134107621215) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G036082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P05AtanH4_exact : hsum (-q11EdgeS005G036082P05AtanDown ^ 2) 4 2 = q11EdgeS005G036082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G036082P05AtanDown = N3.frac (-7272787301) (137438953472) := by simp only [q11EdgeS005G036082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7272787301 : Int) * (-7272787301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52893435125586864601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P05AtanDown ^ 2) = (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) := pow_two q11EdgeS005G036082P05AtanDown
  have hBridge8 : (q11EdgeS005G036082P05AtanDown ^ 2) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P05AtanDown ^ 2)) = N3.frac (-52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P05AtanH4 = N3.frac (207308084330134107621215) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7c5148cf7b46ede8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-52893435125586864601 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-52893435125586864601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P05AtanDown ^ 2)) * q11EdgeS005G036082P05AtanH5) = N3.frac (-52893435125586864601) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-52893435125586864601 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207308084330134107621215 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082P05AtanDown ^ 2)) * q11EdgeS005G036082P05AtanH5)) = N3.frac (207308084330134107621215) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207308084330134107621215 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207308084330134107621215 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082P05AtanDown ^ 2)) * q11EdgeS005G036082P05AtanH5)) = q11EdgeS005G036082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P05AtanDown ^ 2) 4 1 q11EdgeS005G036082P05AtanH5 q11EdgeS005G036082P05AtanH4 q11EdgeS005G036082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f72b1d409395d39f : q11EdgeS005G036082P05AtanH3 = N3.frac (35247623737505827581231128868604347192672207439) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G036082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P05AtanH3_exact : hsum (-q11EdgeS005G036082P05AtanDown ^ 2) 3 3 = q11EdgeS005G036082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G036082P05AtanDown = N3.frac (-7272787301) (137438953472) := by simp only [q11EdgeS005G036082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7272787301 : Int) * (-7272787301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52893435125586864601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P05AtanDown ^ 2) = (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) := pow_two q11EdgeS005G036082P05AtanDown
  have hBridge8 : (q11EdgeS005G036082P05AtanDown ^ 2) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P05AtanDown ^ 2)) = N3.frac (-52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P05AtanH3 = N3.frac (35247623737505827581231128868604347192672207439) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f72b1d409395d39f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P05AtanH4 = N3.frac (207308084330134107621215) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7c5148cf7b46ede8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-52893435125586864601 : Int) * (207308084330134107621215 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-10965236709525639280206982181522490400110215 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P05AtanDown ^ 2)) * q11EdgeS005G036082P05AtanH4) = N3.frac (-10965236709525639280206982181522490400110215) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-10965236709525639280206982181522490400110215 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35247623737505827581231128868604347192672207439 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082P05AtanDown ^ 2)) * q11EdgeS005G036082P05AtanH4)) = N3.frac (35247623737505827581231128868604347192672207439) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35247623737505827581231128868604347192672207439 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35247623737505827581231128868604347192672207439 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082P05AtanDown ^ 2)) * q11EdgeS005G036082P05AtanH4)) = q11EdgeS005G036082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P05AtanDown ^ 2) 3 2 q11EdgeS005G036082P05AtanH4 q11EdgeS005G036082P05AtanH3 q11EdgeS005G036082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7dadcdbb922ee2f8 : q11EdgeS005G036082P05AtanH2 = N3.frac (4661488920586394043910469394482747650762331089449117272651113085842477) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G036082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P05AtanH2_exact : hsum (-q11EdgeS005G036082P05AtanDown ^ 2) 2 4 = q11EdgeS005G036082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G036082P05AtanDown = N3.frac (-7272787301) (137438953472) := by simp only [q11EdgeS005G036082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7272787301 : Int) * (-7272787301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52893435125586864601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P05AtanDown ^ 2) = (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) := pow_two q11EdgeS005G036082P05AtanDown
  have hBridge8 : (q11EdgeS005G036082P05AtanDown ^ 2) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P05AtanDown ^ 2)) = N3.frac (-52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P05AtanH2 = N3.frac (4661488920586394043910469394482747650762331089449117272651113085842477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7dadcdbb922ee2f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P05AtanH3 = N3.frac (35247623737505827581231128868604347192672207439) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f72b1d409395d39f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-52893435125586864601 : Int) * (35247623737505827581231128868604347192672207439 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1864367899490860103118193868680672689060836351207381940017477966839 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P05AtanDown ^ 2)) * q11EdgeS005G036082P05AtanH3) = N3.frac (-1864367899490860103118193868680672689060836351207381940017477966839) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1864367899490860103118193868680672689060836351207381940017477966839 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4661488920586394043910469394482747650762331089449117272651113085842477 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082P05AtanDown ^ 2)) * q11EdgeS005G036082P05AtanH3)) = N3.frac (4661488920586394043910469394482747650762331089449117272651113085842477) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4661488920586394043910469394482747650762331089449117272651113085842477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4661488920586394043910469394482747650762331089449117272651113085842477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082P05AtanDown ^ 2)) * q11EdgeS005G036082P05AtanH3)) = q11EdgeS005G036082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P05AtanDown ^ 2) 2 3 q11EdgeS005G036082P05AtanH3 q11EdgeS005G036082P05AtanH2 q11EdgeS005G036082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e20fbd4c7fa6199a : q11EdgeS005G036082P05AtanH1 = N3.frac (146801972379836035979348712463000006461004615322184777313566260649486335859803735028600541403) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G036082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P05AtanH1_exact : hsum (-q11EdgeS005G036082P05AtanDown ^ 2) 1 5 = q11EdgeS005G036082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G036082P05AtanDown = N3.frac (-7272787301) (137438953472) := by simp only [q11EdgeS005G036082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7272787301 : Int) * (-7272787301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52893435125586864601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P05AtanDown ^ 2) = (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) := pow_two q11EdgeS005G036082P05AtanDown
  have hBridge8 : (q11EdgeS005G036082P05AtanDown ^ 2) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P05AtanDown ^ 2)) = N3.frac (-52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P05AtanH1 = N3.frac (146801972379836035979348712463000006461004615322184777313566260649486335859803735028600541403) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e20fbd4c7fa6199a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P05AtanH2 = N3.frac (4661488920586394043910469394482747650762331089449117272651113085842477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7dadcdbb922ee2f8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-52893435125586864601 : Int) * (4661488920586394043910469394482747650762331089449117272651113085842477 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-246562161809678373154710669051979539898259345574995779230128038283064216862133449013456677 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P05AtanDown ^ 2)) * q11EdgeS005G036082P05AtanH2) = N3.frac (-246562161809678373154710669051979539898259345574995779230128038283064216862133449013456677) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-246562161809678373154710669051979539898259345574995779230128038283064216862133449013456677 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146801972379836035979348712463000006461004615322184777313566260649486335859803735028600541403 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082P05AtanDown ^ 2)) * q11EdgeS005G036082P05AtanH2)) = N3.frac (146801972379836035979348712463000006461004615322184777313566260649486335859803735028600541403) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146801972379836035979348712463000006461004615322184777313566260649486335859803735028600541403 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146801972379836035979348712463000006461004615322184777313566260649486335859803735028600541403 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082P05AtanDown ^ 2)) * q11EdgeS005G036082P05AtanH2)) = q11EdgeS005G036082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P05AtanDown ^ 2) 1 4 q11EdgeS005G036082P05AtanH2 q11EdgeS005G036082P05AtanH1 q11EdgeS005G036082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_53224a24cfd4b16b : q11EdgeS005G036082P05AtanH0 = N3.frac (8325239989892423053760181921845939655122302602045619936061053632305883928764831482006840949641765594989096548868957) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G036082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P05AtanH0_exact : hsum (-q11EdgeS005G036082P05AtanDown ^ 2) 0 6 = q11EdgeS005G036082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G036082P05AtanDown = N3.frac (-7272787301) (137438953472) := by simp only [q11EdgeS005G036082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7272787301 : Int) * (-7272787301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52893435125586864601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P05AtanDown ^ 2) = (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) := pow_two q11EdgeS005G036082P05AtanDown
  have hBridge8 : (q11EdgeS005G036082P05AtanDown ^ 2) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P05AtanDown ^ 2)) = N3.frac (-52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P05AtanH0 = N3.frac (8325239989892423053760181921845939655122302602045619936061053632305883928764831482006840949641765594989096548868957) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_53224a24cfd4b16b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P05AtanH1 = N3.frac (146801972379836035979348712463000006461004615322184777313566260649486335859803735028600541403) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e20fbd4c7fa6199a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-52893435125586864601 : Int) * (146801972379836035979348712463000006461004615322184777313566260649486335859803735028600541403 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-7764860602381052108157552458114411930999190688924296387727901245838845785817612753317288467135326360693855575203 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P05AtanDown ^ 2)) * q11EdgeS005G036082P05AtanH1) = N3.frac (-7764860602381052108157552458114411930999190688924296387727901245838845785817612753317288467135326360693855575203) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-7764860602381052108157552458114411930999190688924296387727901245838845785817612753317288467135326360693855575203 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8325239989892423053760181921845939655122302602045619936061053632305883928764831482006840949641765594989096548868957 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082P05AtanDown ^ 2)) * q11EdgeS005G036082P05AtanH1)) = N3.frac (8325239989892423053760181921845939655122302602045619936061053632305883928764831482006840949641765594989096548868957) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8325239989892423053760181921845939655122302602045619936061053632305883928764831482006840949641765594989096548868957 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8325239989892423053760181921845939655122302602045619936061053632305883928764831482006840949641765594989096548868957 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082P05AtanDown ^ 2)) * q11EdgeS005G036082P05AtanH1)) = q11EdgeS005G036082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P05AtanDown ^ 2) 0 5 q11EdgeS005G036082P05AtanH1 q11EdgeS005G036082P05AtanH0 q11EdgeS005G036082P05AtanH1_exact hBridge33
theorem q11EdgeS005G036082P05AtanP0_exact : (q11EdgeS005G036082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G036082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G036082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_69046ddce346b302 : q11EdgeS005G036082P05AtanP1 = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G036082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P05AtanP1_exact : (q11EdgeS005G036082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G036082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G036082P05AtanP1 = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_69046ddce346b302
  have hBridge2 : q11EdgeS005G036082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P05AtanDown = N3.frac (-7272787301) (137438953472) := by simp only [q11EdgeS005G036082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7272787301 : Int) * (-7272787301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52893435125586864601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P05AtanDown ^ 2) = (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) := pow_two q11EdgeS005G036082P05AtanDown
  have hBridge10 : (q11EdgeS005G036082P05AtanDown ^ 2) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (52893435125586864601 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52893435125586864601 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P05AtanP0 * (q11EdgeS005G036082P05AtanDown ^ 2)) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52893435125586864601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (52893435125586864601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P05AtanP0 * (q11EdgeS005G036082P05AtanDown ^ 2)) = q11EdgeS005G036082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P05AtanDown ^ 2) 0 q11EdgeS005G036082P05AtanP0 q11EdgeS005G036082P05AtanP1 q11EdgeS005G036082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_90222682a48ad1b5 : q11EdgeS005G036082P05AtanP2 = N3.frac (2797715479384666335025649430309906889201) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G036082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P05AtanP2_exact : (q11EdgeS005G036082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G036082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G036082P05AtanP2 = N3.frac (2797715479384666335025649430309906889201) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_90222682a48ad1b5
  have hBridge2 : q11EdgeS005G036082P05AtanP1 = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_69046ddce346b302
  have hBridge3 : q11EdgeS005G036082P05AtanDown = N3.frac (-7272787301) (137438953472) := by simp only [q11EdgeS005G036082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7272787301 : Int) * (-7272787301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52893435125586864601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P05AtanDown ^ 2) = (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) := pow_two q11EdgeS005G036082P05AtanDown
  have hBridge10 : (q11EdgeS005G036082P05AtanDown ^ 2) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52893435125586864601 : Int) * (52893435125586864601 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (2797715479384666335025649430309906889201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P05AtanP1 * (q11EdgeS005G036082P05AtanDown ^ 2)) = N3.frac (2797715479384666335025649430309906889201) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2797715479384666335025649430309906889201 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (2797715479384666335025649430309906889201 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P05AtanP1 * (q11EdgeS005G036082P05AtanDown ^ 2)) = q11EdgeS005G036082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P05AtanDown ^ 2) 1 q11EdgeS005G036082P05AtanP1 q11EdgeS005G036082P05AtanP2 q11EdgeS005G036082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_87b616c2b2d59043 : q11EdgeS005G036082P05AtanP3 = N3.frac (147980782208683003889971309287313228766428357398003096073801) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G036082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P05AtanP3_exact : (q11EdgeS005G036082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G036082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G036082P05AtanP3 = N3.frac (147980782208683003889971309287313228766428357398003096073801) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_87b616c2b2d59043
  have hBridge2 : q11EdgeS005G036082P05AtanP2 = N3.frac (2797715479384666335025649430309906889201) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_90222682a48ad1b5
  have hBridge3 : q11EdgeS005G036082P05AtanDown = N3.frac (-7272787301) (137438953472) := by simp only [q11EdgeS005G036082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7272787301 : Int) * (-7272787301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52893435125586864601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P05AtanDown ^ 2) = (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) := pow_two q11EdgeS005G036082P05AtanDown
  have hBridge10 : (q11EdgeS005G036082P05AtanDown ^ 2) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2797715479384666335025649430309906889201 : Int) * (52893435125586864601 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (147980782208683003889971309287313228766428357398003096073801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P05AtanP2 * (q11EdgeS005G036082P05AtanDown ^ 2)) = N3.frac (147980782208683003889971309287313228766428357398003096073801) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147980782208683003889971309287313228766428357398003096073801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (147980782208683003889971309287313228766428357398003096073801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P05AtanP2 * (q11EdgeS005G036082P05AtanDown ^ 2)) = q11EdgeS005G036082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P05AtanDown ^ 2) 2 q11EdgeS005G036082P05AtanP2 q11EdgeS005G036082P05AtanP3 q11EdgeS005G036082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_74569a68d5e6b1cb : q11EdgeS005G036082P05AtanP4 = N3.frac (7827211903588573360650886735713181711637708772353622266888199890834240890418401) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G036082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P05AtanP4_exact : (q11EdgeS005G036082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G036082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G036082P05AtanP4 = N3.frac (7827211903588573360650886735713181711637708772353622266888199890834240890418401) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_74569a68d5e6b1cb
  have hBridge2 : q11EdgeS005G036082P05AtanP3 = N3.frac (147980782208683003889971309287313228766428357398003096073801) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_87b616c2b2d59043
  have hBridge3 : q11EdgeS005G036082P05AtanDown = N3.frac (-7272787301) (137438953472) := by simp only [q11EdgeS005G036082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7272787301 : Int) * (-7272787301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52893435125586864601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P05AtanDown ^ 2) = (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) := pow_two q11EdgeS005G036082P05AtanDown
  have hBridge10 : (q11EdgeS005G036082P05AtanDown ^ 2) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147980782208683003889971309287313228766428357398003096073801 : Int) * (52893435125586864601 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (7827211903588573360650886735713181711637708772353622266888199890834240890418401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P05AtanP3 * (q11EdgeS005G036082P05AtanDown ^ 2)) = N3.frac (7827211903588573360650886735713181711637708772353622266888199890834240890418401) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7827211903588573360650886735713181711637708772353622266888199890834240890418401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (7827211903588573360650886735713181711637708772353622266888199890834240890418401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P05AtanP3 * (q11EdgeS005G036082P05AtanDown ^ 2)) = q11EdgeS005G036082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P05AtanDown ^ 2) 3 q11EdgeS005G036082P05AtanP3 q11EdgeS005G036082P05AtanP4 q11EdgeS005G036082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_af8d69809ead6bf6 : q11EdgeS005G036082P05AtanP5 = N3.frac (414008125036683473333632863902625809216296115289770473947647944916435061606510607737028404625923001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G036082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P05AtanP5_exact : (q11EdgeS005G036082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G036082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G036082P05AtanP5 = N3.frac (414008125036683473333632863902625809216296115289770473947647944916435061606510607737028404625923001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_af8d69809ead6bf6
  have hBridge2 : q11EdgeS005G036082P05AtanP4 = N3.frac (7827211903588573360650886735713181711637708772353622266888199890834240890418401) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_74569a68d5e6b1cb
  have hBridge3 : q11EdgeS005G036082P05AtanDown = N3.frac (-7272787301) (137438953472) := by simp only [q11EdgeS005G036082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7272787301 : Int) * (-7272787301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52893435125586864601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P05AtanDown ^ 2) = (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) := pow_two q11EdgeS005G036082P05AtanDown
  have hBridge10 : (q11EdgeS005G036082P05AtanDown ^ 2) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7827211903588573360650886735713181711637708772353622266888199890834240890418401 : Int) * (52893435125586864601 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (414008125036683473333632863902625809216296115289770473947647944916435061606510607737028404625923001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P05AtanP4 * (q11EdgeS005G036082P05AtanDown ^ 2)) = N3.frac (414008125036683473333632863902625809216296115289770473947647944916435061606510607737028404625923001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (414008125036683473333632863902625809216296115289770473947647944916435061606510607737028404625923001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (414008125036683473333632863902625809216296115289770473947647944916435061606510607737028404625923001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P05AtanP4 * (q11EdgeS005G036082P05AtanDown ^ 2)) = q11EdgeS005G036082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P05AtanDown ^ 2) 4 q11EdgeS005G036082P05AtanP4 q11EdgeS005G036082P05AtanP5 q11EdgeS005G036082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1783d15fb472f1cc : q11EdgeS005G036082P05AtanP6 = N3.frac (21898311903093672255042588724342729147487487465247018882287800369351898783441200748734950247175366834245268981238587601) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G036082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P05AtanP6_exact : (q11EdgeS005G036082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G036082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G036082P05AtanP6 = N3.frac (21898311903093672255042588724342729147487487465247018882287800369351898783441200748734950247175366834245268981238587601) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_1783d15fb472f1cc
  have hBridge2 : q11EdgeS005G036082P05AtanP5 = N3.frac (414008125036683473333632863902625809216296115289770473947647944916435061606510607737028404625923001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_af8d69809ead6bf6
  have hBridge3 : q11EdgeS005G036082P05AtanDown = N3.frac (-7272787301) (137438953472) := by simp only [q11EdgeS005G036082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7272787301 : Int) * (-7272787301 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52893435125586864601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P05AtanDown ^ 2) = (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanDown) := pow_two q11EdgeS005G036082P05AtanDown
  have hBridge10 : (q11EdgeS005G036082P05AtanDown ^ 2) = N3.frac (52893435125586864601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (414008125036683473333632863902625809216296115289770473947647944916435061606510607737028404625923001 : Int) * (52893435125586864601 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (21898311903093672255042588724342729147487487465247018882287800369351898783441200748734950247175366834245268981238587601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P05AtanP5 * (q11EdgeS005G036082P05AtanDown ^ 2)) = N3.frac (21898311903093672255042588724342729147487487465247018882287800369351898783441200748734950247175366834245268981238587601) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21898311903093672255042588724342729147487487465247018882287800369351898783441200748734950247175366834245268981238587601 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (21898311903093672255042588724342729147487487465247018882287800369351898783441200748734950247175366834245268981238587601 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P05AtanP5 * (q11EdgeS005G036082P05AtanDown ^ 2)) = q11EdgeS005G036082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P05AtanDown ^ 2) 5 q11EdgeS005G036082P05AtanP5 q11EdgeS005G036082P05AtanP6 q11EdgeS005G036082P05AtanP5_exact hBridge19
def q11EdgeS005G036082P05AtanSeries : QI := ⟨((-1143713710264241912071514150066065343953188365986523627064016973334492898843365765746926309015467871590054638705540696236765487384675020363342838993 : Rat) / (3465 * 2 ^ 481)), ((-1143713710244566075768959227273538838255099091643265916023454103812608317831642963238842047788930592170431314812383856072375885301928589144542118703 : Rat) / (3465 * 2 ^ 481))⟩
def q11EdgeS005G036082P05AtanShifted : QI := ⟨((396355196953296602679946329924423992429066051156584868464729351433105151676689117097411983777611879136103083912486853379591210087772488367705716653314463749596671 : Rat) / (330448150634765625 * 2 ^ 481)), ((396355196955173036657628668419669559562496361591707453383537186037294173851775206991562900213481022709338668789655207307648385089688336814755012959248886779910657 : Rat) / (330448150634765625 * 2 ^ 481))⟩
def q11EdgeS005G036082P05AtanPositive : QI := ⟨((2844436496844286701738010550493263631377472983240209269327249835788688182682993793297050777069361174629526661493878920124629967803397473099926729054808783351145983 : Rat) / (330448150634765625 * 2 ^ 481)), ((2844436496846163135726008649340496000689989248724115462920506534914222462653153372251700801891280054105278478525049463383807443399963279154562625889201547892791809 : Rat) / (330448150634765625 * 2 ^ 481))⟩
def q11EdgeS005G036082P05AtanValue : QI := ⟨((-1515880020493 : Rat) / 1099511627776), ((-1515880020491 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f2af8b35276bb78e : q11EdgeS005G036082P05AtanSeries.lo = N3.frac (-1143713710264241912071514150066065343953188365986523627064016973334492898843365765746926309015467871590054638705540696236765487384675020363342838993) (((3465 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G036082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6c29dde55d009cb4 : q11EdgeS005G036082P05AtanSeries.hi = N3.frac (-1143713710244566075768959227273538838255099091643265916023454103812608317831642963238842047788930592170431314812383856072375885301928589144542118703) (((3465 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G036082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P05AtanSeries_exact : atser q11EdgeS005G036082P05AtanRatio = q11EdgeS005G036082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G036082P05AtanRatio q11EdgeS005G036082P05AtanDown q11EdgeS005G036082P05AtanUp q11EdgeS005G036082P05AtanH0 q11EdgeS005G036082P05AtanP6 q11EdgeS005G036082P05AtanSeries
    q11EdgeS005G036082P05AtanDown_exact q11EdgeS005G036082P05AtanUp_exact q11EdgeS005G036082P05AtanH0_exact q11EdgeS005G036082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P05AtanDown = N3.frac (-7272787301) (137438953472) := by simp only [q11EdgeS005G036082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082P05AtanUp = N3.frac (-58182298407) (1099511627776) := by simp only [q11EdgeS005G036082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082P05AtanH0 = N3.frac (8325239989892423053760181921845939655122302602045619936061053632305883928764831482006840949641765594989096548868957) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_53224a24cfd4b16b
  have hBridge7 : q11EdgeS005G036082P05AtanP6 = N3.frac (21898311903093672255042588724342729147487487465247018882287800369351898783441200748734950247175366834245268981238587601) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_1783d15fb472f1cc
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-7272787301 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G036082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-7272787301 : Int) * (8325239989892423053760181921845939655122302602045619936061053632305883928764831482006840949641765594989096548868957 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-60547699676266982741506691380650924402185801966036641293657262817714155984700855017744362853681413318455410614077076382715057 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanH0) = N3.frac (-60547699676266982741506691380650924402185801966036641293657262817714155984700855017744362853681413318455410614077076382715057) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G036082P05AtanDown) = N3.frac (7272787301) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7272787301) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7272787301 : Int) * (21898311903093672255042588724342729147487487465247018882287800369351898783441200748734950247175366834245268981238587601 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (159261764722156802189929772488565590115529554893645197755209928353445599072448513885591237972523819032115564166081207155728854901 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G036082P05AtanDown) * q11EdgeS005G036082P05AtanP6) = N3.frac (159261764722156802189929772488565590115529554893645197755209928353445599072448513885591237972523819032115564166081207155728854901) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (159261764722156802189929772488565590115529554893645197755209928353445599072448513885591237972523819032115564166081207155728854901 : Int) * 1 * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (12250904978627446322302290191428122316579196530280399827323840642572738390188347221968556767117216848624274166621631319671450377 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G036082P05AtanDown) * q11EdgeS005G036082P05AtanP6) / (13 : Rat)) = N3.frac (12250904978627446322302290191428122316579196530280399827323840642572738390188347221968556767117216848624274166621631319671450377) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-60547699676266982741506691380650924402185801966036641293657262817714155984700855017744362853681413318455410614077076382715057 : Int) * ((1 * 2 ^ 481 : Nat) : Int) - (12250904978627446322302290191428122316579196530280399827323840642572738390188347221968556767117216848624274166621631319671450377 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((3465 * 2 ^ 481 : Nat) : Int) : Int) = (-1143713710264241912071514150066065343953188365986523627064016973334492898843365765746926309015467871590054638705540696236765487384675020363342838993 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((1 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanH0) - (((-q11EdgeS005G036082P05AtanDown) * q11EdgeS005G036082P05AtanP6) / (13 : Rat))) = N3.frac (-1143713710264241912071514150066065343953188365986523627064016973334492898843365765746926309015467871590054638705540696236765487384675020363342838993) (((3465 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-60547699676266982741506691380650924402185801966036641293657262817714155984700855017744362853681413318455410614077076382715057 : Int) * ((1 * 2 ^ 481 : Nat) : Int) + (12250904978627446322302290191428122316579196530280399827323840642572738390188347221968556767117216848624274166621631319671450377 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((3465 * 2 ^ 481 : Nat) : Int) : Int) = (-1143713710264241827172742648177862330398317339389635973170185018491322095489150112717849265010221623347956242583227935270545512696769975040191726383 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((1 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanH0) + (((-q11EdgeS005G036082P05AtanDown) * q11EdgeS005G036082P05AtanP6) / (13 : Rat))) = N3.frac (-1143713710264241827172742648177862330398317339389635973170185018491322095489150112717849265010221623347956242583227935270545512696769975040191726383) (((3465 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-58182298407 : Int) * 137438953472 - (-7272787301 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G036082P05AtanUp - q11EdgeS005G036082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-1143713710264241827172742648177862330398317339389635973170185018491322095489150112717849265010221623347956242583227935270545512696769975040191726383 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 481 : Nat) : Int)) * (((3465 * 2 ^ 481 : Nat) : Int) : Int) = (-1143713710244566075768959227273538838255099091643265916023454103812608317831642963238842047788930592170431314812383856072375885301928589144542118703 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanH0) + (((-q11EdgeS005G036082P05AtanDown) * q11EdgeS005G036082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G036082P05AtanUp - q11EdgeS005G036082P05AtanDown)) = N3.frac (-1143713710244566075768959227273538838255099091643265916023454103812608317831642963238842047788930592170431314812383856072375885301928589144542118703) (((3465 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G036082P05AtanSeries.lo = N3.frac (-1143713710264241912071514150066065343953188365986523627064016973334492898843365765746926309015467871590054638705540696236765487384675020363342838993) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f2af8b35276bb78e
  have hBridge53 : q11EdgeS005G036082P05AtanSeries.hi = N3.frac (-1143713710244566075768959227273538838255099091643265916023454103812608317831642963238842047788930592170431314812383856072375885301928589144542118703) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6c29dde55d009cb4
  have hInt54 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-1143713710264241912071514150066065343953188365986523627064016973334492898843365765746926309015467871590054638705540696236765487384675020363342838993 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) = (-1143713710264241912071514150066065343953188365986523627064016973334492898843365765746926309015467871590054638705540696236765487384675020363342838993 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanH0) - (((-q11EdgeS005G036082P05AtanDown) * q11EdgeS005G036082P05AtanP6) / (13 : Rat))) = q11EdgeS005G036082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-1143713710244566075768959227273538838255099091643265916023454103812608317831642963238842047788930592170431314812383856072375885301928589144542118703 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) = (-1143713710244566075768959227273538838255099091643265916023454103812608317831642963238842047788930592170431314812383856072375885301928589144542118703 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G036082P05AtanDown * q11EdgeS005G036082P05AtanH0) + (((-q11EdgeS005G036082P05AtanDown) * q11EdgeS005G036082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G036082P05AtanUp - q11EdgeS005G036082P05AtanDown)) = q11EdgeS005G036082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d25a364edee76113 : q11EdgeS005G036082P05AtanShifted.lo = N3.frac (396355196953296602679946329924423992429066051156584868464729351433105151676689117097411983777611879136103083912486853379591210087772488367705716653314463749596671) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G036082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ecbeff4c26a378f3 : q11EdgeS005G036082P05AtanShifted.hi = N3.frac (396355196955173036657628668419669559562496361591707453383537186037294173851775206991562900213481022709338668789655207307648385089688336814755012959248886779910657) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G036082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P05AtanShifted_exact : atanS q11EdgeS005G036082P05AtanReduced = q11EdgeS005G036082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G036082P05AtanReduced q11EdgeS005G036082P05AtanRatio q11EdgeS005G036082P05AtanIndex q11EdgeS005G036082P05AtanSeries q11EdgeS005G036082P05AtanShifted
    q11EdgeS005G036082P05AtanIndex_exact q11EdgeS005G036082P05AtanRatio_exact q11EdgeS005G036082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082P05AtanSeries.lo = N3.frac (-1143713710264241912071514150066065343953188365986523627064016973334492898843365765746926309015467871590054638705540696236765487384675020363342838993) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f2af8b35276bb78e
  have hBridge9 : q11EdgeS005G036082P05AtanSeries.hi = N3.frac (-1143713710244566075768959227273538838255099091643265916023454103812608317831642963238842047788930592170431314812383856072375885301928589144542118703) (((3465 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6c29dde55d009cb4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) + (-1143713710264241912071514150066065343953188365986523627064016973334492898843365765746926309015467871590054638705540696236765487384675020363342838993 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) = (396355196953296602679946329924423992429066051156584868464729351433105151676689117097411983777611879136103083912486853379591210087772488367705716653314463749596671 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G036082P05AtanSeries.lo) = N3.frac (396355196953296602679946329924423992429066051156584868464729351433105151676689117097411983777611879136103083912486853379591210087772488367705716653314463749596671) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((3465 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 481 : Nat) : Int) + (-1143713710244566075768959227273538838255099091643265916023454103812608317831642963238842047788930592170431314812383856072375885301928589144542118703 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) = (396355196955173036657628668419669559562496361591707453383537186037294173851775206991562900213481022709338668789655207307648385089688336814755012959248886779910657 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G036082P05AtanSeries.hi) = N3.frac (396355196955173036657628668419669559562496361591707453383537186037294173851775206991562900213481022709338668789655207307648385089688336814755012959248886779910657) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G036082P05AtanShifted.lo = N3.frac (396355196953296602679946329924423992429066051156584868464729351433105151676689117097411983777611879136103083912486853379591210087772488367705716653314463749596671) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d25a364edee76113
  have hBridge21 : q11EdgeS005G036082P05AtanShifted.hi = N3.frac (396355196955173036657628668419669559562496361591707453383537186037294173851775206991562900213481022709338668789655207307648385089688336814755012959248886779910657) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ecbeff4c26a378f3
  have hInt22 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (396355196953296602679946329924423992429066051156584868464729351433105151676689117097411983777611879136103083912486853379591210087772488367705716653314463749596671 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) = (396355196953296602679946329924423992429066051156584868464729351433105151676689117097411983777611879136103083912486853379591210087772488367705716653314463749596671 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G036082P05AtanSeries.lo) = q11EdgeS005G036082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (396355196955173036657628668419669559562496361591707453383537186037294173851775206991562900213481022709338668789655207307648385089688336814755012959248886779910657 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) = (396355196955173036657628668419669559562496361591707453383537186037294173851775206991562900213481022709338668789655207307648385089688336814755012959248886779910657 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G036082P05AtanSeries.hi) = q11EdgeS005G036082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G036082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d93f44c4da6cd57b : q11EdgeS005G036082P05AtanPositive.lo = N3.frac (2844436496844286701738010550493263631377472983240209269327249835788688182682993793297050777069361174629526661493878920124629967803397473099926729054808783351145983) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G036082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f32c702476d4783b : q11EdgeS005G036082P05AtanPositive.hi = N3.frac (2844436496846163135726008649340496000689989248724115462920506534914222462653153372251700801891280054105278478525049463383807443399963279154562625889201547892791809) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G036082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P05AtanPositive_exact : atanP q11EdgeS005G036082P05AtanMagnitude = q11EdgeS005G036082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G036082P05AtanMagnitude q11EdgeS005G036082P05AtanReduced q11EdgeS005G036082P05AtanShifted q11EdgeS005G036082P05AtanPositive
    q11EdgeS005G036082P05AtanReduced_exact q11EdgeS005G036082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P05AtanMagnitude = N3.frac (341786430127723351433723) (66480983479225000000000) := by simp only [q11EdgeS005G036082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (66480983479225000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 66480983479225000000000 < (341786430127723351433723 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G036082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G036082P05AtanShifted.lo = N3.frac (396355196953296602679946329924423992429066051156584868464729351433105151676689117097411983777611879136103083912486853379591210087772488367705716653314463749596671) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d25a364edee76113
  have hBridge24 : q11EdgeS005G036082P05AtanShifted.hi = N3.frac (396355196955173036657628668419669559562496361591707453383537186037294173851775206991562900213481022709338668789655207307648385089688336814755012959248886779910657) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ecbeff4c26a378f3
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) - (396355196955173036657628668419669559562496361591707453383537186037294173851775206991562900213481022709338668789655207307648385089688336814755012959248886779910657 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) = (2844436496844286701738010550493263631377472983240209269327249835788688182682993793297050777069361174629526661493878920124629967803397473099926729054808783351145983 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082P05AtanShifted.hi) = N3.frac (2844436496844286701738010550493263631377472983240209269327249835788688182682993793297050777069361174629526661493878920124629967803397473099926729054808783351145983) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) - (396355196953296602679946329924423992429066051156584868464729351433105151676689117097411983777611879136103083912486853379591210087772488367705716653314463749596671 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) = (2844436496846163135726008649340496000689989248724115462920506534914222462653153372251700801891280054105278478525049463383807443399963279154562625889201547892791809 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082P05AtanShifted.lo) = N3.frac (2844436496846163135726008649340496000689989248724115462920506534914222462653153372251700801891280054105278478525049463383807443399963279154562625889201547892791809) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G036082P05AtanPositive.lo = N3.frac (2844436496844286701738010550493263631377472983240209269327249835788688182682993793297050777069361174629526661493878920124629967803397473099926729054808783351145983) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d93f44c4da6cd57b
  have hBridge46 : q11EdgeS005G036082P05AtanPositive.hi = N3.frac (2844436496846163135726008649340496000689989248724115462920506534914222462653153372251700801891280054105278478525049463383807443399963279154562625889201547892791809) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f32c702476d4783b
  have hInt47 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (2844436496844286701738010550493263631377472983240209269327249835788688182682993793297050777069361174629526661493878920124629967803397473099926729054808783351145983 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) = (2844436496844286701738010550493263631377472983240209269327249835788688182682993793297050777069361174629526661493878920124629967803397473099926729054808783351145983 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082P05AtanShifted.hi) = q11EdgeS005G036082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (2844436496846163135726008649340496000689989248724115462920506534914222462653153372251700801891280054105278478525049463383807443399963279154562625889201547892791809 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) = (2844436496846163135726008649340496000689989248724115462920506534914222462653153372251700801891280054105278478525049463383807443399963279154562625889201547892791809 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082P05AtanShifted.lo) = q11EdgeS005G036082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G036082P05AtanValue_exact : atanI q11EdgeS005G036082P05AtanArgument = q11EdgeS005G036082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G036082P05AtanArgument q11EdgeS005G036082P05AtanMagnitude q11EdgeS005G036082P05AtanPositive q11EdgeS005G036082P05AtanValue
    q11EdgeS005G036082P05AtanMagnitude_exact q11EdgeS005G036082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P05AtanArgument = N3.frac (-341786430127723351433723) (66480983479225000000000) := by simp only [q11EdgeS005G036082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (66480983479225000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-341786430127723351433723 : Int) * 1 < (0 : Int) * 66480983479225000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G036082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082P05AtanPositive.lo = N3.frac (2844436496844286701738010550493263631377472983240209269327249835788688182682993793297050777069361174629526661493878920124629967803397473099926729054808783351145983) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d93f44c4da6cd57b
  have hBridge10 : q11EdgeS005G036082P05AtanPositive.hi = N3.frac (2844436496846163135726008649340496000689989248724115462920506534914222462653153372251700801891280054105278478525049463383807443399963279154562625889201547892791809) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f32c702476d4783b
  have hBridge11 : (-q11EdgeS005G036082P05AtanPositive.hi) = N3.frac (-2844436496846163135726008649340496000689989248724115462920506534914222462653153372251700801891280054105278478525049463383807443399963279154562625889201547892791809) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2844436496846163135726008649340496000689989248724115462920506534914222462653153372251700801891280054105278478525049463383807443399963279154562625889201547892791809) (((330448150634765625 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((330448150634765625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : (-1515880020493 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) ≤ (-2844436496846163135726008649340496000689989248724115462920506534914222462653153372251700801891280054105278478525049463383807443399963279154562625889201547892791809 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1338196477522729495890759835339365206894480683375807200097830965508331020857550502791027375525354416401769793946021137088459097040600295910510655457655349330313216 rfl
  have hInt14 : (-2844436496846163135726008649340496000689989248724115462920506534914222462653153372251700801891280054105278478525049463383807443399963279154562625889201547892791809 : Int) * 1099511627776 < ((-1515880020493 : Int)+1) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 724955592874630939926431174417356527995292220893244358916866846591490656352396677712219055275083449822290324983970384428861008651068006355857344542344650669686783 rfl
  have hBridge15 : (rdn (-q11EdgeS005G036082P05AtanPositive.hi)) = N3.frac (-1515880020493) 1099511627776 := root129_rdn_cert (-1515880020493 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G036082P05AtanPositive.lo) = N3.frac (-2844436496844286701738010550493263631377472983240209269327249835788688182682993793297050777069361174629526661493878920124629967803397473099926729054808783351145983) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (2844436496844286701738010550493263631377472983240209269327249835788688182682993793297050777069361174629526661493878920124629967803397473099926729054808783351145983) (((330448150634765625 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((330448150634765625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((-1515880020491 : Int)-1) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) < (-2844436496844286701738010550493263631377472983240209269327249835788688182682993793297050777069361174629526661493878920124629967803397473099926729054808783351145983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1338205395683369971187380360904592584690971027716611353616005089086780706553644598634612640934754415509753424576480059625725081983163313028936697159352036666376191 rfl
  have hInt19 : (-2844436496844286701738010550493263631377472983240209269327249835788688182682993793297050777069361174629526661493878920124629967803397473099926729054808783351145983 : Int) * 1099511627776 ≤ (-1515880020491 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 724946674713990464629810648852129150198801876552440205398692723013040970656302581868633789865683450714306694353511461891595023708504989237431302840647963333623808 rfl
  have hBridge20 : (rup (-q11EdgeS005G036082P05AtanPositive.lo)) = N3.frac (-1515880020491) 1099511627776 := root129_rup_cert (-1515880020491 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G036082P05AtanValue.lo = N3.frac (-1515880020493) (1099511627776) := by simp only [q11EdgeS005G036082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G036082P05AtanValue.hi = N3.frac (-1515880020491) (1099511627776) := by simp only [q11EdgeS005G036082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1515880020493 : Int) * 1099511627776 = (-1515880020493 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G036082P05AtanPositive.hi)) = q11EdgeS005G036082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1515880020491 : Int) * 1099511627776 = (-1515880020491 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G036082P05AtanPositive.lo)) = q11EdgeS005G036082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G036082P05 : EV := ⟨⟨((391103833883 : Rat) / 549755813888), ((97775958471 : Rat) / 137438953472)⟩, ⟨((54817672117 : Rat) / 2199023255552), ((54817672119 : Rat) / 2199023255552)⟩, ⟨((-1515880020493 : Rat) / 1099511627776), ((-1515880020491 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G036082P05AtU_exact : edge q11EdgeS005G036082P05U q11EdgeS005G036082Y = q11EdgeS005G036082P05 := by
  refine q11Edge082_exact q11EdgeS005G036082P05U q11EdgeS005G036082Y q11EdgeS005G036082P05LogArgument q11EdgeS005G036082P05AtanArgument q11EdgeS005G036082P05LogValue q11EdgeS005G036082P05AtanValue q11EdgeS005G036082P05
    q11EdgeS005G036082P05LogArgument_exact q11EdgeS005G036082P05AtanArgument_exact q11EdgeS005G036082P05LogValue_exact q11EdgeS005G036082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P05U = N3.frac (-341786430127723351433723) (339619518267385243302500) := by simp only [q11EdgeS005G036082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (339619518267385243302500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-341786430127723351433723 : Int) * 1 < (0 : Int) * 339619518267385243302500 := by decide +kernel
  have hBridge19 : q11EdgeS005G036082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (135847807306954097321 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 135847807306954097321 ≤ (26592393391690000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G036082P05LogValue.lo = N3.frac (54817672117) (1099511627776) := by simp only [q11EdgeS005G036082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G036082P05LogValue.hi = N3.frac (54817672119) (1099511627776) := by simp only [q11EdgeS005G036082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (54817672117 : Int) * (2199023255552 : Int) = (54817672117 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P05LogValue.lo) = N3.frac (54817672117) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (54817672119 : Int) * (2199023255552 : Int) = (54817672119 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P05LogValue.hi) = N3.frac (54817672119) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G036082P05AtanValue.lo = N3.frac (-1515880020493) (1099511627776) := by simp only [q11EdgeS005G036082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G036082P05AtanValue.hi = N3.frac (-1515880020491) (1099511627776) := by simp only [q11EdgeS005G036082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((54817672119 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2144205583433 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P05LogValue.hi) - (1 : Rat)) = N3.frac (-2144205583433) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (339619518267385243302500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-341786430127723351433723 : Int) * (-2144205583433 : Int) * (746831218709347432149627153940480000 : Int) = (732860371821497337468964122246311059 : Int) * 339619518267385243302500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P05LogValue.hi) - (1 : Rat))) = N3.frac (732860371821497337468964122246311059) (746831218709347432149627153940480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (26592393391690000000 : Int) * (-1515880020493 : Int) * (1166923779233355362733792428032 : Int) = (-314928733121507460749243515625 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G036082Y * q11EdgeS005G036082P05AtanValue.lo) = N3.frac (-314928733121507460749243515625) (1166923779233355362733792428032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((732860371821497337468964122246311059 : Int) * 1166923779233355362733792428032 + (-314928733121507460749243515625 : Int) * 746831218709347432149627153940480000) * (746831218709347432149627153940480000 : Int) = (531305982623732562589448272246311059 : Int) * 746831218709347432149627153940480000 * 1166923779233355362733792428032 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P05AtanValue.lo)) = N3.frac (531305982623732562589448272246311059) (746831218709347432149627153940480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((54817672117 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2144205583435 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P05LogValue.lo) - (1 : Rat)) = N3.frac (-2144205583435) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (339619518267385243302500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (149366243741869486429925430788096000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-341786430127723351433723 : Int) * (-2144205583435 : Int) * (149366243741869486429925430788096000 : Int) = (146572074364436182065843913789835701 : Int) * 339619518267385243302500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P05LogValue.lo) - (1 : Rat))) = N3.frac (146572074364436182065843913789835701) (149366243741869486429925430788096000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (26592393391690000000 : Int) * (-1515880020491 : Int) * (1166923779233355362733792428032 : Int) = (-314928733121091954602498359375 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G036082Y * q11EdgeS005G036082P05AtanValue.hi) = N3.frac (-314928733121091954602498359375) (1166923779233355362733792428032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (149366243741869486429925430788096000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (149366243741869486429925430788096000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((146572074364436182065843913789835701 : Int) * 1166923779233355362733792428032 + (-314928733121091954602498359375 : Int) * 149366243741869486429925430788096000) * (149366243741869486429925430788096000 : Int) = (106261196524936411876724123789835701 : Int) * 149366243741869486429925430788096000 * 1166923779233355362733792428032 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P05AtanValue.hi)) = N3.frac (106261196524936411876724123789835701) (149366243741869486429925430788096000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (746831218709347432149627153940480000 : Nat) := by decide +kernel
  have hInt79 : (782207667766 : Int) * 746831218709347432149627153940480000 ≤ (531305982623732562589448272246311059 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (531305982623732562589448272246311059 : Int) * 1099511627776 < ((782207667766 : Int)+1) * 746831218709347432149627153940480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P05AtanValue.lo))) = N3.frac (782207667766) 1099511627776 := root129_rdn_cert (782207667766 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (149366243741869486429925430788096000 : Nat) := by decide +kernel
  have hInt83 : ((782207667768 : Int)-1) * 149366243741869486429925430788096000 < (106261196524936411876724123789835701 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (106261196524936411876724123789835701 : Int) * 1099511627776 ≤ (782207667768 : Int) * 149366243741869486429925430788096000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P05AtanValue.hi))) = N3.frac (782207667768) 1099511627776 := root129_rup_cert (782207667768 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G036082P05.g.lo = N3.frac (391103833883) (549755813888) := by simp only [q11EdgeS005G036082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (782207667766 : Int) * 549755813888 = (391103833883 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P05AtanValue.lo))) = q11EdgeS005G036082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G036082P05.g.hi = N3.frac (97775958471) (137438953472) := by simp only [q11EdgeS005G036082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (782207667768 : Int) * 137438953472 = (97775958471 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P05AtanValue.hi))) = q11EdgeS005G036082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G036082P05.l.lo = N3.frac (54817672117) (2199023255552) := by simp only [q11EdgeS005G036082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (54817672117 : Int) * 2199023255552 = (54817672117 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P05LogValue.lo) = q11EdgeS005G036082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G036082P05.l.hi = N3.frac (54817672119) (2199023255552) := by simp only [q11EdgeS005G036082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (54817672119 : Int) * 2199023255552 = (54817672119 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P05LogValue.hi) = q11EdgeS005G036082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G036082P05.a.lo = N3.frac (-1515880020493) (1099511627776) := by simp only [q11EdgeS005G036082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1515880020493 : Int) * 1099511627776 = (-1515880020493 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G036082P05AtanValue.lo = q11EdgeS005G036082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G036082P05.a.hi = N3.frac (-1515880020491) (1099511627776) := by simp only [q11EdgeS005G036082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1515880020491 : Int) * 1099511627776 = (-1515880020491 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G036082P05AtanValue.hi = q11EdgeS005G036082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G036082P05_exact : edge (q11EdgeS005G036082X - pinnedEdge 5) q11EdgeS005G036082Y = q11EdgeS005G036082P05 := by
  rw [q11EdgeS005G036082P05U_exact]
  exact q11EdgeS005G036082P05AtU_exact

end Li2Lean.P0.Q11Data
end
