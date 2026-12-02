/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G019.Coordinates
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

def q11EdgeS005G019082P06U : Rat := ((-186755582261512115871 : Rat) / 336019785482100605000)
def q11EdgeS005G019082P06LogArgument : Rat := ((140535932236046089389382733091327330088641 : Rat) / 112909296235436908513360843341366025000000)
def q11EdgeS005G019082P06AtanArgument : Rat := ((-62251860753837371957 : Rat) / 108350401081250000000)
theorem q11EdgeS005G019082P06U_exact : q11EdgeS005G019082X - pinnedEdge 6 = q11EdgeS005G019082P06U := by
  have hBridge1 : q11EdgeS005G019082X = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((149264203220588489129 : Int) * 32 - (32 : Int) * 336019785482100605000) * (336019785482100605000 : Int) = (-186755582261512115871 : Int) * 336019785482100605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082X - pinnedEdge 6) = N3.frac (-186755582261512115871) (336019785482100605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G019082P06U = N3.frac (-186755582261512115871) (336019785482100605000) := by simp only [q11EdgeS005G019082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-186755582261512115871 : Int) * 336019785482100605000 = (-186755582261512115871 : Int) * 336019785482100605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G019082X - pinnedEdge 6) = q11EdgeS005G019082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G019082P06LogArgument_exact : q11EdgeS005G019082P06U ^ 2 + q11EdgeS005G019082Y ^ 2 = q11EdgeS005G019082P06LogArgument := by
  have hBridge1 : q11EdgeS005G019082P06U = N3.frac (-186755582261512115871) (336019785482100605000) := by simp only [q11EdgeS005G019082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-186755582261512115871 : Int) * (-186755582261512115871 : Int) * (112909296235436908513360843341366025000000 : Int) = (34877647505836418867468670591327330088641 : Int) * 336019785482100605000 * 336019785482100605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P06U * q11EdgeS005G019082P06U) = N3.frac (34877647505836418867468670591327330088641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P06U ^ 2) = (q11EdgeS005G019082P06U * q11EdgeS005G019082P06U) := pow_two q11EdgeS005G019082P06U
  have hBridge8 : (q11EdgeS005G019082P06U ^ 2) = N3.frac (34877647505836418867468670591327330088641) (112909296235436908513360843341366025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4516371849417476340534433733654641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (65010240648750000 : Int) * (65010240648750000 : Int) * (4516371849417476340534433733654641 : Int) = (4226331389208386820876562500000000 : Int) * 67203957096420121 * 67203957096420121 := by decide +kernel
  have hBridge14 : (q11EdgeS005G019082Y * q11EdgeS005G019082Y) = N3.frac (4226331389208386820876562500000000) (4516371849417476340534433733654641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G019082Y ^ 2) = (q11EdgeS005G019082Y * q11EdgeS005G019082Y) := pow_two q11EdgeS005G019082Y
  have hBridge16 : (q11EdgeS005G019082Y ^ 2) = N3.frac (4226331389208386820876562500000000) (4516371849417476340534433733654641) := hBridge15.trans hBridge14
  have hInt17 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4516371849417476340534433733654641 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((34877647505836418867468670591327330088641 : Int) * 4516371849417476340534433733654641 + (4226331389208386820876562500000000 : Int) * 112909296235436908513360843341366025000000) * (112909296235436908513360843341366025000000 : Int) = (140535932236046089389382733091327330088641 : Int) * 112909296235436908513360843341366025000000 * 4516371849417476340534433733654641 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G019082P06U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = N3.frac (140535932236046089389382733091327330088641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082P06LogArgument = N3.frac (140535932236046089389382733091327330088641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (140535932236046089389382733091327330088641 : Int) * 112909296235436908513360843341366025000000 = (140535932236046089389382733091327330088641 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G019082P06U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = q11EdgeS005G019082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G019082P06AtanArgument_exact : q11EdgeS005G019082P06U / q11EdgeS005G019082Y = q11EdgeS005G019082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G019082P06U = N3.frac (-186755582261512115871) (336019785482100605000) := by simp only [q11EdgeS005G019082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65010240648750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-186755582261512115871 : Int) * 67203957096420121 * (108350401081250000000 : Int) = (-62251860753837371957 : Int) * 336019785482100605000 * (65010240648750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P06U / q11EdgeS005G019082Y) = N3.frac (-62251860753837371957) (108350401081250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G019082P06AtanArgument = N3.frac (-62251860753837371957) (108350401081250000000) := by simp only [q11EdgeS005G019082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-62251860753837371957 : Int) * 108350401081250000000 = (-62251860753837371957 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082P06U / q11EdgeS005G019082Y) = q11EdgeS005G019082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G019082P06LogK : Int := 0
def q11EdgeS005G019082P06LogDown : Rat := ((1368540029615 : Rat) / 1099511627776)
def q11EdgeS005G019082P06LogUp : Rat := ((85533751851 : Rat) / 68719476736)
def q11EdgeS005G019082P06LogY : Rat := ((269028401839 : Rat) / 2468051657391)
theorem q11EdgeS005G019082P06LogK_exact : logRed q11EdgeS005G019082P06LogArgument = q11EdgeS005G019082P06LogK := by
  have hBridge1 : q11EdgeS005G019082P06LogArgument = N3.frac (140535932236046089389382733091327330088641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (112909296235436908513360843341366025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (52775766837079248407316797958375999176961 : Int) * 140535932236046089389382733091327330088641 + (-65688936511087072702139910257372392681007 : Int) * 112909296235436908513360843341366025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G019082P06LogArgument.num = (140535932236046089389382733091327330088641 : Int) ∧ q11EdgeS005G019082P06LogArgument.den = (112909296235436908513360843341366025000000 : Nat) := N3.canonical hInt2 (52775766837079248407316797958375999176961) (-65688936511087072702139910257372392681007) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 140535932236046089389382733091327330088641 := by decide +kernel
  have hInt6 : (140535932236046089389382733091327330088641 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 140535932236046089389382733091327330088641 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 112909296235436908513360843341366025000000 := by decide +kernel
  have hInt9 : (112909296235436908513360843341366025000000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 112909296235436908513360843341366025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (140535932236046089389382733091327330088641 : Int) * 1 * (112909296235436908513360843341366025000000 : Int) = (140535932236046089389382733091327330088641 : Int) * 112909296235436908513360843341366025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P06LogArgument / pow2z (0 : Int)) = N3.frac (140535932236046089389382733091327330088641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (140535932236046089389382733091327330088641 : Int) * 3 ≤ (4 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G019082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 112909296235436908513360843341366025000000 ≤ (140535932236046089389382733091327330088641 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G019082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 136 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G019082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G019082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 140535932236046089389382733091327330088641 : Int) - (Nat.log2 112909296235436908513360843341366025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G019082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G019082P06LogDown_exact : rdn (q11EdgeS005G019082P06LogArgument / pow2z q11EdgeS005G019082P06LogK) = q11EdgeS005G019082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G019082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G019082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P06LogArgument = N3.frac (140535932236046089389382733091327330088641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (140535932236046089389382733091327330088641 : Int) * 1 * (112909296235436908513360843341366025000000 : Int) = (140535932236046089389382733091327330088641 : Int) * 112909296235436908513360843341366025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P06LogArgument / pow2z q11EdgeS005G019082P06LogK) = N3.frac (140535932236046089389382733091327330088641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (112909296235436908513360843341366025000000 : Nat) := by decide +kernel
  have hInt17 : (1368540029615 : Int) * 112909296235436908513360843341366025000000 ≤ (140535932236046089389382733091327330088641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (140535932236046089389382733091327330088641 : Int) * 1099511627776 < ((1368540029615 : Int)+1) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G019082P06LogArgument / pow2z q11EdgeS005G019082P06LogK)) = N3.frac (1368540029615) 1099511627776 := root129_rdn_cert (1368540029615 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082P06LogDown = N3.frac (1368540029615) (1099511627776) := by simp only [q11EdgeS005G019082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1368540029615 : Int) * 1099511627776 = (1368540029615 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G019082P06LogArgument / pow2z q11EdgeS005G019082P06LogK)) = q11EdgeS005G019082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082P06LogUp_exact : rup (q11EdgeS005G019082P06LogArgument / pow2z q11EdgeS005G019082P06LogK) = q11EdgeS005G019082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G019082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G019082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P06LogArgument = N3.frac (140535932236046089389382733091327330088641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (140535932236046089389382733091327330088641 : Int) * 1 * (112909296235436908513360843341366025000000 : Int) = (140535932236046089389382733091327330088641 : Int) * 112909296235436908513360843341366025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P06LogArgument / pow2z q11EdgeS005G019082P06LogK) = N3.frac (140535932236046089389382733091327330088641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (112909296235436908513360843341366025000000 : Nat) := by decide +kernel
  have hInt17 : ((1368540029616 : Int)-1) * 112909296235436908513360843341366025000000 < (140535932236046089389382733091327330088641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (140535932236046089389382733091327330088641 : Int) * 1099511627776 ≤ (1368540029616 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G019082P06LogArgument / pow2z q11EdgeS005G019082P06LogK)) = N3.frac (1368540029616) 1099511627776 := root129_rup_cert (1368540029616 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082P06LogUp = N3.frac (85533751851) (68719476736) := by simp only [q11EdgeS005G019082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1368540029616 : Int) * 68719476736 = (85533751851 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G019082P06LogArgument / pow2z q11EdgeS005G019082P06LogK)) = q11EdgeS005G019082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082P06LogY_exact : logCoordinate q11EdgeS005G019082P06LogDown = q11EdgeS005G019082P06LogY := by
  have hBridge1 : q11EdgeS005G019082P06LogDown = N3.frac (1368540029615) (1099511627776) := by simp only [q11EdgeS005G019082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1368540029615 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (269028401839 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082P06LogDown - (1 : Rat)) = N3.frac (269028401839) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1368540029615 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2468051657391 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082P06LogDown + (1 : Rat)) = N3.frac (2468051657391) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (269028401839 : Int) * 1099511627776 * (2468051657391 : Int) = (269028401839 : Int) * 1099511627776 * (2468051657391 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G019082P06LogDown - (1 : Rat)) / (q11EdgeS005G019082P06LogDown + (1 : Rat))) = N3.frac (269028401839) (2468051657391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G019082P06LogDown = ((q11EdgeS005G019082P06LogDown - (1 : Rat)) / (q11EdgeS005G019082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G019082P06LogDown = N3.frac (269028401839) (2468051657391) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G019082P06LogY = N3.frac (269028401839) (2468051657391) := by simp only [q11EdgeS005G019082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (269028401839 : Int) * 2468051657391 = (269028401839 : Int) * 2468051657391 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G019082P06LogDown = q11EdgeS005G019082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G019082P06LogH0 : Rat := ((1080465587356671691460517584237534874340441622120649140508968686124464326431693057435605730150033068471992476342786002649473924 : Rat) / 1076172596571859435994932872814062051118039385473084997643928929354323050112376143783152459207221002081276750638399564188294795)
def q11EdgeS005G019082P06LogH1 : Rat := ((59314885011109638531782624275252719855710620655523744754064627119217653948218723432843462734549865049 : Rat) / 176674323976634535035329598256185783664697925064973474031600749052567159788071855528792042057490113195)
def q11EdgeS005G019082P06LogH2 : Rat := ((5850586403961873305899824625203504113230457828235668309976966335957060790304 : Rat) / 29004470892524325326211784319461441897420892750648979814170884578564645499595)
def q11EdgeS005G019082P06LogH3 : Rat := ((137316327319229540392226275731011053597480118167037 : Rat) / 952327777823051118199162566909387658616028333962799)
def q11EdgeS005G019082P06LogH4 : Rat := ((2505757605482203726719740 : Rat) / 22334689606351694164731897)
def q11EdgeS005G019082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082P06LogP1 : Rat := ((72376280996046458581921 : Rat) / 6091278983550462044926881)
def q11EdgeS005G019082P06LogP2 : Rat := ((5238326050818675750775582121346466110268050241 : Rat) / 37103679655443550059707632476989129556468636388161)
def q11EdgeS005G019082P06LogP3 : Rat := ((379130558202962817182705664406529744629622562882269258467390442292961 : Rat) / 226008864097592145399052864826972274525357605849212829720812087625179055841)
def q11EdgeS005G019082P06LogP4 : Rat := ((27440059814685583524252309045234872052079946052576998046609378834462955070639515951700158081 : Rat) / 1376683043973775597677892973424824288296347468038754343103382460149873972374585887237340587460961921)
def q11EdgeS005G019082P06LogP5 : Rat := ((1986009479696006306808330810520770738249496775355751310099668416609014463747996456637864053501777976749434788653601 : Rat) / 8385760492767735864895580827122561437283423782907155825796848800163556234641892029479110071744579236996961693286230370298401)
def q11EdgeS005G019082P06LogP6 : Rat := ((143739980163290176304656278151157123543045791324758768578543624593079192814661213133125488327572588562181520426822865732685706643350147521 : Rat) / 51080006650683875843449756154568995902906168563011511052390336701484445872880161162495636278456868362066903552296502561137977747730352196244196217281)
theorem q11EdgeS005G019082P06LogH6_exact : hsum (q11EdgeS005G019082P06LogY ^ 2) 6 0 = q11EdgeS005G019082P06LogH6 := by
  have hBridge1 : q11EdgeS005G019082P06LogY = N3.frac (269028401839) (2468051657391) := by simp only [q11EdgeS005G019082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (269028401839 : Int) * (269028401839 : Int) * (6091278983550462044926881 : Int) = (72376280996046458581921 : Int) * 2468051657391 * 2468051657391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) = N3.frac (72376280996046458581921) (6091278983550462044926881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P06LogY ^ 2) = (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) := pow_two q11EdgeS005G019082P06LogY
  have hBridge8 : (q11EdgeS005G019082P06LogY ^ 2) = N3.frac (72376280996046458581921) (6091278983550462044926881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G019082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G019082P06LogH5_exact : hsum (q11EdgeS005G019082P06LogY ^ 2) 5 1 = q11EdgeS005G019082P06LogH5 := by
  have hBridge1 : q11EdgeS005G019082P06LogY = N3.frac (269028401839) (2468051657391) := by simp only [q11EdgeS005G019082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (269028401839 : Int) * (269028401839 : Int) * (6091278983550462044926881 : Int) = (72376280996046458581921 : Int) * 2468051657391 * 2468051657391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) = N3.frac (72376280996046458581921) (6091278983550462044926881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P06LogY ^ 2) = (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) := pow_two q11EdgeS005G019082P06LogY
  have hBridge8 : (q11EdgeS005G019082P06LogY ^ 2) = N3.frac (72376280996046458581921) (6091278983550462044926881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (72376280996046458581921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6091278983550462044926881 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P06LogY ^ 2) * q11EdgeS005G019082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082P06LogY ^ 2) * q11EdgeS005G019082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082P06LogY ^ 2) * q11EdgeS005G019082P06LogH6)) = q11EdgeS005G019082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P06LogY ^ 2) 5 0 q11EdgeS005G019082P06LogH6 q11EdgeS005G019082P06LogH5 q11EdgeS005G019082P06LogH6_exact hBridge32
theorem q11EdgeS005G019082P06LogH4_exact : hsum (q11EdgeS005G019082P06LogY ^ 2) 4 2 = q11EdgeS005G019082P06LogH4 := by
  have hBridge1 : q11EdgeS005G019082P06LogY = N3.frac (269028401839) (2468051657391) := by simp only [q11EdgeS005G019082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (269028401839 : Int) * (269028401839 : Int) * (6091278983550462044926881 : Int) = (72376280996046458581921 : Int) * 2468051657391 * 2468051657391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) = N3.frac (72376280996046458581921) (6091278983550462044926881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P06LogY ^ 2) = (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) := pow_two q11EdgeS005G019082P06LogY
  have hBridge8 : (q11EdgeS005G019082P06LogY ^ 2) = N3.frac (72376280996046458581921) (6091278983550462044926881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P06LogH4 = N3.frac (2505757605482203726719740) (22334689606351694164731897) := by simp only [q11EdgeS005G019082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67004068819055082494195691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (72376280996046458581921 : Int) * (1 : Int) * (67004068819055082494195691 : Int) = (72376280996046458581921 : Int) * 6091278983550462044926881 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P06LogY ^ 2) * q11EdgeS005G019082P06LogH5) = N3.frac (72376280996046458581921) (67004068819055082494195691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67004068819055082494195691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22334689606351694164731897 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 67004068819055082494195691 + (72376280996046458581921 : Int) * 9) * (22334689606351694164731897 : Int) = (2505757605482203726719740 : Int) * 9 * 67004068819055082494195691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082P06LogY ^ 2) * q11EdgeS005G019082P06LogH5)) = N3.frac (2505757605482203726719740) (22334689606351694164731897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22334689606351694164731897 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22334689606351694164731897 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2505757605482203726719740 : Int) * 22334689606351694164731897 = (2505757605482203726719740 : Int) * 22334689606351694164731897 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082P06LogY ^ 2) * q11EdgeS005G019082P06LogH5)) = q11EdgeS005G019082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P06LogY ^ 2) 4 1 q11EdgeS005G019082P06LogH5 q11EdgeS005G019082P06LogH4 q11EdgeS005G019082P06LogH5_exact hBridge32
theorem q11EdgeS005G019082P06LogH3_exact : hsum (q11EdgeS005G019082P06LogY ^ 2) 3 3 = q11EdgeS005G019082P06LogH3 := by
  have hBridge1 : q11EdgeS005G019082P06LogY = N3.frac (269028401839) (2468051657391) := by simp only [q11EdgeS005G019082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (269028401839 : Int) * (269028401839 : Int) * (6091278983550462044926881 : Int) = (72376280996046458581921 : Int) * 2468051657391 * 2468051657391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) = N3.frac (72376280996046458581921) (6091278983550462044926881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P06LogY ^ 2) = (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) := pow_two q11EdgeS005G019082P06LogY
  have hBridge8 : (q11EdgeS005G019082P06LogY ^ 2) = N3.frac (72376280996046458581921) (6091278983550462044926881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P06LogH3 = N3.frac (137316327319229540392226275731011053597480118167037) (952327777823051118199162566909387658616028333962799) := by simp only [q11EdgeS005G019082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P06LogH4 = N3.frac (2505757605482203726719740) (22334689606351694164731897) := by simp only [q11EdgeS005G019082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22334689606351694164731897 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (136046825403293016885594652415626808373718333423257 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (72376280996046458581921 : Int) * (2505757605482203726719740 : Int) * (136046825403293016885594652415626808373718333423257 : Int) = (181357416562360500947374759340606460537397820540 : Int) * 6091278983550462044926881 * 22334689606351694164731897 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P06LogY ^ 2) * q11EdgeS005G019082P06LogH4) = N3.frac (181357416562360500947374759340606460537397820540) (136046825403293016885594652415626808373718333423257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (136046825403293016885594652415626808373718333423257 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (952327777823051118199162566909387658616028333962799 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 136046825403293016885594652415626808373718333423257 + (181357416562360500947374759340606460537397820540 : Int) * 7) * (952327777823051118199162566909387658616028333962799 : Int) = (137316327319229540392226275731011053597480118167037 : Int) * 7 * 136046825403293016885594652415626808373718333423257 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082P06LogY ^ 2) * q11EdgeS005G019082P06LogH4)) = N3.frac (137316327319229540392226275731011053597480118167037) (952327777823051118199162566909387658616028333962799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (952327777823051118199162566909387658616028333962799 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (952327777823051118199162566909387658616028333962799 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (137316327319229540392226275731011053597480118167037 : Int) * 952327777823051118199162566909387658616028333962799 = (137316327319229540392226275731011053597480118167037 : Int) * 952327777823051118199162566909387658616028333962799 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082P06LogY ^ 2) * q11EdgeS005G019082P06LogH4)) = q11EdgeS005G019082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P06LogY ^ 2) 3 2 q11EdgeS005G019082P06LogH4 q11EdgeS005G019082P06LogH3 q11EdgeS005G019082P06LogH4_exact hBridge32
theorem q11EdgeS005G019082P06LogH2_exact : hsum (q11EdgeS005G019082P06LogY ^ 2) 2 4 = q11EdgeS005G019082P06LogH2 := by
  have hBridge1 : q11EdgeS005G019082P06LogY = N3.frac (269028401839) (2468051657391) := by simp only [q11EdgeS005G019082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (269028401839 : Int) * (269028401839 : Int) * (6091278983550462044926881 : Int) = (72376280996046458581921 : Int) * 2468051657391 * 2468051657391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) = N3.frac (72376280996046458581921) (6091278983550462044926881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P06LogY ^ 2) = (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) := pow_two q11EdgeS005G019082P06LogY
  have hBridge8 : (q11EdgeS005G019082P06LogY ^ 2) = N3.frac (72376280996046458581921) (6091278983550462044926881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P06LogH2 = N3.frac (5850586403961873305899824625203504113230457828235668309976966335957060790304) (29004470892524325326211784319461441897420892750648979814170884578564645499595) := by simp only [q11EdgeS005G019082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P06LogH3 = N3.frac (137316327319229540392226275731011053597480118167037) (952327777823051118199162566909387658616028333962799) := by simp only [q11EdgeS005G019082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (952327777823051118199162566909387658616028333962799 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5800894178504865065242356863892288379484178550129795962834176915712929099919 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (72376280996046458581921 : Int) * (137316327319229540392226275731011053597480118167037 : Int) * (5800894178504865065242356863892288379484178550129795962834176915712929099919 : Int) = (9938445091401648131493552262243146749255855621174469428557884048826338077 : Int) * 6091278983550462044926881 * 952327777823051118199162566909387658616028333962799 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P06LogY ^ 2) * q11EdgeS005G019082P06LogH3) = N3.frac (9938445091401648131493552262243146749255855621174469428557884048826338077) (5800894178504865065242356863892288379484178550129795962834176915712929099919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5800894178504865065242356863892288379484178550129795962834176915712929099919 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29004470892524325326211784319461441897420892750648979814170884578564645499595 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5800894178504865065242356863892288379484178550129795962834176915712929099919 + (9938445091401648131493552262243146749255855621174469428557884048826338077 : Int) * 5) * (29004470892524325326211784319461441897420892750648979814170884578564645499595 : Int) = (5850586403961873305899824625203504113230457828235668309976966335957060790304 : Int) * 5 * 5800894178504865065242356863892288379484178550129795962834176915712929099919 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082P06LogY ^ 2) * q11EdgeS005G019082P06LogH3)) = N3.frac (5850586403961873305899824625203504113230457828235668309976966335957060790304) (29004470892524325326211784319461441897420892750648979814170884578564645499595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29004470892524325326211784319461441897420892750648979814170884578564645499595 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29004470892524325326211784319461441897420892750648979814170884578564645499595 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5850586403961873305899824625203504113230457828235668309976966335957060790304 : Int) * 29004470892524325326211784319461441897420892750648979814170884578564645499595 = (5850586403961873305899824625203504113230457828235668309976966335957060790304 : Int) * 29004470892524325326211784319461441897420892750648979814170884578564645499595 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082P06LogY ^ 2) * q11EdgeS005G019082P06LogH3)) = q11EdgeS005G019082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P06LogY ^ 2) 2 3 q11EdgeS005G019082P06LogH3 q11EdgeS005G019082P06LogH2 q11EdgeS005G019082P06LogH3_exact hBridge32
theorem q11EdgeS005G019082P06LogH1_exact : hsum (q11EdgeS005G019082P06LogY ^ 2) 1 5 = q11EdgeS005G019082P06LogH1 := by
  have hBridge1 : q11EdgeS005G019082P06LogY = N3.frac (269028401839) (2468051657391) := by simp only [q11EdgeS005G019082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (269028401839 : Int) * (269028401839 : Int) * (6091278983550462044926881 : Int) = (72376280996046458581921 : Int) * 2468051657391 * 2468051657391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) = N3.frac (72376280996046458581921) (6091278983550462044926881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P06LogY ^ 2) = (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) := pow_two q11EdgeS005G019082P06LogY
  have hBridge8 : (q11EdgeS005G019082P06LogY ^ 2) = N3.frac (72376280996046458581921) (6091278983550462044926881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P06LogH1 = N3.frac (59314885011109638531782624275252719855710620655523744754064627119217653948218723432843462734549865049) (176674323976634535035329598256185783664697925064973474031600749052567159788071855528792042057490113195) := by simp only [q11EdgeS005G019082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P06LogH2 = N3.frac (5850586403961873305899824625203504113230457828235668309976966335957060790304) (29004470892524325326211784319461441897420892750648979814170884578564645499595) := by simp only [q11EdgeS005G019082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29004470892524325326211784319461441897420892750648979814170884578564645499595 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (176674323976634535035329598256185783664697925064973474031600749052567159788071855528792042057490113195 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (72376280996046458581921 : Int) * (5850586403961873305899824625203504113230457828235668309976966335957060790304 : Int) * (176674323976634535035329598256185783664697925064973474031600749052567159788071855528792042057490113195 : Int) = (423443685564793520006091523190791967477978967199253410197710768361934018861438256579448715386493984 : Int) * 6091278983550462044926881 * 29004470892524325326211784319461441897420892750648979814170884578564645499595 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P06LogY ^ 2) * q11EdgeS005G019082P06LogH2) = N3.frac (423443685564793520006091523190791967477978967199253410197710768361934018861438256579448715386493984) (176674323976634535035329598256185783664697925064973474031600749052567159788071855528792042057490113195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (176674323976634535035329598256185783664697925064973474031600749052567159788071855528792042057490113195 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (176674323976634535035329598256185783664697925064973474031600749052567159788071855528792042057490113195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 176674323976634535035329598256185783664697925064973474031600749052567159788071855528792042057490113195 + (423443685564793520006091523190791967477978967199253410197710768361934018861438256579448715386493984 : Int) * 3) * (176674323976634535035329598256185783664697925064973474031600749052567159788071855528792042057490113195 : Int) = (59314885011109638531782624275252719855710620655523744754064627119217653948218723432843462734549865049 : Int) * 3 * 176674323976634535035329598256185783664697925064973474031600749052567159788071855528792042057490113195 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082P06LogY ^ 2) * q11EdgeS005G019082P06LogH2)) = N3.frac (59314885011109638531782624275252719855710620655523744754064627119217653948218723432843462734549865049) (176674323976634535035329598256185783664697925064973474031600749052567159788071855528792042057490113195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176674323976634535035329598256185783664697925064973474031600749052567159788071855528792042057490113195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (176674323976634535035329598256185783664697925064973474031600749052567159788071855528792042057490113195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59314885011109638531782624275252719855710620655523744754064627119217653948218723432843462734549865049 : Int) * 176674323976634535035329598256185783664697925064973474031600749052567159788071855528792042057490113195 = (59314885011109638531782624275252719855710620655523744754064627119217653948218723432843462734549865049 : Int) * 176674323976634535035329598256185783664697925064973474031600749052567159788071855528792042057490113195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082P06LogY ^ 2) * q11EdgeS005G019082P06LogH2)) = q11EdgeS005G019082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P06LogY ^ 2) 1 4 q11EdgeS005G019082P06LogH2 q11EdgeS005G019082P06LogH1 q11EdgeS005G019082P06LogH2_exact hBridge32
theorem q11EdgeS005G019082P06LogH0_exact : hsum (q11EdgeS005G019082P06LogY ^ 2) 0 6 = q11EdgeS005G019082P06LogH0 := by
  have hBridge1 : q11EdgeS005G019082P06LogY = N3.frac (269028401839) (2468051657391) := by simp only [q11EdgeS005G019082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (269028401839 : Int) * (269028401839 : Int) * (6091278983550462044926881 : Int) = (72376280996046458581921 : Int) * 2468051657391 * 2468051657391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) = N3.frac (72376280996046458581921) (6091278983550462044926881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P06LogY ^ 2) = (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) := pow_two q11EdgeS005G019082P06LogY
  have hBridge8 : (q11EdgeS005G019082P06LogY ^ 2) = N3.frac (72376280996046458581921) (6091278983550462044926881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P06LogH0 = N3.frac (1080465587356671691460517584237534874340441622120649140508968686124464326431693057435605730150033068471992476342786002649473924) (1076172596571859435994932872814062051118039385473084997643928929354323050112376143783152459207221002081276750638399564188294795) := by simp only [q11EdgeS005G019082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P06LogH1 = N3.frac (59314885011109638531782624275252719855710620655523744754064627119217653948218723432843462734549865049) (176674323976634535035329598256185783664697925064973474031600749052567159788071855528792042057490113195) := by simp only [q11EdgeS005G019082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (176674323976634535035329598256185783664697925064973474031600749052567159788071855528792042057490113195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1076172596571859435994932872814062051118039385473084997643928929354323050112376143783152459207221002081276750638399564188294795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (72376280996046458581921 : Int) * (59314885011109638531782624275252719855710620655523744754064627119217653948218723432843462734549865049 : Int) * (1076172596571859435994932872814062051118039385473084997643928929354323050112376143783152459207221002081276750638399564188294795 : Int) = (4292990784812255465584711423472823222402236647564142865039756770141276319316913652453270942812066390715725704386438461179129 : Int) * 6091278983550462044926881 * 176674323976634535035329598256185783664697925064973474031600749052567159788071855528792042057490113195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P06LogY ^ 2) * q11EdgeS005G019082P06LogH1) = N3.frac (4292990784812255465584711423472823222402236647564142865039756770141276319316913652453270942812066390715725704386438461179129) (1076172596571859435994932872814062051118039385473084997643928929354323050112376143783152459207221002081276750638399564188294795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1076172596571859435994932872814062051118039385473084997643928929354323050112376143783152459207221002081276750638399564188294795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1076172596571859435994932872814062051118039385473084997643928929354323050112376143783152459207221002081276750638399564188294795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1076172596571859435994932872814062051118039385473084997643928929354323050112376143783152459207221002081276750638399564188294795 + (4292990784812255465584711423472823222402236647564142865039756770141276319316913652453270942812066390715725704386438461179129 : Int) * 1) * (1076172596571859435994932872814062051118039385473084997643928929354323050112376143783152459207221002081276750638399564188294795 : Int) = (1080465587356671691460517584237534874340441622120649140508968686124464326431693057435605730150033068471992476342786002649473924 : Int) * 1 * 1076172596571859435994932872814062051118039385473084997643928929354323050112376143783152459207221002081276750638399564188294795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082P06LogY ^ 2) * q11EdgeS005G019082P06LogH1)) = N3.frac (1080465587356671691460517584237534874340441622120649140508968686124464326431693057435605730150033068471992476342786002649473924) (1076172596571859435994932872814062051118039385473084997643928929354323050112376143783152459207221002081276750638399564188294795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1076172596571859435994932872814062051118039385473084997643928929354323050112376143783152459207221002081276750638399564188294795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1076172596571859435994932872814062051118039385473084997643928929354323050112376143783152459207221002081276750638399564188294795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1080465587356671691460517584237534874340441622120649140508968686124464326431693057435605730150033068471992476342786002649473924 : Int) * 1076172596571859435994932872814062051118039385473084997643928929354323050112376143783152459207221002081276750638399564188294795 = (1080465587356671691460517584237534874340441622120649140508968686124464326431693057435605730150033068471992476342786002649473924 : Int) * 1076172596571859435994932872814062051118039385473084997643928929354323050112376143783152459207221002081276750638399564188294795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082P06LogY ^ 2) * q11EdgeS005G019082P06LogH1)) = q11EdgeS005G019082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P06LogY ^ 2) 0 5 q11EdgeS005G019082P06LogH1 q11EdgeS005G019082P06LogH0 q11EdgeS005G019082P06LogH1_exact hBridge32
theorem q11EdgeS005G019082P06LogP0_exact : (q11EdgeS005G019082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G019082P06LogP0 := by
  have hBridge1 : q11EdgeS005G019082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G019082P06LogP1_exact : (q11EdgeS005G019082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G019082P06LogP1 := by
  have hBridge1 : q11EdgeS005G019082P06LogP1 = N3.frac (72376280996046458581921) (6091278983550462044926881) := by simp only [q11EdgeS005G019082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P06LogY = N3.frac (269028401839) (2468051657391) := by simp only [q11EdgeS005G019082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (269028401839 : Int) * (269028401839 : Int) * (6091278983550462044926881 : Int) = (72376280996046458581921 : Int) * 2468051657391 * 2468051657391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) = N3.frac (72376280996046458581921) (6091278983550462044926881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P06LogY ^ 2) = (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) := pow_two q11EdgeS005G019082P06LogY
  have hBridge10 : (q11EdgeS005G019082P06LogY ^ 2) = N3.frac (72376280996046458581921) (6091278983550462044926881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (72376280996046458581921 : Int) * (6091278983550462044926881 : Int) = (72376280996046458581921 : Int) * 1 * 6091278983550462044926881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P06LogP0 * (q11EdgeS005G019082P06LogY ^ 2)) = N3.frac (72376280996046458581921) (6091278983550462044926881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (72376280996046458581921 : Int) * 6091278983550462044926881 = (72376280996046458581921 : Int) * 6091278983550462044926881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P06LogP0 * (q11EdgeS005G019082P06LogY ^ 2)) = q11EdgeS005G019082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P06LogY ^ 2) 0 q11EdgeS005G019082P06LogP0 q11EdgeS005G019082P06LogP1 q11EdgeS005G019082P06LogP0_exact hBridge19
theorem q11EdgeS005G019082P06LogP2_exact : (q11EdgeS005G019082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G019082P06LogP2 := by
  have hBridge1 : q11EdgeS005G019082P06LogP2 = N3.frac (5238326050818675750775582121346466110268050241) (37103679655443550059707632476989129556468636388161) := by simp only [q11EdgeS005G019082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P06LogP1 = N3.frac (72376280996046458581921) (6091278983550462044926881) := by simp only [q11EdgeS005G019082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P06LogY = N3.frac (269028401839) (2468051657391) := by simp only [q11EdgeS005G019082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (269028401839 : Int) * (269028401839 : Int) * (6091278983550462044926881 : Int) = (72376280996046458581921 : Int) * 2468051657391 * 2468051657391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) = N3.frac (72376280996046458581921) (6091278983550462044926881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P06LogY ^ 2) = (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) := pow_two q11EdgeS005G019082P06LogY
  have hBridge10 : (q11EdgeS005G019082P06LogY ^ 2) = N3.frac (72376280996046458581921) (6091278983550462044926881) := hBridge9.trans hBridge8
  have hInt11 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37103679655443550059707632476989129556468636388161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (72376280996046458581921 : Int) * (72376280996046458581921 : Int) * (37103679655443550059707632476989129556468636388161 : Int) = (5238326050818675750775582121346466110268050241 : Int) * 6091278983550462044926881 * 6091278983550462044926881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P06LogP1 * (q11EdgeS005G019082P06LogY ^ 2)) = N3.frac (5238326050818675750775582121346466110268050241) (37103679655443550059707632476989129556468636388161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37103679655443550059707632476989129556468636388161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37103679655443550059707632476989129556468636388161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5238326050818675750775582121346466110268050241 : Int) * 37103679655443550059707632476989129556468636388161 = (5238326050818675750775582121346466110268050241 : Int) * 37103679655443550059707632476989129556468636388161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P06LogP1 * (q11EdgeS005G019082P06LogY ^ 2)) = q11EdgeS005G019082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P06LogY ^ 2) 1 q11EdgeS005G019082P06LogP1 q11EdgeS005G019082P06LogP2 q11EdgeS005G019082P06LogP1_exact hBridge19
theorem q11EdgeS005G019082P06LogP3_exact : (q11EdgeS005G019082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G019082P06LogP3 := by
  have hBridge1 : q11EdgeS005G019082P06LogP3 = N3.frac (379130558202962817182705664406529744629622562882269258467390442292961) (226008864097592145399052864826972274525357605849212829720812087625179055841) := by simp only [q11EdgeS005G019082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P06LogP2 = N3.frac (5238326050818675750775582121346466110268050241) (37103679655443550059707632476989129556468636388161) := by simp only [q11EdgeS005G019082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P06LogY = N3.frac (269028401839) (2468051657391) := by simp only [q11EdgeS005G019082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (269028401839 : Int) * (269028401839 : Int) * (6091278983550462044926881 : Int) = (72376280996046458581921 : Int) * 2468051657391 * 2468051657391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) = N3.frac (72376280996046458581921) (6091278983550462044926881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P06LogY ^ 2) = (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) := pow_two q11EdgeS005G019082P06LogY
  have hBridge10 : (q11EdgeS005G019082P06LogY ^ 2) = N3.frac (72376280996046458581921) (6091278983550462044926881) := hBridge9.trans hBridge8
  have hInt11 : (37103679655443550059707632476989129556468636388161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (226008864097592145399052864826972274525357605849212829720812087625179055841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5238326050818675750775582121346466110268050241 : Int) * (72376280996046458581921 : Int) * (226008864097592145399052864826972274525357605849212829720812087625179055841 : Int) = (379130558202962817182705664406529744629622562882269258467390442292961 : Int) * 37103679655443550059707632476989129556468636388161 * 6091278983550462044926881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P06LogP2 * (q11EdgeS005G019082P06LogY ^ 2)) = N3.frac (379130558202962817182705664406529744629622562882269258467390442292961) (226008864097592145399052864826972274525357605849212829720812087625179055841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (226008864097592145399052864826972274525357605849212829720812087625179055841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (226008864097592145399052864826972274525357605849212829720812087625179055841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (379130558202962817182705664406529744629622562882269258467390442292961 : Int) * 226008864097592145399052864826972274525357605849212829720812087625179055841 = (379130558202962817182705664406529744629622562882269258467390442292961 : Int) * 226008864097592145399052864826972274525357605849212829720812087625179055841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P06LogP2 * (q11EdgeS005G019082P06LogY ^ 2)) = q11EdgeS005G019082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P06LogY ^ 2) 2 q11EdgeS005G019082P06LogP2 q11EdgeS005G019082P06LogP3 q11EdgeS005G019082P06LogP2_exact hBridge19
theorem q11EdgeS005G019082P06LogP4_exact : (q11EdgeS005G019082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G019082P06LogP4 := by
  have hBridge1 : q11EdgeS005G019082P06LogP4 = N3.frac (27440059814685583524252309045234872052079946052576998046609378834462955070639515951700158081) (1376683043973775597677892973424824288296347468038754343103382460149873972374585887237340587460961921) := by simp only [q11EdgeS005G019082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P06LogP3 = N3.frac (379130558202962817182705664406529744629622562882269258467390442292961) (226008864097592145399052864826972274525357605849212829720812087625179055841) := by simp only [q11EdgeS005G019082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P06LogY = N3.frac (269028401839) (2468051657391) := by simp only [q11EdgeS005G019082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (269028401839 : Int) * (269028401839 : Int) * (6091278983550462044926881 : Int) = (72376280996046458581921 : Int) * 2468051657391 * 2468051657391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) = N3.frac (72376280996046458581921) (6091278983550462044926881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P06LogY ^ 2) = (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) := pow_two q11EdgeS005G019082P06LogY
  have hBridge10 : (q11EdgeS005G019082P06LogY ^ 2) = N3.frac (72376280996046458581921) (6091278983550462044926881) := hBridge9.trans hBridge8
  have hInt11 : (226008864097592145399052864826972274525357605849212829720812087625179055841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1376683043973775597677892973424824288296347468038754343103382460149873972374585887237340587460961921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (379130558202962817182705664406529744629622562882269258467390442292961 : Int) * (72376280996046458581921 : Int) * (1376683043973775597677892973424824288296347468038754343103382460149873972374585887237340587460961921 : Int) = (27440059814685583524252309045234872052079946052576998046609378834462955070639515951700158081 : Int) * 226008864097592145399052864826972274525357605849212829720812087625179055841 * 6091278983550462044926881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P06LogP3 * (q11EdgeS005G019082P06LogY ^ 2)) = N3.frac (27440059814685583524252309045234872052079946052576998046609378834462955070639515951700158081) (1376683043973775597677892973424824288296347468038754343103382460149873972374585887237340587460961921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1376683043973775597677892973424824288296347468038754343103382460149873972374585887237340587460961921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1376683043973775597677892973424824288296347468038754343103382460149873972374585887237340587460961921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27440059814685583524252309045234872052079946052576998046609378834462955070639515951700158081 : Int) * 1376683043973775597677892973424824288296347468038754343103382460149873972374585887237340587460961921 = (27440059814685583524252309045234872052079946052576998046609378834462955070639515951700158081 : Int) * 1376683043973775597677892973424824288296347468038754343103382460149873972374585887237340587460961921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P06LogP3 * (q11EdgeS005G019082P06LogY ^ 2)) = q11EdgeS005G019082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P06LogY ^ 2) 3 q11EdgeS005G019082P06LogP3 q11EdgeS005G019082P06LogP4 q11EdgeS005G019082P06LogP3_exact hBridge19
theorem q11EdgeS005G019082P06LogP5_exact : (q11EdgeS005G019082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G019082P06LogP5 := by
  have hBridge1 : q11EdgeS005G019082P06LogP5 = N3.frac (1986009479696006306808330810520770738249496775355751310099668416609014463747996456637864053501777976749434788653601) (8385760492767735864895580827122561437283423782907155825796848800163556234641892029479110071744579236996961693286230370298401) := by simp only [q11EdgeS005G019082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P06LogP4 = N3.frac (27440059814685583524252309045234872052079946052576998046609378834462955070639515951700158081) (1376683043973775597677892973424824288296347468038754343103382460149873972374585887237340587460961921) := by simp only [q11EdgeS005G019082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P06LogY = N3.frac (269028401839) (2468051657391) := by simp only [q11EdgeS005G019082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (269028401839 : Int) * (269028401839 : Int) * (6091278983550462044926881 : Int) = (72376280996046458581921 : Int) * 2468051657391 * 2468051657391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) = N3.frac (72376280996046458581921) (6091278983550462044926881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P06LogY ^ 2) = (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) := pow_two q11EdgeS005G019082P06LogY
  have hBridge10 : (q11EdgeS005G019082P06LogY ^ 2) = N3.frac (72376280996046458581921) (6091278983550462044926881) := hBridge9.trans hBridge8
  have hInt11 : (1376683043973775597677892973424824288296347468038754343103382460149873972374585887237340587460961921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8385760492767735864895580827122561437283423782907155825796848800163556234641892029479110071744579236996961693286230370298401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27440059814685583524252309045234872052079946052576998046609378834462955070639515951700158081 : Int) * (72376280996046458581921 : Int) * (8385760492767735864895580827122561437283423782907155825796848800163556234641892029479110071744579236996961693286230370298401 : Int) = (1986009479696006306808330810520770738249496775355751310099668416609014463747996456637864053501777976749434788653601 : Int) * 1376683043973775597677892973424824288296347468038754343103382460149873972374585887237340587460961921 * 6091278983550462044926881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P06LogP4 * (q11EdgeS005G019082P06LogY ^ 2)) = N3.frac (1986009479696006306808330810520770738249496775355751310099668416609014463747996456637864053501777976749434788653601) (8385760492767735864895580827122561437283423782907155825796848800163556234641892029479110071744579236996961693286230370298401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8385760492767735864895580827122561437283423782907155825796848800163556234641892029479110071744579236996961693286230370298401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8385760492767735864895580827122561437283423782907155825796848800163556234641892029479110071744579236996961693286230370298401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1986009479696006306808330810520770738249496775355751310099668416609014463747996456637864053501777976749434788653601 : Int) * 8385760492767735864895580827122561437283423782907155825796848800163556234641892029479110071744579236996961693286230370298401 = (1986009479696006306808330810520770738249496775355751310099668416609014463747996456637864053501777976749434788653601 : Int) * 8385760492767735864895580827122561437283423782907155825796848800163556234641892029479110071744579236996961693286230370298401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P06LogP4 * (q11EdgeS005G019082P06LogY ^ 2)) = q11EdgeS005G019082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P06LogY ^ 2) 4 q11EdgeS005G019082P06LogP4 q11EdgeS005G019082P06LogP5 q11EdgeS005G019082P06LogP4_exact hBridge19
theorem q11EdgeS005G019082P06LogP6_exact : (q11EdgeS005G019082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G019082P06LogP6 := by
  have hBridge1 : q11EdgeS005G019082P06LogP6 = N3.frac (143739980163290176304656278151157123543045791324758768578543624593079192814661213133125488327572588562181520426822865732685706643350147521) (51080006650683875843449756154568995902906168563011511052390336701484445872880161162495636278456868362066903552296502561137977747730352196244196217281) := by simp only [q11EdgeS005G019082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P06LogP5 = N3.frac (1986009479696006306808330810520770738249496775355751310099668416609014463747996456637864053501777976749434788653601) (8385760492767735864895580827122561437283423782907155825796848800163556234641892029479110071744579236996961693286230370298401) := by simp only [q11EdgeS005G019082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P06LogY = N3.frac (269028401839) (2468051657391) := by simp only [q11EdgeS005G019082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (269028401839 : Int) * (269028401839 : Int) * (6091278983550462044926881 : Int) = (72376280996046458581921 : Int) * 2468051657391 * 2468051657391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) = N3.frac (72376280996046458581921) (6091278983550462044926881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P06LogY ^ 2) = (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) := pow_two q11EdgeS005G019082P06LogY
  have hBridge10 : (q11EdgeS005G019082P06LogY ^ 2) = N3.frac (72376280996046458581921) (6091278983550462044926881) := hBridge9.trans hBridge8
  have hInt11 : (8385760492767735864895580827122561437283423782907155825796848800163556234641892029479110071744579236996961693286230370298401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51080006650683875843449756154568995902906168563011511052390336701484445872880161162495636278456868362066903552296502561137977747730352196244196217281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1986009479696006306808330810520770738249496775355751310099668416609014463747996456637864053501777976749434788653601 : Int) * (72376280996046458581921 : Int) * (51080006650683875843449756154568995902906168563011511052390336701484445872880161162495636278456868362066903552296502561137977747730352196244196217281 : Int) = (143739980163290176304656278151157123543045791324758768578543624593079192814661213133125488327572588562181520426822865732685706643350147521 : Int) * 8385760492767735864895580827122561437283423782907155825796848800163556234641892029479110071744579236996961693286230370298401 * 6091278983550462044926881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P06LogP5 * (q11EdgeS005G019082P06LogY ^ 2)) = N3.frac (143739980163290176304656278151157123543045791324758768578543624593079192814661213133125488327572588562181520426822865732685706643350147521) (51080006650683875843449756154568995902906168563011511052390336701484445872880161162495636278456868362066903552296502561137977747730352196244196217281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51080006650683875843449756154568995902906168563011511052390336701484445872880161162495636278456868362066903552296502561137977747730352196244196217281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (51080006650683875843449756154568995902906168563011511052390336701484445872880161162495636278456868362066903552296502561137977747730352196244196217281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (143739980163290176304656278151157123543045791324758768578543624593079192814661213133125488327572588562181520426822865732685706643350147521 : Int) * 51080006650683875843449756154568995902906168563011511052390336701484445872880161162495636278456868362066903552296502561137977747730352196244196217281 = (143739980163290176304656278151157123543045791324758768578543624593079192814661213133125488327572588562181520426822865732685706643350147521 : Int) * 51080006650683875843449756154568995902906168563011511052390336701484445872880161162495636278456868362066903552296502561137977747730352196244196217281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P06LogP5 * (q11EdgeS005G019082P06LogY ^ 2)) = q11EdgeS005G019082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P06LogY ^ 2) 5 q11EdgeS005G019082P06LogP5 q11EdgeS005G019082P06LogP6 q11EdgeS005G019082P06LogP5_exact hBridge19
def q11EdgeS005G019082P06LogPositive : QI := ⟨((7520604329 : Rat) / 34359738368), ((60164834633 : Rat) / 274877906944)⟩
theorem q11EdgeS005G019082P06LogPositive_exact : logPos q11EdgeS005G019082P06LogArgument q11EdgeS005G019082P06LogK = q11EdgeS005G019082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G019082P06LogArgument q11EdgeS005G019082P06LogK q11EdgeS005G019082P06LogDown q11EdgeS005G019082P06LogUp q11EdgeS005G019082P06LogY q11EdgeS005G019082P06LogH0 q11EdgeS005G019082P06LogP6 q11EdgeS005G019082P06LogPositive
    q11EdgeS005G019082P06LogDown_exact q11EdgeS005G019082P06LogUp_exact q11EdgeS005G019082P06LogY_exact q11EdgeS005G019082P06LogH0_exact q11EdgeS005G019082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P06LogDown = N3.frac (1368540029615) (1099511627776) := by simp only [q11EdgeS005G019082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082P06LogUp = N3.frac (85533751851) (68719476736) := by simp only [q11EdgeS005G019082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082P06LogY = N3.frac (269028401839) (2468051657391) := by simp only [q11EdgeS005G019082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G019082P06LogH0 = N3.frac (1080465587356671691460517584237534874340441622120649140508968686124464326431693057435605730150033068471992476342786002649473924) (1076172596571859435994932872814062051118039385473084997643928929354323050112376143783152459207221002081276750638399564188294795) := by simp only [q11EdgeS005G019082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082P06LogP6 = N3.frac (143739980163290176304656278151157123543045791324758768578543624593079192814661213133125488327572588562181520426822865732685706643350147521) (51080006650683875843449756154568995902906168563011511052390336701484445872880161162495636278456868362066903552296502561137977747730352196244196217281) := by simp only [q11EdgeS005G019082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1368540029615 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G019082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2468051657391 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2468051657391 ≤ (269028401839 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G019082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1076172596571859435994932872814062051118039385473084997643928929354323050112376143783152459207221002081276750638399564188294795 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2656049560607953685837976559826534851432994069895262557056916124161949155320684290465218747849219312101918944902457061722613058401848579845 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (269028401839 : Int) * (1080465587356671691460517584237534874340441622120649140508968686124464326431693057435605730150033068471992476342786002649473924 : Int) * (2656049560607953685837976559826534851432994069895262557056916124161949155320684290465218747849219312101918944902457061722613058401848579845 : Int) = (290675930208601829627835949455181064600836698804594988312376800674160252379885988840892645237174094104021393642531733829567189487824146236 : Int) * 2468051657391 * 1076172596571859435994932872814062051118039385473084997643928929354323050112376143783152459207221002081276750638399564188294795 := by decide +kernel
  have hBridge21 : (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogH0) = N3.frac (290675930208601829627835949455181064600836698804594988312376800674160252379885988840892645237174094104021393642531733829567189487824146236) (2656049560607953685837976559826534851432994069895262557056916124161949155320684290465218747849219312101918944902457061722613058401848579845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2656049560607953685837976559826534851432994069895262557056916124161949155320684290465218747849219312101918944902457061722613058401848579845 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2656049560607953685837976559826534851432994069895262557056916124161949155320684290465218747849219312101918944902457061722613058401848579845 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (290675930208601829627835949455181064600836698804594988312376800674160252379885988840892645237174094104021393642531733829567189487824146236 : Int) * (2656049560607953685837976559826534851432994069895262557056916124161949155320684290465218747849219312101918944902457061722613058401848579845 : Int) = (581351860417203659255671898910362129201673397609189976624753601348320504759771977681785290474348188208042787285063467659134378975648292472 : Int) * 1 * 2656049560607953685837976559826534851432994069895262557056916124161949155320684290465218747849219312101918944902457061722613058401848579845 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogH0)) = N3.frac (581351860417203659255671898910362129201673397609189976624753601348320504759771977681785290474348188208042787285063467659134378975648292472) (2656049560607953685837976559826534851432994069895262557056916124161949155320684290465218747849219312101918944902457061722613058401848579845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (51080006650683875843449756154568995902906168563011511052390336701484445872880161162495636278456868362066903552296502561137977747730352196244196217281 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (126068095073763642559025838728318813115430257835498180671063285128371222646569111455820544386850581148906732786672728590269262287319973026496645359424984805573871 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (269028401839 : Int) * (143739980163290176304656278151157123543045791324758768578543624593079192814661213133125488327572588562181520426822865732685706643350147521 : Int) * (126068095073763642559025838728318813115430257835498180671063285128371222646569111455820544386850581148906732786672728590269262287319973026496645359424984805573871 : Int) = (38670137143699518387250225285223654615365890562494942142887241070418471942892438297425708075803302419147985315847288716406513443538875344459517691119 : Int) * 2468051657391 * 51080006650683875843449756154568995902906168563011511052390336701484445872880161162495636278456868362066903552296502561137977747730352196244196217281 := by decide +kernel
  have hBridge31 : (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogP6) = N3.frac (38670137143699518387250225285223654615365890562494942142887241070418471942892438297425708075803302419147985315847288716406513443538875344459517691119) (126068095073763642559025838728318813115430257835498180671063285128371222646569111455820544386850581148906732786672728590269262287319973026496645359424984805573871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2468051657391 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (269028401839 : Int) * (269028401839 : Int) * (6091278983550462044926881 : Int) = (72376280996046458581921 : Int) * 2468051657391 * 2468051657391 := by decide +kernel
  have hBridge36 : (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) = N3.frac (72376280996046458581921) (6091278983550462044926881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G019082P06LogY ^ 2) = (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogY) := pow_two q11EdgeS005G019082P06LogY
  have hBridge38 : (q11EdgeS005G019082P06LogY ^ 2) = N3.frac (72376280996046458581921) (6091278983550462044926881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6091278983550462044926881 - (72376280996046458581921 : Int) * 1) * (6091278983550462044926881 : Int) = (6018902702554415586344960 : Int) * 1 * 6091278983550462044926881 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G019082P06LogY ^ 2)) = N3.frac (6018902702554415586344960) (6091278983550462044926881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (126068095073763642559025838728318813115430257835498180671063285128371222646569111455820544386850581148906732786672728590269262287319973026496645359424984805573871 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6091278983550462044926881 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (124570160091909198521195752718763402448241901438911536137780266579620999609548576143456775100436996288935435797490573345764872070106772690344511265150663508623360 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6018902702554415586344960 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (38670137143699518387250225285223654615365890562494942142887241070418471942892438297425708075803302419147985315847288716406513443538875344459517691119 : Int) * 6091278983550462044926881 * (124570160091909198521195752718763402448241901438911536137780266579620999609548576143456775100436996288935435797490573345764872070106772690344511265150663508623360 : Int) = (38670137143699518387250225285223654615365890562494942142887241070418471942892438297425708075803302419147985315847288716406513443538875344459517691119 : Int) * 126068095073763642559025838728318813115430257835498180671063285128371222646569111455820544386850581148906732786672728590269262287319973026496645359424984805573871 * (6018902702554415586344960 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogP6) / ((1 : Rat) - (q11EdgeS005G019082P06LogY ^ 2))) = N3.frac (38670137143699518387250225285223654615365890562494942142887241070418471942892438297425708075803302419147985315847288716406513443538875344459517691119) (124570160091909198521195752718763402448241901438911536137780266579620999609548576143456775100436996288935435797490573345764872070106772690344511265150663508623360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (124570160091909198521195752718763402448241901438911536137780266579620999609548576143456775100436996288935435797490573345764872070106772690344511265150663508623360 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (62285080045954599260597876359381701224120950719455768068890133289810499804774288071728387550218498144467717898745286672882436035053386345172255632575331754311680 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (38670137143699518387250225285223654615365890562494942142887241070418471942892438297425708075803302419147985315847288716406513443538875344459517691119 : Int) * (62285080045954599260597876359381701224120950719455768068890133289810499804774288071728387550218498144467717898745286672882436035053386345172255632575331754311680 : Int) = (38670137143699518387250225285223654615365890562494942142887241070418471942892438297425708075803302419147985315847288716406513443538875344459517691119 : Int) * 1 * 124570160091909198521195752718763402448241901438911536137780266579620999609548576143456775100436996288935435797490573345764872070106772690344511265150663508623360 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogP6) / ((1 : Rat) - (q11EdgeS005G019082P06LogY ^ 2)))) = N3.frac (38670137143699518387250225285223654615365890562494942142887241070418471942892438297425708075803302419147985315847288716406513443538875344459517691119) (62285080045954599260597876359381701224120950719455768068890133289810499804774288071728387550218498144467717898745286672882436035053386345172255632575331754311680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G019082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G019082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G019082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G019082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((85533751851 : Int) * 1099511627776 - (1368540029615 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G019082P06LogUp - q11EdgeS005G019082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1368540029615 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1368540029615 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1368540029615 : Int) = (1 : Int) * 1099511627776 * (1368540029615 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G019082P06LogUp - q11EdgeS005G019082P06LogDown) / q11EdgeS005G019082P06LogDown) = N3.frac (1) (1368540029615) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2656049560607953685837976559826534851432994069895262557056916124161949155320684290465218747849219312101918944902457061722613058401848579845 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (62285080045954599260597876359381701224120950719455768068890133289810499804774288071728387550218498144467717898745286672882436035053386345172255632575331754311680 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((581351860417203659255671898910362129201673397609189976624753601348320504759771977681785290474348188208042787285063467659134378975648292472 : Int) * 62285080045954599260597876359381701224120950719455768068890133289810499804774288071728387550218498144467717898745286672882436035053386345172255632575331754311680 - (38670137143699518387250225285223654615365890562494942142887241070418471942892438297425708075803302419147985315847288716406513443538875344459517691119 : Int) * 2656049560607953685837976559826534851432994069895262557056916124161949155320684290465218747849219312101918944902457061722613058401848579845) * (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 : Int) = (95430007739733249527562872739675040492241149200596417293614324669217308592349159490657096365772548037828046693714452263653299341773555184194287395757953473338743 : Int) * 2656049560607953685837976559826534851432994069895262557056916124161949155320684290465218747849219312101918944902457061722613058401848579845 * 62285080045954599260597876359381701224120950719455768068890133289810499804774288071728387550218498144467717898745286672882436035053386345172255632575331754311680 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogP6) / ((1 : Rat) - (q11EdgeS005G019082P06LogY ^ 2))))) = N3.frac (95430007739733249527562872739675040492241149200596417293614324669217308592349159490657096365772548037828046693714452263653299341773555184194287395757953473338743) (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G019082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((95430007739733249527562872739675040492241149200596417293614324669217308592349159490657096365772548037828046693714452263653299341773555184194287395757953473338743 : Int) * 1 + (0 : Int) * 435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760) * (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 : Int) = (95430007739733249527562872739675040492241149200596417293614324669217308592349159490657096365772548037828046693714452263653299341773555184194287395757953473338743 : Int) * 435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogP6) / ((1 : Rat) - (q11EdgeS005G019082P06LogY ^ 2))))) + ((q11EdgeS005G019082P06LogK : Rat) * L2.lo)) = N3.frac (95430007739733249527562872739675040492241149200596417293614324669217308592349159490657096365772548037828046693714452263653299341773555184194287395757953473338743) (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2656049560607953685837976559826534851432994069895262557056916124161949155320684290465218747849219312101918944902457061722613058401848579845 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (62285080045954599260597876359381701224120950719455768068890133289810499804774288071728387550218498144467717898745286672882436035053386345172255632575331754311680 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((581351860417203659255671898910362129201673397609189976624753601348320504759771977681785290474348188208042787285063467659134378975648292472 : Int) * 62285080045954599260597876359381701224120950719455768068890133289810499804774288071728387550218498144467717898745286672882436035053386345172255632575331754311680 + (38670137143699518387250225285223654615365890562494942142887241070418471942892438297425708075803302419147985315847288716406513443538875344459517691119 : Int) * 2656049560607953685837976559826534851432994069895262557056916124161949155320684290465218747849219312101918944902457061722613058401848579845) * (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 : Int) = (95430007740274631447574665997096543646234280365211539761489253859217729967335018097857590501936507950889292927582524058075161383803246372403831650580386721014409 : Int) * 2656049560607953685837976559826534851432994069895262557056916124161949155320684290465218747849219312101918944902457061722613058401848579845 * 62285080045954599260597876359381701224120950719455768068890133289810499804774288071728387550218498144467717898745286672882436035053386345172255632575331754311680 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogP6) / ((1 : Rat) - (q11EdgeS005G019082P06LogY ^ 2))))) = N3.frac (95430007740274631447574665997096543646234280365211539761489253859217729967335018097857590501936507950889292927582524058075161383803246372403831650580386721014409) (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1368540029615 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((95430007740274631447574665997096543646234280365211539761489253859217729967335018097857590501936507950889292927582524058075161383803246372403831650580386721014409 : Int) * 1368540029615 + (1 : Int) * 435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760) * (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 : Int) = (95430007740593215888575151167127976285422608290596632739960224250338517668086582349451146193081046597626704668476341789906751895237054705469098227142515796189833 : Int) * 435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 * 1368540029615 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogP6) / ((1 : Rat) - (q11EdgeS005G019082P06LogY ^ 2))))) + ((q11EdgeS005G019082P06LogUp - q11EdgeS005G019082P06LogDown) / q11EdgeS005G019082P06LogDown)) = N3.frac (95430007740593215888575151167127976285422608290596632739960224250338517668086582349451146193081046597626704668476341789906751895237054705469098227142515796189833) (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G019082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((95430007740593215888575151167127976285422608290596632739960224250338517668086582349451146193081046597626704668476341789906751895237054705469098227142515796189833 : Int) * 1 + (0 : Int) * 435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760) * (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 : Int) = (95430007740593215888575151167127976285422608290596632739960224250338517668086582349451146193081046597626704668476341789906751895237054705469098227142515796189833 : Int) * 435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogP6) / ((1 : Rat) - (q11EdgeS005G019082P06LogY ^ 2))))) + ((q11EdgeS005G019082P06LogUp - q11EdgeS005G019082P06LogDown) / q11EdgeS005G019082P06LogDown)) + ((q11EdgeS005G019082P06LogK : Rat) * L2.hi)) = N3.frac (95430007740593215888575151167127976285422608290596632739960224250338517668086582349451146193081046597626704668476341789906751895237054705469098227142515796189833) (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 : Nat) := by decide +kernel
  have hInt113 : (240659338528 : Int) * 435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 ≤ (95430007739733249527562872739675040492241149200596417293614324669217308592349159490657096365772548037828046693714452263653299341773555184194287395757953473338743 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (95430007739733249527562872739675040492241149200596417293614324669217308592349159490657096365772548037828046693714452263653299341773555184194287395757953473338743 : Int) * 1099511627776 < ((240659338528 : Int)+1) * 435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogP6) / ((1 : Rat) - (q11EdgeS005G019082P06LogY ^ 2))))) + ((q11EdgeS005G019082P06LogK : Rat) * L2.lo))) = N3.frac (240659338528) 1099511627776 := root129_rdn_cert (240659338528 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 : Nat) := by decide +kernel
  have hInt117 : ((240659338532 : Int)-1) * 435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 < (95430007740593215888575151167127976285422608290596632739960224250338517668086582349451146193081046597626704668476341789906751895237054705469098227142515796189833 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (95430007740593215888575151167127976285422608290596632739960224250338517668086582349451146193081046597626704668476341789906751895237054705469098227142515796189833 : Int) * 1099511627776 ≤ (240659338532 : Int) * 435995560321682194824185134515671908568846655036190376482230933028673498633420016502098712851529487011274025291217006710177052245373704416205789428027322280181760 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogP6) / ((1 : Rat) - (q11EdgeS005G019082P06LogY ^ 2))))) + ((q11EdgeS005G019082P06LogUp - q11EdgeS005G019082P06LogDown) / q11EdgeS005G019082P06LogDown)) + ((q11EdgeS005G019082P06LogK : Rat) * L2.hi))) = N3.frac (240659338532) 1099511627776 := root129_rup_cert (240659338532 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G019082P06LogPositive.lo = N3.frac (7520604329) (34359738368) := by simp only [q11EdgeS005G019082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G019082P06LogPositive.hi = N3.frac (60164834633) (274877906944) := by simp only [q11EdgeS005G019082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (240659338528 : Int) * 34359738368 = (7520604329 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogP6) / ((1 : Rat) - (q11EdgeS005G019082P06LogY ^ 2))))) + ((q11EdgeS005G019082P06LogK : Rat) * L2.lo))) = q11EdgeS005G019082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (240659338532 : Int) * 274877906944 = (60164834633 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082P06LogY * q11EdgeS005G019082P06LogP6) / ((1 : Rat) - (q11EdgeS005G019082P06LogY ^ 2))))) + ((q11EdgeS005G019082P06LogUp - q11EdgeS005G019082P06LogDown) / q11EdgeS005G019082P06LogDown)) + ((q11EdgeS005G019082P06LogK : Rat) * L2.hi))) = q11EdgeS005G019082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G019082P06LogValue : QI := ⟨((7520604329 : Rat) / 34359738368), ((60164834633 : Rat) / 274877906944)⟩
theorem q11EdgeS005G019082P06LogValue_exact : logI q11EdgeS005G019082P06LogArgument = q11EdgeS005G019082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G019082P06LogArgument q11EdgeS005G019082P06LogK q11EdgeS005G019082P06LogPositive q11EdgeS005G019082P06LogValue q11EdgeS005G019082P06LogK_exact q11EdgeS005G019082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P06LogArgument = N3.frac (140535932236046089389382733091327330088641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 112909296235436908513360843341366025000000 < (140535932236046089389382733091327330088641 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G019082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P06LogPositive.lo = N3.frac (7520604329) (34359738368) := by simp only [q11EdgeS005G019082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G019082P06LogPositive.hi = N3.frac (60164834633) (274877906944) := by simp only [q11EdgeS005G019082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G019082P06LogValue.lo = N3.frac (7520604329) (34359738368) := by simp only [q11EdgeS005G019082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G019082P06LogValue.hi = N3.frac (60164834633) (274877906944) := by simp only [q11EdgeS005G019082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7520604329 : Int) * 34359738368 = (7520604329 : Int) * 34359738368 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082P06LogPositive.lo = q11EdgeS005G019082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (60164834633 : Int) * 274877906944 = (60164834633 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G019082P06LogPositive.hi = q11EdgeS005G019082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G019082P06AtanMagnitude : Rat := ((62251860753837371957 : Rat) / 108350401081250000000)
def q11EdgeS005G019082P06AtanReduced : Rat := ((62251860753837371957 : Rat) / 108350401081250000000)
def q11EdgeS005G019082P06AtanRatio : Rat := ((16153320426424743914 : Rat) / 278952662916337371957)
def q11EdgeS005G019082P06AtanDown : Rat := ((15917363407 : Rat) / 274877906944)
def q11EdgeS005G019082P06AtanUp : Rat := ((63669453629 : Rat) / 1099511627776)
def q11EdgeS005G019082P06AtanIndex : Nat := 2
theorem q11EdgeS005G019082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G019082P06AtanArgument = q11EdgeS005G019082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G019082P06AtanArgument = N3.frac (-62251860753837371957) (108350401081250000000) := by simp only [q11EdgeS005G019082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-62251860753837371957 : Int) * 1 < (0 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G019082P06AtanArgument) = N3.frac (62251860753837371957) (108350401081250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-62251860753837371957) (108350401081250000000))
  have hBridge8 : q11EdgeS005G019082P06AtanMagnitude = N3.frac (62251860753837371957) (108350401081250000000) := by simp only [q11EdgeS005G019082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (62251860753837371957 : Int) * 108350401081250000000 = (62251860753837371957 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G019082P06AtanArgument) = q11EdgeS005G019082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G019082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G019082P06AtanMagnitude = q11EdgeS005G019082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G019082P06AtanMagnitude = N3.frac (62251860753837371957) (108350401081250000000) := by simp only [q11EdgeS005G019082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (62251860753837371957 : Int) * 1 ≤ (1 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082P06AtanReduced = N3.frac (62251860753837371957) (108350401081250000000) := by simp only [q11EdgeS005G019082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (62251860753837371957 : Int) * 108350401081250000000 = (62251860753837371957 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082P06AtanMagnitude = q11EdgeS005G019082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082P06AtanIndex_exact : atIdx q11EdgeS005G019082P06AtanReduced = q11EdgeS005G019082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G019082P06AtanReduced = N3.frac (62251860753837371957) (108350401081250000000) := by simp only [q11EdgeS005G019082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 108350401081250000000 ≤ (62251860753837371957 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 108350401081250000000 ≤ (62251860753837371957 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (62251860753837371957 : Int) * 8 < (5 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G019082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G019082P06AtanIndex]
theorem q11EdgeS005G019082P06AtanRatio_exact : (q11EdgeS005G019082P06AtanReduced - (q11EdgeS005G019082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G019082P06AtanReduced * ((q11EdgeS005G019082P06AtanIndex : Rat) / 4)) = q11EdgeS005G019082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G019082P06AtanReduced = N3.frac (62251860753837371957) (108350401081250000000) := by simp only [q11EdgeS005G019082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G019082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G019082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G019082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G019082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((62251860753837371957 : Int) * 2 - (1 : Int) * 108350401081250000000) * (108350401081250000000 : Int) = (8076660213212371957 : Int) * 108350401081250000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G019082P06AtanReduced - ((q11EdgeS005G019082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (8076660213212371957) (108350401081250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (216700802162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (62251860753837371957 : Int) * (1 : Int) * (216700802162500000000 : Int) = (62251860753837371957 : Int) * 108350401081250000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P06AtanReduced * ((q11EdgeS005G019082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (62251860753837371957) (216700802162500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (216700802162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (216700802162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 216700802162500000000 + (62251860753837371957 : Int) * 1) * (216700802162500000000 : Int) = (278952662916337371957 : Int) * 1 * 216700802162500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G019082P06AtanReduced * ((q11EdgeS005G019082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (278952662916337371957) (216700802162500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (216700802162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (278952662916337371957 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (278952662916337371957 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (8076660213212371957 : Int) * 216700802162500000000 * (278952662916337371957 : Int) = (16153320426424743914 : Int) * 108350401081250000000 * (278952662916337371957 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G019082P06AtanReduced - ((q11EdgeS005G019082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082P06AtanReduced * ((q11EdgeS005G019082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (16153320426424743914) (278952662916337371957) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G019082P06AtanRatio = N3.frac (16153320426424743914) (278952662916337371957) := by simp only [q11EdgeS005G019082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (278952662916337371957 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (278952662916337371957 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (16153320426424743914 : Int) * 278952662916337371957 = (16153320426424743914 : Int) * 278952662916337371957 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G019082P06AtanReduced - ((q11EdgeS005G019082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082P06AtanReduced * ((q11EdgeS005G019082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G019082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G019082P06AtanDown_exact : rdn q11EdgeS005G019082P06AtanRatio = q11EdgeS005G019082P06AtanDown := by
  have hBridge1 : q11EdgeS005G019082P06AtanRatio = N3.frac (16153320426424743914) (278952662916337371957) := by simp only [q11EdgeS005G019082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (278952662916337371957 : Nat) := by decide +kernel
  have hInt3 : (63669453628 : Int) * 278952662916337371957 ≤ (16153320426424743914 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (16153320426424743914 : Int) * 1099511627776 < ((63669453628 : Int)+1) * 278952662916337371957 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G019082P06AtanRatio) = N3.frac (63669453628) 1099511627776 := root129_rdn_cert (63669453628 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082P06AtanDown = N3.frac (15917363407) (274877906944) := by simp only [q11EdgeS005G019082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (63669453628 : Int) * 274877906944 = (15917363407 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G019082P06AtanRatio) = q11EdgeS005G019082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G019082P06AtanUp_exact : rup q11EdgeS005G019082P06AtanRatio = q11EdgeS005G019082P06AtanUp := by
  have hBridge1 : q11EdgeS005G019082P06AtanRatio = N3.frac (16153320426424743914) (278952662916337371957) := by simp only [q11EdgeS005G019082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (278952662916337371957 : Nat) := by decide +kernel
  have hInt3 : ((63669453629 : Int)-1) * 278952662916337371957 < (16153320426424743914 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (16153320426424743914 : Int) * 1099511627776 ≤ (63669453629 : Int) * 278952662916337371957 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G019082P06AtanRatio) = N3.frac (63669453629) 1099511627776 := root129_rup_cert (63669453629 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082P06AtanUp = N3.frac (63669453629) (1099511627776) := by simp only [q11EdgeS005G019082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (63669453629 : Int) * 1099511627776 = (63669453629 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G019082P06AtanRatio) = q11EdgeS005G019082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G019082P06AtanH0 : Rat := ((774861675114455167135288442039707801269438709414006867135158088073644324026078624708906809943956779403009815876780943 : Rat) / (315 * 2 ^ 380))
def q11EdgeS005G019082P06AtanH1 : Rat := ((3415351605248617421025092438267561039726098579472530139131166540707880795933605362884589575953 : Rat) / (315 * 2 ^ 304))
def q11EdgeS005G019082P06AtanH2 : Rat := ((27110705556520914073600269455184597472378044294812324962775282883910223 : Rat) / (315 * 2 ^ 228))
def q11EdgeS005G019082P06AtanH3 : Rat := ((51247279903135634023523927984891385818392009949 : Rat) / (63 * 2 ^ 152))
def q11EdgeS005G019082P06AtanH4 : Rat := ((75350567169507548525605 : Rat) / (9 * 2 ^ 76))
def q11EdgeS005G019082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082P06AtanP1 : Rat := ((253362457830502647649 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G019082P06AtanP2 : Rat := ((64192535037913232396446474937999045227201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G019082P06AtanP3 : Rat := ((16263978451576355021063817060460999417538898772281527253500449 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G019082P06AtanP4 : Rat := ((4120681554593717996581461626915211598410260614790233518486939525688667097710294401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G019082P06AtanP5 : Rat := ((1044026006608680969587476853110219153311499196286378863759001346489283577442325538352855342593760513249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G019082P06AtanP6 : Rat := ((264516995073340010686747328644593190313000789968473353108222031799396082266043416261953053762947572929560762073723643201601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G019082P06AtanH6_exact : hsum (-q11EdgeS005G019082P06AtanDown ^ 2) 6 0 = q11EdgeS005G019082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G019082P06AtanDown = N3.frac (15917363407) (274877906944) := by simp only [q11EdgeS005G019082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15917363407 : Int) * (15917363407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (253362457830502647649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P06AtanDown ^ 2) = (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) := pow_two q11EdgeS005G019082P06AtanDown
  have hBridge8 : (q11EdgeS005G019082P06AtanDown ^ 2) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P06AtanDown ^ 2)) = N3.frac (-253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G019082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G019082P06AtanH5_exact : hsum (-q11EdgeS005G019082P06AtanDown ^ 2) 5 1 = q11EdgeS005G019082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G019082P06AtanDown = N3.frac (15917363407) (274877906944) := by simp only [q11EdgeS005G019082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15917363407 : Int) * (15917363407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (253362457830502647649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P06AtanDown ^ 2) = (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) := pow_two q11EdgeS005G019082P06AtanDown
  have hBridge8 : (q11EdgeS005G019082P06AtanDown ^ 2) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P06AtanDown ^ 2)) = N3.frac (-253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-253362457830502647649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P06AtanDown ^ 2)) * q11EdgeS005G019082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082P06AtanDown ^ 2)) * q11EdgeS005G019082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082P06AtanDown ^ 2)) * q11EdgeS005G019082P06AtanH6)) = q11EdgeS005G019082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P06AtanDown ^ 2) 5 0 q11EdgeS005G019082P06AtanH6 q11EdgeS005G019082P06AtanH5 q11EdgeS005G019082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bbcae1bf5af0fc89 : q11EdgeS005G019082P06AtanH4 = N3.frac (75350567169507548525605) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G019082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P06AtanH4_exact : hsum (-q11EdgeS005G019082P06AtanDown ^ 2) 4 2 = q11EdgeS005G019082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G019082P06AtanDown = N3.frac (15917363407) (274877906944) := by simp only [q11EdgeS005G019082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15917363407 : Int) * (15917363407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (253362457830502647649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P06AtanDown ^ 2) = (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) := pow_two q11EdgeS005G019082P06AtanDown
  have hBridge8 : (q11EdgeS005G019082P06AtanDown ^ 2) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P06AtanDown ^ 2)) = N3.frac (-253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P06AtanH4 = N3.frac (75350567169507548525605) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bbcae1bf5af0fc89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-253362457830502647649 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-23032950711863877059 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P06AtanDown ^ 2)) * q11EdgeS005G019082P06AtanH5) = N3.frac (-23032950711863877059) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-23032950711863877059 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75350567169507548525605 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082P06AtanDown ^ 2)) * q11EdgeS005G019082P06AtanH5)) = N3.frac (75350567169507548525605) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75350567169507548525605 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75350567169507548525605 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082P06AtanDown ^ 2)) * q11EdgeS005G019082P06AtanH5)) = q11EdgeS005G019082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P06AtanDown ^ 2) 4 1 q11EdgeS005G019082P06AtanH5 q11EdgeS005G019082P06AtanH4 q11EdgeS005G019082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9fd3538c47a32c5e : q11EdgeS005G019082P06AtanH3 = N3.frac (51247279903135634023523927984891385818392009949) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G019082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P06AtanH3_exact : hsum (-q11EdgeS005G019082P06AtanDown ^ 2) 3 3 = q11EdgeS005G019082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G019082P06AtanDown = N3.frac (15917363407) (274877906944) := by simp only [q11EdgeS005G019082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15917363407 : Int) * (15917363407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (253362457830502647649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P06AtanDown ^ 2) = (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) := pow_two q11EdgeS005G019082P06AtanDown
  have hBridge8 : (q11EdgeS005G019082P06AtanDown ^ 2) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P06AtanDown ^ 2)) = N3.frac (-253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P06AtanH3 = N3.frac (51247279903135634023523927984891385818392009949) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9fd3538c47a32c5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P06AtanH4 = N3.frac (75350567169507548525605) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bbcae1bf5af0fc89
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-253362457830502647649 : Int) * (75350567169507548525605 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-19091004896988813510623845041491298769552645 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P06AtanDown ^ 2)) * q11EdgeS005G019082P06AtanH4) = N3.frac (-19091004896988813510623845041491298769552645) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-19091004896988813510623845041491298769552645 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51247279903135634023523927984891385818392009949 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082P06AtanDown ^ 2)) * q11EdgeS005G019082P06AtanH4)) = N3.frac (51247279903135634023523927984891385818392009949) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51247279903135634023523927984891385818392009949 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51247279903135634023523927984891385818392009949 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082P06AtanDown ^ 2)) * q11EdgeS005G019082P06AtanH4)) = q11EdgeS005G019082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P06AtanDown ^ 2) 3 2 q11EdgeS005G019082P06AtanH4 q11EdgeS005G019082P06AtanH3 q11EdgeS005G019082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8cb4b8f447612bbd : q11EdgeS005G019082P06AtanH2 = N3.frac (27110705556520914073600269455184597472378044294812324962775282883910223) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G019082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P06AtanH2_exact : hsum (-q11EdgeS005G019082P06AtanDown ^ 2) 2 4 = q11EdgeS005G019082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G019082P06AtanDown = N3.frac (15917363407) (274877906944) := by simp only [q11EdgeS005G019082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15917363407 : Int) * (15917363407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (253362457830502647649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P06AtanDown ^ 2) = (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) := pow_two q11EdgeS005G019082P06AtanDown
  have hBridge8 : (q11EdgeS005G019082P06AtanDown ^ 2) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P06AtanDown ^ 2)) = N3.frac (-253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P06AtanH2 = N3.frac (27110705556520914073600269455184597472378044294812324962775282883910223) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8cb4b8f447612bbd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P06AtanH3 = N3.frac (51247279903135634023523927984891385818392009949) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9fd3538c47a32c5e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-253362457830502647649 : Int) * (51247279903135634023523927984891385818392009949 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-12984136793386167884816350506238049329639456621714419635431249459901 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P06AtanDown ^ 2)) * q11EdgeS005G019082P06AtanH3) = N3.frac (-12984136793386167884816350506238049329639456621714419635431249459901) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-12984136793386167884816350506238049329639456621714419635431249459901 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27110705556520914073600269455184597472378044294812324962775282883910223 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082P06AtanDown ^ 2)) * q11EdgeS005G019082P06AtanH3)) = N3.frac (27110705556520914073600269455184597472378044294812324962775282883910223) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27110705556520914073600269455184597472378044294812324962775282883910223 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27110705556520914073600269455184597472378044294812324962775282883910223 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082P06AtanDown ^ 2)) * q11EdgeS005G019082P06AtanH3)) = q11EdgeS005G019082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P06AtanDown ^ 2) 2 3 q11EdgeS005G019082P06AtanH3 q11EdgeS005G019082P06AtanH2 q11EdgeS005G019082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a63a255674174959 : q11EdgeS005G019082P06AtanH1 = N3.frac (3415351605248617421025092438267561039726098579472530139131166540707880795933605362884589575953) (((315 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G019082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P06AtanH1_exact : hsum (-q11EdgeS005G019082P06AtanDown ^ 2) 1 5 = q11EdgeS005G019082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G019082P06AtanDown = N3.frac (15917363407) (274877906944) := by simp only [q11EdgeS005G019082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15917363407 : Int) * (15917363407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (253362457830502647649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P06AtanDown ^ 2) = (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) := pow_two q11EdgeS005G019082P06AtanDown
  have hBridge8 : (q11EdgeS005G019082P06AtanDown ^ 2) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P06AtanDown ^ 2)) = N3.frac (-253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P06AtanH1 = N3.frac (3415351605248617421025092438267561039726098579472530139131166540707880795933605362884589575953) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a63a255674174959
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P06AtanH2 = N3.frac (27110705556520914073600269455184597472378044294812324962775282883910223) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8cb4b8f447612bbd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-253362457830502647649 : Int) * (27110705556520914073600269455184597472378044294812324962775282883910223 : Int) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (-6868834993319203905896318260194270840368321886242761937549414207479787668800303503518015727 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P06AtanDown ^ 2)) * q11EdgeS005G019082P06AtanH2) = N3.frac (-6868834993319203905896318260194270840368321886242761937549414207479787668800303503518015727) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 304 : Nat) : Int) + (-6868834993319203905896318260194270840368321886242761937549414207479787668800303503518015727 : Int) * 3) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (3415351605248617421025092438267561039726098579472530139131166540707880795933605362884589575953 : Int) * 3 * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082P06AtanDown ^ 2)) * q11EdgeS005G019082P06AtanH2)) = N3.frac (3415351605248617421025092438267561039726098579472530139131166540707880795933605362884589575953) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3415351605248617421025092438267561039726098579472530139131166540707880795933605362884589575953 : Int) * ((315 * 2 ^ 304 : Nat) : Int) = (3415351605248617421025092438267561039726098579472530139131166540707880795933605362884589575953 : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082P06AtanDown ^ 2)) * q11EdgeS005G019082P06AtanH2)) = q11EdgeS005G019082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P06AtanDown ^ 2) 1 4 q11EdgeS005G019082P06AtanH2 q11EdgeS005G019082P06AtanH1 q11EdgeS005G019082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9235274c0cfd23e1 : q11EdgeS005G019082P06AtanH0 = N3.frac (774861675114455167135288442039707801269438709414006867135158088073644324026078624708906809943956779403009815876780943) (((315 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G019082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P06AtanH0_exact : hsum (-q11EdgeS005G019082P06AtanDown ^ 2) 0 6 = q11EdgeS005G019082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G019082P06AtanDown = N3.frac (15917363407) (274877906944) := by simp only [q11EdgeS005G019082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15917363407 : Int) * (15917363407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (253362457830502647649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P06AtanDown ^ 2) = (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) := pow_two q11EdgeS005G019082P06AtanDown
  have hBridge8 : (q11EdgeS005G019082P06AtanDown ^ 2) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P06AtanDown ^ 2)) = N3.frac (-253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P06AtanH0 = N3.frac (774861675114455167135288442039707801269438709414006867135158088073644324026078624708906809943956779403009815876780943) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9235274c0cfd23e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P06AtanH1 = N3.frac (3415351605248617421025092438267561039726098579472530139131166540707880795933605362884589575953) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a63a255674174959
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-253362457830502647649 : Int) * (3415351605248617421025092438267561039726098579472530139131166540707880795933605362884589575953 : Int) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (-865321877061142356455159931869595518068657473281614140073938322443323350272709203311556949089997275370672682384497 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P06AtanDown ^ 2)) * q11EdgeS005G019082P06AtanH1) = N3.frac (-865321877061142356455159931869595518068657473281614140073938322443323350272709203311556949089997275370672682384497) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 380 : Nat) : Int) + (-865321877061142356455159931869595518068657473281614140073938322443323350272709203311556949089997275370672682384497 : Int) * 1) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (774861675114455167135288442039707801269438709414006867135158088073644324026078624708906809943956779403009815876780943 : Int) * 1 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082P06AtanDown ^ 2)) * q11EdgeS005G019082P06AtanH1)) = N3.frac (774861675114455167135288442039707801269438709414006867135158088073644324026078624708906809943956779403009815876780943) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (774861675114455167135288442039707801269438709414006867135158088073644324026078624708906809943956779403009815876780943 : Int) * ((315 * 2 ^ 380 : Nat) : Int) = (774861675114455167135288442039707801269438709414006867135158088073644324026078624708906809943956779403009815876780943 : Int) * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082P06AtanDown ^ 2)) * q11EdgeS005G019082P06AtanH1)) = q11EdgeS005G019082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P06AtanDown ^ 2) 0 5 q11EdgeS005G019082P06AtanH1 q11EdgeS005G019082P06AtanH0 q11EdgeS005G019082P06AtanH1_exact hBridge33
theorem q11EdgeS005G019082P06AtanP0_exact : (q11EdgeS005G019082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G019082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G019082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f73b050a7d25eed9 : q11EdgeS005G019082P06AtanP1 = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G019082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P06AtanP1_exact : (q11EdgeS005G019082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G019082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G019082P06AtanP1 = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f73b050a7d25eed9
  have hBridge2 : q11EdgeS005G019082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P06AtanDown = N3.frac (15917363407) (274877906944) := by simp only [q11EdgeS005G019082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15917363407 : Int) * (15917363407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (253362457830502647649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P06AtanDown ^ 2) = (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) := pow_two q11EdgeS005G019082P06AtanDown
  have hBridge10 : (q11EdgeS005G019082P06AtanDown ^ 2) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (253362457830502647649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (253362457830502647649 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P06AtanP0 * (q11EdgeS005G019082P06AtanDown ^ 2)) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (253362457830502647649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (253362457830502647649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P06AtanP0 * (q11EdgeS005G019082P06AtanDown ^ 2)) = q11EdgeS005G019082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P06AtanDown ^ 2) 0 q11EdgeS005G019082P06AtanP0 q11EdgeS005G019082P06AtanP1 q11EdgeS005G019082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_33561a7e026f6b81 : q11EdgeS005G019082P06AtanP2 = N3.frac (64192535037913232396446474937999045227201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G019082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P06AtanP2_exact : (q11EdgeS005G019082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G019082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G019082P06AtanP2 = N3.frac (64192535037913232396446474937999045227201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_33561a7e026f6b81
  have hBridge2 : q11EdgeS005G019082P06AtanP1 = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f73b050a7d25eed9
  have hBridge3 : q11EdgeS005G019082P06AtanDown = N3.frac (15917363407) (274877906944) := by simp only [q11EdgeS005G019082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15917363407 : Int) * (15917363407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (253362457830502647649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P06AtanDown ^ 2) = (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) := pow_two q11EdgeS005G019082P06AtanDown
  have hBridge10 : (q11EdgeS005G019082P06AtanDown ^ 2) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (253362457830502647649 : Int) * (253362457830502647649 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (64192535037913232396446474937999045227201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P06AtanP1 * (q11EdgeS005G019082P06AtanDown ^ 2)) = N3.frac (64192535037913232396446474937999045227201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64192535037913232396446474937999045227201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (64192535037913232396446474937999045227201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P06AtanP1 * (q11EdgeS005G019082P06AtanDown ^ 2)) = q11EdgeS005G019082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P06AtanDown ^ 2) 1 q11EdgeS005G019082P06AtanP1 q11EdgeS005G019082P06AtanP2 q11EdgeS005G019082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0e64f24c61304090 : q11EdgeS005G019082P06AtanP3 = N3.frac (16263978451576355021063817060460999417538898772281527253500449) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G019082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P06AtanP3_exact : (q11EdgeS005G019082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G019082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G019082P06AtanP3 = N3.frac (16263978451576355021063817060460999417538898772281527253500449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0e64f24c61304090
  have hBridge2 : q11EdgeS005G019082P06AtanP2 = N3.frac (64192535037913232396446474937999045227201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_33561a7e026f6b81
  have hBridge3 : q11EdgeS005G019082P06AtanDown = N3.frac (15917363407) (274877906944) := by simp only [q11EdgeS005G019082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15917363407 : Int) * (15917363407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (253362457830502647649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P06AtanDown ^ 2) = (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) := pow_two q11EdgeS005G019082P06AtanDown
  have hBridge10 : (q11EdgeS005G019082P06AtanDown ^ 2) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64192535037913232396446474937999045227201 : Int) * (253362457830502647649 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (16263978451576355021063817060460999417538898772281527253500449 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P06AtanP2 * (q11EdgeS005G019082P06AtanDown ^ 2)) = N3.frac (16263978451576355021063817060460999417538898772281527253500449) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16263978451576355021063817060460999417538898772281527253500449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (16263978451576355021063817060460999417538898772281527253500449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P06AtanP2 * (q11EdgeS005G019082P06AtanDown ^ 2)) = q11EdgeS005G019082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P06AtanDown ^ 2) 2 q11EdgeS005G019082P06AtanP2 q11EdgeS005G019082P06AtanP3 q11EdgeS005G019082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dc17637aeae99f4b : q11EdgeS005G019082P06AtanP4 = N3.frac (4120681554593717996581461626915211598410260614790233518486939525688667097710294401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G019082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P06AtanP4_exact : (q11EdgeS005G019082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G019082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G019082P06AtanP4 = N3.frac (4120681554593717996581461626915211598410260614790233518486939525688667097710294401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dc17637aeae99f4b
  have hBridge2 : q11EdgeS005G019082P06AtanP3 = N3.frac (16263978451576355021063817060460999417538898772281527253500449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0e64f24c61304090
  have hBridge3 : q11EdgeS005G019082P06AtanDown = N3.frac (15917363407) (274877906944) := by simp only [q11EdgeS005G019082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15917363407 : Int) * (15917363407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (253362457830502647649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P06AtanDown ^ 2) = (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) := pow_two q11EdgeS005G019082P06AtanDown
  have hBridge10 : (q11EdgeS005G019082P06AtanDown ^ 2) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16263978451576355021063817060460999417538898772281527253500449 : Int) * (253362457830502647649 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4120681554593717996581461626915211598410260614790233518486939525688667097710294401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P06AtanP3 * (q11EdgeS005G019082P06AtanDown ^ 2)) = N3.frac (4120681554593717996581461626915211598410260614790233518486939525688667097710294401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4120681554593717996581461626915211598410260614790233518486939525688667097710294401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4120681554593717996581461626915211598410260614790233518486939525688667097710294401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P06AtanP3 * (q11EdgeS005G019082P06AtanDown ^ 2)) = q11EdgeS005G019082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P06AtanDown ^ 2) 3 q11EdgeS005G019082P06AtanP3 q11EdgeS005G019082P06AtanP4 q11EdgeS005G019082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9e3580a26f5b21c3 : q11EdgeS005G019082P06AtanP5 = N3.frac (1044026006608680969587476853110219153311499196286378863759001346489283577442325538352855342593760513249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G019082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P06AtanP5_exact : (q11EdgeS005G019082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G019082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G019082P06AtanP5 = N3.frac (1044026006608680969587476853110219153311499196286378863759001346489283577442325538352855342593760513249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9e3580a26f5b21c3
  have hBridge2 : q11EdgeS005G019082P06AtanP4 = N3.frac (4120681554593717996581461626915211598410260614790233518486939525688667097710294401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dc17637aeae99f4b
  have hBridge3 : q11EdgeS005G019082P06AtanDown = N3.frac (15917363407) (274877906944) := by simp only [q11EdgeS005G019082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15917363407 : Int) * (15917363407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (253362457830502647649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P06AtanDown ^ 2) = (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) := pow_two q11EdgeS005G019082P06AtanDown
  have hBridge10 : (q11EdgeS005G019082P06AtanDown ^ 2) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4120681554593717996581461626915211598410260614790233518486939525688667097710294401 : Int) * (253362457830502647649 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1044026006608680969587476853110219153311499196286378863759001346489283577442325538352855342593760513249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P06AtanP4 * (q11EdgeS005G019082P06AtanDown ^ 2)) = N3.frac (1044026006608680969587476853110219153311499196286378863759001346489283577442325538352855342593760513249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1044026006608680969587476853110219153311499196286378863759001346489283577442325538352855342593760513249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1044026006608680969587476853110219153311499196286378863759001346489283577442325538352855342593760513249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P06AtanP4 * (q11EdgeS005G019082P06AtanDown ^ 2)) = q11EdgeS005G019082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P06AtanDown ^ 2) 4 q11EdgeS005G019082P06AtanP4 q11EdgeS005G019082P06AtanP5 q11EdgeS005G019082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2215e623875b7abb : q11EdgeS005G019082P06AtanP6 = N3.frac (264516995073340010686747328644593190313000789968473353108222031799396082266043416261953053762947572929560762073723643201601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G019082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P06AtanP6_exact : (q11EdgeS005G019082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G019082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G019082P06AtanP6 = N3.frac (264516995073340010686747328644593190313000789968473353108222031799396082266043416261953053762947572929560762073723643201601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2215e623875b7abb
  have hBridge2 : q11EdgeS005G019082P06AtanP5 = N3.frac (1044026006608680969587476853110219153311499196286378863759001346489283577442325538352855342593760513249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9e3580a26f5b21c3
  have hBridge3 : q11EdgeS005G019082P06AtanDown = N3.frac (15917363407) (274877906944) := by simp only [q11EdgeS005G019082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15917363407 : Int) * (15917363407 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (253362457830502647649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P06AtanDown ^ 2) = (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanDown) := pow_two q11EdgeS005G019082P06AtanDown
  have hBridge10 : (q11EdgeS005G019082P06AtanDown ^ 2) = N3.frac (253362457830502647649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1044026006608680969587476853110219153311499196286378863759001346489283577442325538352855342593760513249 : Int) * (253362457830502647649 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (264516995073340010686747328644593190313000789968473353108222031799396082266043416261953053762947572929560762073723643201601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P06AtanP5 * (q11EdgeS005G019082P06AtanDown ^ 2)) = N3.frac (264516995073340010686747328644593190313000789968473353108222031799396082266043416261953053762947572929560762073723643201601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (264516995073340010686747328644593190313000789968473353108222031799396082266043416261953053762947572929560762073723643201601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (264516995073340010686747328644593190313000789968473353108222031799396082266043416261953053762947572929560762073723643201601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P06AtanP5 * (q11EdgeS005G019082P06AtanDown ^ 2)) = q11EdgeS005G019082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P06AtanDown ^ 2) 5 q11EdgeS005G019082P06AtanP5 q11EdgeS005G019082P06AtanP6 q11EdgeS005G019082P06AtanP5_exact hBridge19
def q11EdgeS005G019082P06AtanSeries : QI := ⟨((12114858208952928647329151367393263514309878677613418287951783024524269223723744848023881986365480318662394052124059527592714553215556401691556777597963 : Rat) / (4095 * 2 ^ 494)), ((12114858209143421192752820904556817743640314264120670826174475223713215859348947063438106987339909458440023727880794548581470366781334502655875271844853 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS005G019082P06AtanShifted : QI := ⟨((10416405371284847849356862329618614454035610414724795702019965972699596296428191891337426661530207203277942777868397956775817211220744750149136585043166017639593349147 : Rat) / (390529632568359375 * 2 ^ 494)), ((2083281074260602926836115419974562485300884304682157129919828077373471302423470966206647606892790698472861484013209015923224452199469355081684290268486435638822344289 : Rat) / (78105926513671875 * 2 ^ 494))⟩
def q11EdgeS005G019082P06AtanPositive : QI := ⟨((10416405371284847849356862329618614454035610414724795702019965972699596296428191891337426661530207203277942777868397956775817211220744750149136585043166017639593349147 : Rat) / (390529632568359375 * 2 ^ 494)), ((2083281074260602926836115419974562485300884304682157129919828077373471302423470966206647606892790698472861484013209015923224452199469355081684290268486435638822344289 : Rat) / (78105926513671875 * 2 ^ 494))⟩
def q11EdgeS005G019082P06AtanValue : QI := ⟨((-573384367771 : Rat) / 1099511627776), ((-573384367769 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2d212e442eb5da5a : q11EdgeS005G019082P06AtanSeries.lo = N3.frac (12114858208952928647329151367393263514309878677613418287951783024524269223723744848023881986365480318662394052124059527592714553215556401691556777597963) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G019082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f6fea2ae1b4c5e56 : q11EdgeS005G019082P06AtanSeries.hi = N3.frac (12114858209143421192752820904556817743640314264120670826174475223713215859348947063438106987339909458440023727880794548581470366781334502655875271844853) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G019082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P06AtanSeries_exact : atser q11EdgeS005G019082P06AtanRatio = q11EdgeS005G019082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G019082P06AtanRatio q11EdgeS005G019082P06AtanDown q11EdgeS005G019082P06AtanUp q11EdgeS005G019082P06AtanH0 q11EdgeS005G019082P06AtanP6 q11EdgeS005G019082P06AtanSeries
    q11EdgeS005G019082P06AtanDown_exact q11EdgeS005G019082P06AtanUp_exact q11EdgeS005G019082P06AtanH0_exact q11EdgeS005G019082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P06AtanDown = N3.frac (15917363407) (274877906944) := by simp only [q11EdgeS005G019082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082P06AtanUp = N3.frac (63669453629) (1099511627776) := by simp only [q11EdgeS005G019082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082P06AtanH0 = N3.frac (774861675114455167135288442039707801269438709414006867135158088073644324026078624708906809943956779403009815876780943) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9235274c0cfd23e1
  have hBridge7 : q11EdgeS005G019082P06AtanP6 = N3.frac (264516995073340010686747328644593190313000789968473353108222031799396082266043416261953053762947572929560762073723643201601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2215e623875b7abb
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (15917363407 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G019082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (15917363407 : Int) * (774861675114455167135288442039707801269438709414006867135158088073644324026078624708906809943956779403009815876780943 : Int) * (((315 * 2 ^ 418 : Nat) : Int) : Int) = (12333754872953551214101309265712885396898591860655819320183876274263509284385954814646439283575041361259039748898880603063152801 : Int) * 274877906944 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanH0) = N3.frac (12333754872953551214101309265712885396898591860655819320183876274263509284385954814646439283575041361259039748898880603063152801) (((315 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15917363407 : Int) * (264516995073340010686747328644593190313000789968473353108222031799396082266043416261953053762947572929560762073723643201601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4210413137909981567374220868822450555889545650606270434419403079794897564560681112681280264318245349808454262815322154527888081214607 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanP6) = N3.frac (4210413137909981567374220868822450555889545650606270434419403079794897564560681112681280264318245349808454262815322154527888081214607) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (4210413137909981567374220868822450555889545650606270434419403079794897564560681112681280264318245349808454262815322154527888081214607 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4210413137909981567374220868822450555889545650606270434419403079794897564560681112681280264318245349808454262815322154527888081214607 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanP6) / (13 : Rat)) = N3.frac (4210413137909981567374220868822450555889545650606270434419403079794897564560681112681280264318245349808454262815322154527888081214607) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((12333754872953551214101309265712885396898591860655819320183876274263509284385954814646439283575041361259039748898880603063152801 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4210413137909981567374220868822450555889545650606270434419403079794897564560681112681280264318245349808454262815322154527888081214607 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (12114858208952928647329151367393263514309878677613418287951783024524269223723744848023881986365480318662394052124059527592714553215556401691556777597963 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanH0) - ((q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanP6) / (13 : Rat))) = N3.frac (12114858208952928647329151367393263514309878677613418287951783024524269223723744848023881986365480318662394052124059527592714553215556401691556777597963) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((12333754872953551214101309265712885396898591860655819320183876274263509284385954814646439283575041361259039748898880603063152801 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4210413137909981567374220868822450555889545650606270434419403079794897564560681112681280264318245349808454262815322154527888081214607 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (12114858208952931299889428250681650960069026035757268498365542906474642907947685118809347659594581307868960572618629906918900126868513754261047942800373 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanH0) + ((q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanP6) / (13 : Rat))) = N3.frac (12114858208952931299889428250681650960069026035757268498365542906474642907947685118809347659594581307868960572618629906918900126868513754261047942800373) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((63669453629 : Int) * 274877906944 - (15917363407 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G019082P06AtanUp - q11EdgeS005G019082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((12114858208952931299889428250681650960069026035757268498365542906474642907947685118809347659594581307868960572618629906918900126868513754261047942800373 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 494 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (12114858209143421192752820904556817743640314264120670826174475223713215859348947063438106987339909458440023727880794548581470366781334502655875271844853 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanH0) + ((q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G019082P06AtanUp - q11EdgeS005G019082P06AtanDown)) = N3.frac (12114858209143421192752820904556817743640314264120670826174475223713215859348947063438106987339909458440023727880794548581470366781334502655875271844853) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G019082P06AtanSeries.lo = N3.frac (12114858208952928647329151367393263514309878677613418287951783024524269223723744848023881986365480318662394052124059527592714553215556401691556777597963) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d212e442eb5da5a
  have hBridge52 : q11EdgeS005G019082P06AtanSeries.hi = N3.frac (12114858209143421192752820904556817743640314264120670826174475223713215859348947063438106987339909458440023727880794548581470366781334502655875271844853) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f6fea2ae1b4c5e56
  have hInt53 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (12114858208952928647329151367393263514309878677613418287951783024524269223723744848023881986365480318662394052124059527592714553215556401691556777597963 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (12114858208952928647329151367393263514309878677613418287951783024524269223723744848023881986365480318662394052124059527592714553215556401691556777597963 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanH0) - ((q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanP6) / (13 : Rat))) = q11EdgeS005G019082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (12114858209143421192752820904556817743640314264120670826174475223713215859348947063438106987339909458440023727880794548581470366781334502655875271844853 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (12114858209143421192752820904556817743640314264120670826174475223713215859348947063438106987339909458440023727880794548581470366781334502655875271844853 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanH0) + ((q11EdgeS005G019082P06AtanDown * q11EdgeS005G019082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G019082P06AtanUp - q11EdgeS005G019082P06AtanDown)) = q11EdgeS005G019082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e9a91dcb984476de : q11EdgeS005G019082P06AtanShifted.lo = N3.frac (10416405371284847849356862329618614454035610414724795702019965972699596296428191891337426661530207203277942777868397956775817211220744750149136585043166017639593349147) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G019082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4a8a14479471a39 : q11EdgeS005G019082P06AtanShifted.hi = N3.frac (2083281074260602926836115419974562485300884304682157129919828077373471302423470966206647606892790698472861484013209015923224452199469355081684290268486435638822344289) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G019082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P06AtanShifted_exact : atanS q11EdgeS005G019082P06AtanReduced = q11EdgeS005G019082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G019082P06AtanReduced q11EdgeS005G019082P06AtanRatio q11EdgeS005G019082P06AtanIndex q11EdgeS005G019082P06AtanSeries q11EdgeS005G019082P06AtanShifted
    q11EdgeS005G019082P06AtanIndex_exact q11EdgeS005G019082P06AtanRatio_exact q11EdgeS005G019082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082P06AtanSeries.lo = N3.frac (12114858208952928647329151367393263514309878677613418287951783024524269223723744848023881986365480318662394052124059527592714553215556401691556777597963) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d212e442eb5da5a
  have hBridge9 : q11EdgeS005G019082P06AtanSeries.hi = N3.frac (12114858209143421192752820904556817743640314264120670826174475223713215859348947063438106987339909458440023727880794548581470366781334502655875271844853) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f6fea2ae1b4c5e56
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (12114858208952928647329151367393263514309878677613418287951783024524269223723744848023881986365480318662394052124059527592714553215556401691556777597963 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (10416405371284847849356862329618614454035610414724795702019965972699596296428191891337426661530207203277942777868397956775817211220744750149136585043166017639593349147 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G019082P06AtanSeries.lo) = N3.frac (10416405371284847849356862329618614454035610414724795702019965972699596296428191891337426661530207203277942777868397956775817211220744750149136585043166017639593349147) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (12114858209143421192752820904556817743640314264120670826174475223713215859348947063438106987339909458440023727880794548581470366781334502655875271844853 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (2083281074260602926836115419974562485300884304682157129919828077373471302423470966206647606892790698472861484013209015923224452199469355081684290268486435638822344289 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G019082P06AtanSeries.hi) = N3.frac (2083281074260602926836115419974562485300884304682157129919828077373471302423470966206647606892790698472861484013209015923224452199469355081684290268486435638822344289) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G019082P06AtanShifted.lo = N3.frac (10416405371284847849356862329618614454035610414724795702019965972699596296428191891337426661530207203277942777868397956775817211220744750149136585043166017639593349147) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9a91dcb984476de
  have hBridge21 : q11EdgeS005G019082P06AtanShifted.hi = N3.frac (2083281074260602926836115419974562485300884304682157129919828077373471302423470966206647606892790698472861484013209015923224452199469355081684290268486435638822344289) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a4a8a14479471a39
  have hInt22 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (10416405371284847849356862329618614454035610414724795702019965972699596296428191891337426661530207203277942777868397956775817211220744750149136585043166017639593349147 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (10416405371284847849356862329618614454035610414724795702019965972699596296428191891337426661530207203277942777868397956775817211220744750149136585043166017639593349147 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G019082P06AtanSeries.lo) = q11EdgeS005G019082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (2083281074260602926836115419974562485300884304682157129919828077373471302423470966206647606892790698472861484013209015923224452199469355081684290268486435638822344289 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (2083281074260602926836115419974562485300884304682157129919828077373471302423470966206647606892790698472861484013209015923224452199469355081684290268486435638822344289 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G019082P06AtanSeries.hi) = q11EdgeS005G019082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G019082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6fc5f724598b31b0 : q11EdgeS005G019082P06AtanPositive.lo = N3.frac (10416405371284847849356862329618614454035610414724795702019965972699596296428191891337426661530207203277942777868397956775817211220744750149136585043166017639593349147) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G019082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4af4af9c0de8bdc9 : q11EdgeS005G019082P06AtanPositive.hi = N3.frac (2083281074260602926836115419974562485300884304682157129919828077373471302423470966206647606892790698472861484013209015923224452199469355081684290268486435638822344289) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G019082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P06AtanPositive_exact : atanP q11EdgeS005G019082P06AtanMagnitude = q11EdgeS005G019082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G019082P06AtanMagnitude q11EdgeS005G019082P06AtanReduced q11EdgeS005G019082P06AtanShifted q11EdgeS005G019082P06AtanPositive
    q11EdgeS005G019082P06AtanReduced_exact q11EdgeS005G019082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P06AtanMagnitude = N3.frac (62251860753837371957) (108350401081250000000) := by simp only [q11EdgeS005G019082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (62251860753837371957 : Int) * 1 ≤ (1 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P06AtanShifted.lo = N3.frac (10416405371284847849356862329618614454035610414724795702019965972699596296428191891337426661530207203277942777868397956775817211220744750149136585043166017639593349147) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9a91dcb984476de
  have hBridge10 : q11EdgeS005G019082P06AtanShifted.hi = N3.frac (2083281074260602926836115419974562485300884304682157129919828077373471302423470966206647606892790698472861484013209015923224452199469355081684290268486435638822344289) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a4a8a14479471a39
  have hBridge11 : q11EdgeS005G019082P06AtanPositive.lo = N3.frac (10416405371284847849356862329618614454035610414724795702019965972699596296428191891337426661530207203277942777868397956775817211220744750149136585043166017639593349147) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6fc5f724598b31b0
  have hBridge12 : q11EdgeS005G019082P06AtanPositive.hi = N3.frac (2083281074260602926836115419974562485300884304682157129919828077373471302423470966206647606892790698472861484013209015923224452199469355081684290268486435638822344289) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4af4af9c0de8bdc9
  have hInt13 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt14 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt15 : (10416405371284847849356862329618614454035610414724795702019965972699596296428191891337426661530207203277942777868397956775817211220744750149136585043166017639593349147 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (10416405371284847849356862329618614454035610414724795702019965972699596296428191891337426661530207203277942777868397956775817211220744750149136585043166017639593349147 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G019082P06AtanShifted.lo = q11EdgeS005G019082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt19 : (2083281074260602926836115419974562485300884304682157129919828077373471302423470966206647606892790698472861484013209015923224452199469355081684290268486435638822344289 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (2083281074260602926836115419974562485300884304682157129919828077373471302423470966206647606892790698472861484013209015923224452199469355081684290268486435638822344289 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G019082P06AtanShifted.hi = q11EdgeS005G019082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G019082P06AtanValue_exact : atanI q11EdgeS005G019082P06AtanArgument = q11EdgeS005G019082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G019082P06AtanArgument q11EdgeS005G019082P06AtanMagnitude q11EdgeS005G019082P06AtanPositive q11EdgeS005G019082P06AtanValue
    q11EdgeS005G019082P06AtanMagnitude_exact q11EdgeS005G019082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P06AtanArgument = N3.frac (-62251860753837371957) (108350401081250000000) := by simp only [q11EdgeS005G019082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-62251860753837371957 : Int) * 1 < (0 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P06AtanPositive.lo = N3.frac (10416405371284847849356862329618614454035610414724795702019965972699596296428191891337426661530207203277942777868397956775817211220744750149136585043166017639593349147) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6fc5f724598b31b0
  have hBridge10 : q11EdgeS005G019082P06AtanPositive.hi = N3.frac (2083281074260602926836115419974562485300884304682157129919828077373471302423470966206647606892790698472861484013209015923224452199469355081684290268486435638822344289) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4af4af9c0de8bdc9
  have hBridge11 : (-q11EdgeS005G019082P06AtanPositive.hi) = N3.frac (-2083281074260602926836115419974562485300884304682157129919828077373471302423470966206647606892790698472861484013209015923224452199469355081684290268486435638822344289) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2083281074260602926836115419974562485300884304682157129919828077373471302423470966206647606892790698472861484013209015923224452199469355081684290268486435638822344289) (((78105926513671875 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt13 : (-573384367771 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) ≤ (-2083281074260602926836115419974562485300884304682157129919828077373471302423470966206647606892790698472861484013209015923224452199469355081684290268486435638822344289 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 998726315970631553575261544300900136558918069984407280174213250909509523999282154323206004323902157160353067317902781051667264048013400094190876582185811121312628736 rfl
  have hInt14 : (-2083281074260602926836115419974562485300884304682157129919828077373471302423470966206647606892790698472861484013209015923224452199469355081684290268486435638822344289 : Int) * 1099511627776 < ((-573384367771 : Int)+1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2996136282011864755020876160700042370328741115707172989440864170861083373021636662674498211940160224683237958601522256684851317329075827508702333017814188878687371263 rfl
  have hBridge15 : (rdn (-q11EdgeS005G019082P06AtanPositive.hi)) = N3.frac (-573384367771) 1099511627776 := root129_rdn_cert (-573384367771 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G019082P06AtanPositive.lo) = N3.frac (-10416405371284847849356862329618614454035610414724795702019965972699596296428191891337426661530207203277942777868397956775817211220744750149136585043166017639593349147) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (10416405371284847849356862329618614454035610414724795702019965972699596296428191891337426661530207203277942777868397956775817211220744750149136585043166017639593349147) (((390529632568359375 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((-573384367769 : Int)-1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) < (-10416405371284847849356862329618614454035610414724795702019965972699596296428191891337426661530207203277942777868397956775817211220744750149136585043166017639593349147 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4993909742919636474222697203041123651160354130215105812600910238138980602726705630064279855447450465610616158379222496840141364329192664845149680483187372678528892927 rfl
  have hInt19 : (-10416405371284847849356862329618614454035610414724795702019965972699596296428191891337426661530207203277942777868397956775817211220744750149136585043166017639593349147 : Int) * 1099511627776 ≤ (-573384367769 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14980403246992845068757991321963588883277941798242795535474476870713983882377888454924241225872861443607338971217902691842451542556253473169316367516812627321471107072 rfl
  have hBridge20 : (rup (-q11EdgeS005G019082P06AtanPositive.lo)) = N3.frac (-573384367769) 1099511627776 := root129_rup_cert (-573384367769 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G019082P06AtanValue.lo = N3.frac (-573384367771) (1099511627776) := by simp only [q11EdgeS005G019082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G019082P06AtanValue.hi = N3.frac (-573384367769) (1099511627776) := by simp only [q11EdgeS005G019082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-573384367771 : Int) * 1099511627776 = (-573384367771 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G019082P06AtanPositive.hi)) = q11EdgeS005G019082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-573384367769 : Int) * 1099511627776 = (-573384367769 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G019082P06AtanPositive.lo)) = q11EdgeS005G019082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G019082P06 : EV := ⟨⟨((-10450521117 : Rat) / 1099511627776), ((-10450521113 : Rat) / 1099511627776)⟩, ⟨((7520604329 : Rat) / 68719476736), ((60164834633 : Rat) / 549755813888)⟩, ⟨((-573384367771 : Rat) / 1099511627776), ((-573384367769 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G019082P06AtU_exact : edge q11EdgeS005G019082P06U q11EdgeS005G019082Y = q11EdgeS005G019082P06 := by
  refine q11Edge082_exact q11EdgeS005G019082P06U q11EdgeS005G019082Y q11EdgeS005G019082P06LogArgument q11EdgeS005G019082P06AtanArgument q11EdgeS005G019082P06LogValue q11EdgeS005G019082P06AtanValue q11EdgeS005G019082P06
    q11EdgeS005G019082P06LogArgument_exact q11EdgeS005G019082P06AtanArgument_exact q11EdgeS005G019082P06LogValue_exact q11EdgeS005G019082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P06U = N3.frac (-186755582261512115871) (336019785482100605000) := by simp only [q11EdgeS005G019082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (336019785482100605000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-186755582261512115871 : Int) * 1 < (0 : Int) * 336019785482100605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G019082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (67203957096420121 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 67203957096420121 ≤ (65010240648750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G019082P06LogValue.lo = N3.frac (7520604329) (34359738368) := by simp only [q11EdgeS005G019082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G019082P06LogValue.hi = N3.frac (60164834633) (274877906944) := by simp only [q11EdgeS005G019082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (7520604329 : Int) * (68719476736 : Int) = (7520604329 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P06LogValue.lo) = N3.frac (7520604329) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (60164834633 : Int) * (549755813888 : Int) = (60164834633 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P06LogValue.hi) = N3.frac (60164834633) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G019082P06AtanValue.lo = N3.frac (-573384367771) (1099511627776) := by simp only [q11EdgeS005G019082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G019082P06AtanValue.hi = N3.frac (-573384367769) (1099511627776) := by simp only [q11EdgeS005G019082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((60164834633 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-489590979255 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P06LogValue.hi) - (1 : Rat)) = N3.frac (-489590979255) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (36945766130036676911534440448000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-186755582261512115871 : Int) * (-489590979255 : Int) * (36945766130036676911534440448000 : Int) = (18286769680150284861265983451221 : Int) * 336019785482100605000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P06LogValue.hi) - (1 : Rat))) = N3.frac (18286769680150284861265983451221) (36945766130036676911534440448000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (65010240648750000 : Int) * (-573384367771 : Int) * (4618220766254584613941805056 : Int) = (-2329740983314005226964765625 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G019082Y * q11EdgeS005G019082P06AtanValue.lo) = N3.frac (-2329740983314005226964765625) (4618220766254584613941805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (36945766130036676911534440448000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (36945766130036676911534440448000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((18286769680150284861265983451221 : Int) * 4618220766254584613941805056 + (-2329740983314005226964765625 : Int) * 36945766130036676911534440448000) * (36945766130036676911534440448000 : Int) = (-351158186361756954452141548779 : Int) * 36945766130036676911534440448000 * 4618220766254584613941805056 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P06AtanValue.lo)) = N3.frac (-351158186361756954452141548779) (36945766130036676911534440448000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((7520604329 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-61198872407 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P06LogValue.lo) - (1 : Rat)) = N3.frac (-61198872407) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (23091103831272923069709025280000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-186755582261512115871 : Int) * (-61198872407 : Int) * (23091103831272923069709025280000 : Int) = (11429231050117272486073928671497 : Int) * 336019785482100605000 * 68719476736 := by decide +kernel
  have hBridge67 : (q11EdgeS005G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P06LogValue.lo) - (1 : Rat))) = N3.frac (11429231050117272486073928671497) (23091103831272923069709025280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (65010240648750000 : Int) * (-573384367769 : Int) * (4618220766254584613941805056 : Int) = (-2329740983305878946883671875 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G019082Y * q11EdgeS005G019082P06AtanValue.hi) = N3.frac (-2329740983305878946883671875) (4618220766254584613941805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (23091103831272923069709025280000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (23091103831272923069709025280000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((11429231050117272486073928671497 : Int) * 4618220766254584613941805056 + (-2329740983305878946883671875 : Int) * 23091103831272923069709025280000) * (23091103831272923069709025280000 : Int) = (-219473866412122248344430703503 : Int) * 23091103831272923069709025280000 * 4618220766254584613941805056 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P06AtanValue.hi)) = N3.frac (-219473866412122248344430703503) (23091103831272923069709025280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (36945766130036676911534440448000 : Nat) := by decide +kernel
  have hInt79 : (-10450521117 : Int) * 36945766130036676911534440448000 ≤ (-351158186361756954452141548779 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-351158186361756954452141548779 : Int) * 1099511627776 < ((-10450521117 : Int)+1) * 36945766130036676911534440448000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P06AtanValue.lo))) = N3.frac (-10450521117) 1099511627776 := root129_rdn_cert (-10450521117 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (23091103831272923069709025280000 : Nat) := by decide +kernel
  have hInt83 : ((-10450521113 : Int)-1) * 23091103831272923069709025280000 < (-219473866412122248344430703503 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-219473866412122248344430703503 : Int) * 1099511627776 ≤ (-10450521113 : Int) * 23091103831272923069709025280000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P06AtanValue.hi))) = N3.frac (-10450521113) 1099511627776 := root129_rup_cert (-10450521113 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G019082P06.g.lo = N3.frac (-10450521117) (1099511627776) := by simp only [q11EdgeS005G019082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-10450521117 : Int) * 1099511627776 = (-10450521117 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P06AtanValue.lo))) = q11EdgeS005G019082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G019082P06.g.hi = N3.frac (-10450521113) (1099511627776) := by simp only [q11EdgeS005G019082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-10450521113 : Int) * 1099511627776 = (-10450521113 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P06AtanValue.hi))) = q11EdgeS005G019082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G019082P06.l.lo = N3.frac (7520604329) (68719476736) := by simp only [q11EdgeS005G019082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (7520604329 : Int) * 68719476736 = (7520604329 : Int) * 68719476736 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P06LogValue.lo) = q11EdgeS005G019082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G019082P06.l.hi = N3.frac (60164834633) (549755813888) := by simp only [q11EdgeS005G019082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (60164834633 : Int) * 549755813888 = (60164834633 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P06LogValue.hi) = q11EdgeS005G019082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G019082P06.a.lo = N3.frac (-573384367771) (1099511627776) := by simp only [q11EdgeS005G019082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-573384367771 : Int) * 1099511627776 = (-573384367771 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G019082P06AtanValue.lo = q11EdgeS005G019082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G019082P06.a.hi = N3.frac (-573384367769) (1099511627776) := by simp only [q11EdgeS005G019082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-573384367769 : Int) * 1099511627776 = (-573384367769 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G019082P06AtanValue.hi = q11EdgeS005G019082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G019082P06_exact : edge (q11EdgeS005G019082X - pinnedEdge 6) q11EdgeS005G019082Y = q11EdgeS005G019082P06 := by
  rw [q11EdgeS005G019082P06U_exact]
  exact q11EdgeS005G019082P06AtU_exact

end Li2Lean.P0.Q11Data
end
