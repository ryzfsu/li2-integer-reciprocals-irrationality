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

def q11EdgeS005G019082P00U : Rat := ((65259256850063337879 : Rat) / 336019785482100605000)
def q11EdgeS005G019082P00LogArgument : Rat := ((109917055334832209210242056953986916218641 : Rat) / 112909296235436908513360843341366025000000)
def q11EdgeS005G019082P00AtanArgument : Rat := ((21753085616687779293 : Rat) / 108350401081250000000)
theorem q11EdgeS005G019082P00U_exact : q11EdgeS005G019082X - pinnedEdge 0 = q11EdgeS005G019082P00U := by
  have hBridge1 : q11EdgeS005G019082X = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((149264203220588489129 : Int) * 32 - (8 : Int) * 336019785482100605000) * (336019785482100605000 : Int) = (65259256850063337879 : Int) * 336019785482100605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082X - pinnedEdge 0) = N3.frac (65259256850063337879) (336019785482100605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G019082P00U = N3.frac (65259256850063337879) (336019785482100605000) := by simp only [q11EdgeS005G019082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (65259256850063337879 : Int) * 336019785482100605000 = (65259256850063337879 : Int) * 336019785482100605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G019082X - pinnedEdge 0) = q11EdgeS005G019082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G019082P00LogArgument_exact : q11EdgeS005G019082P00U ^ 2 + q11EdgeS005G019082Y ^ 2 = q11EdgeS005G019082P00LogArgument := by
  have hBridge1 : q11EdgeS005G019082P00U = N3.frac (65259256850063337879) (336019785482100605000) := by simp only [q11EdgeS005G019082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (65259256850063337879 : Int) * (65259256850063337879 : Int) * (112909296235436908513360843341366025000000 : Int) = (4258770604622538688327994453986916218641 : Int) * 336019785482100605000 * 336019785482100605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P00U * q11EdgeS005G019082P00U) = N3.frac (4258770604622538688327994453986916218641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P00U ^ 2) = (q11EdgeS005G019082P00U * q11EdgeS005G019082P00U) := pow_two q11EdgeS005G019082P00U
  have hBridge8 : (q11EdgeS005G019082P00U ^ 2) = N3.frac (4258770604622538688327994453986916218641) (112909296235436908513360843341366025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4258770604622538688327994453986916218641 : Int) * 4516371849417476340534433733654641 + (4226331389208386820876562500000000 : Int) * 112909296235436908513360843341366025000000) * (112909296235436908513360843341366025000000 : Int) = (109917055334832209210242056953986916218641 : Int) * 112909296235436908513360843341366025000000 * 4516371849417476340534433733654641 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G019082P00U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = N3.frac (109917055334832209210242056953986916218641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082P00LogArgument = N3.frac (109917055334832209210242056953986916218641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (109917055334832209210242056953986916218641 : Int) * 112909296235436908513360843341366025000000 = (109917055334832209210242056953986916218641 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G019082P00U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = q11EdgeS005G019082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G019082P00AtanArgument_exact : q11EdgeS005G019082P00U / q11EdgeS005G019082Y = q11EdgeS005G019082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G019082P00U = N3.frac (65259256850063337879) (336019785482100605000) := by simp only [q11EdgeS005G019082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65010240648750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (65259256850063337879 : Int) * 67203957096420121 * (108350401081250000000 : Int) = (21753085616687779293 : Int) * 336019785482100605000 * (65010240648750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P00U / q11EdgeS005G019082Y) = N3.frac (21753085616687779293) (108350401081250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G019082P00AtanArgument = N3.frac (21753085616687779293) (108350401081250000000) := by simp only [q11EdgeS005G019082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21753085616687779293 : Int) * 108350401081250000000 = (21753085616687779293 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082P00U / q11EdgeS005G019082Y) = q11EdgeS005G019082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G019082P00LogK : Int := 0
def q11EdgeS005G019082P00LogDown : Rat := ((1070373162007 : Rat) / 1099511627776)
def q11EdgeS005G019082P00LogUp : Rat := ((133796645251 : Rat) / 137438953472)
def q11EdgeS005G019082P00LogY : Rat := ((-29138465769 : Rat) / 2169884789783)
theorem q11EdgeS005G019082P00LogK_exact : logRed q11EdgeS005G019082P00LogArgument = q11EdgeS005G019082P00LogK := by
  have hBridge1 : q11EdgeS005G019082P00LogArgument = N3.frac (109917055334832209210242056953986916218641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (112909296235436908513360843341366025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (18108468593935579464183567470262700446961 : Int) * 109917055334832209210242056953986916218641 + (-17628570993111781008861541266379835388908 : Int) * 112909296235436908513360843341366025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G019082P00LogArgument.num = (109917055334832209210242056953986916218641 : Int) ∧ q11EdgeS005G019082P00LogArgument.den = (112909296235436908513360843341366025000000 : Nat) := N3.canonical hInt2 (18108468593935579464183567470262700446961) (-17628570993111781008861541266379835388908) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 109917055334832209210242056953986916218641 := by decide +kernel
  have hInt6 : (109917055334832209210242056953986916218641 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 109917055334832209210242056953986916218641 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (109917055334832209210242056953986916218641 : Int) * 1 * (112909296235436908513360843341366025000000 : Int) = (109917055334832209210242056953986916218641 : Int) * 112909296235436908513360843341366025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P00LogArgument / pow2z (0 : Int)) = N3.frac (109917055334832209210242056953986916218641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (109917055334832209210242056953986916218641 : Int) * 3 ≤ (4 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G019082P00LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 112909296235436908513360843341366025000000 ≤ (109917055334832209210242056953986916218641 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G019082P00LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 136 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G019082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G019082P00LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 109917055334832209210242056953986916218641 : Int) - (Nat.log2 112909296235436908513360843341366025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G019082P00LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G019082P00LogDown_exact : rdn (q11EdgeS005G019082P00LogArgument / pow2z q11EdgeS005G019082P00LogK) = q11EdgeS005G019082P00LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082P00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G019082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G019082P00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P00LogArgument = N3.frac (109917055334832209210242056953986916218641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (109917055334832209210242056953986916218641 : Int) * 1 * (112909296235436908513360843341366025000000 : Int) = (109917055334832209210242056953986916218641 : Int) * 112909296235436908513360843341366025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P00LogArgument / pow2z q11EdgeS005G019082P00LogK) = N3.frac (109917055334832209210242056953986916218641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (112909296235436908513360843341366025000000 : Nat) := by decide +kernel
  have hInt17 : (1070373162007 : Int) * 112909296235436908513360843341366025000000 ≤ (109917055334832209210242056953986916218641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (109917055334832209210242056953986916218641 : Int) * 1099511627776 < ((1070373162007 : Int)+1) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G019082P00LogArgument / pow2z q11EdgeS005G019082P00LogK)) = N3.frac (1070373162007) 1099511627776 := root129_rdn_cert (1070373162007 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082P00LogDown = N3.frac (1070373162007) (1099511627776) := by simp only [q11EdgeS005G019082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1070373162007 : Int) * 1099511627776 = (1070373162007 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G019082P00LogArgument / pow2z q11EdgeS005G019082P00LogK)) = q11EdgeS005G019082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082P00LogUp_exact : rup (q11EdgeS005G019082P00LogArgument / pow2z q11EdgeS005G019082P00LogK) = q11EdgeS005G019082P00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082P00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G019082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G019082P00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P00LogArgument = N3.frac (109917055334832209210242056953986916218641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (109917055334832209210242056953986916218641 : Int) * 1 * (112909296235436908513360843341366025000000 : Int) = (109917055334832209210242056953986916218641 : Int) * 112909296235436908513360843341366025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P00LogArgument / pow2z q11EdgeS005G019082P00LogK) = N3.frac (109917055334832209210242056953986916218641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (112909296235436908513360843341366025000000 : Nat) := by decide +kernel
  have hInt17 : ((1070373162008 : Int)-1) * 112909296235436908513360843341366025000000 < (109917055334832209210242056953986916218641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (109917055334832209210242056953986916218641 : Int) * 1099511627776 ≤ (1070373162008 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G019082P00LogArgument / pow2z q11EdgeS005G019082P00LogK)) = N3.frac (1070373162008) 1099511627776 := root129_rup_cert (1070373162008 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082P00LogUp = N3.frac (133796645251) (137438953472) := by simp only [q11EdgeS005G019082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1070373162008 : Int) * 137438953472 = (133796645251 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G019082P00LogArgument / pow2z q11EdgeS005G019082P00LogK)) = q11EdgeS005G019082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082P00LogY_exact : logCoordinate q11EdgeS005G019082P00LogDown = q11EdgeS005G019082P00LogY := by
  have hBridge1 : q11EdgeS005G019082P00LogDown = N3.frac (1070373162007) (1099511627776) := by simp only [q11EdgeS005G019082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1070373162007 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-29138465769 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082P00LogDown - (1 : Rat)) = N3.frac (-29138465769) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1070373162007 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2169884789783 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082P00LogDown + (1 : Rat)) = N3.frac (2169884789783) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-29138465769 : Int) * 1099511627776 * (2169884789783 : Int) = (-29138465769 : Int) * 1099511627776 * (2169884789783 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G019082P00LogDown - (1 : Rat)) / (q11EdgeS005G019082P00LogDown + (1 : Rat))) = N3.frac (-29138465769) (2169884789783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G019082P00LogDown = ((q11EdgeS005G019082P00LogDown - (1 : Rat)) / (q11EdgeS005G019082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G019082P00LogDown = N3.frac (-29138465769) (2169884789783) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G019082P00LogY = N3.frac (-29138465769) (2169884789783) := by simp only [q11EdgeS005G019082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-29138465769 : Int) * 2169884789783 = (-29138465769 : Int) * 2169884789783 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G019082P00LogDown = q11EdgeS005G019082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G019082P00LogH0 : Rat := ((127278647604394932749923100106923572832271269035614094720882087848517236520430555817624362729147912792226972992975109741746644 : Rat) / 127270996657389094375446132591302146847901759254393225665824288276575866627286659916127445785650302927117847083701899191694695)
def q11EdgeS005G019082P00LogH1 : Rat := ((27033550382435380681987529907735857301623277449771505126919649367671856321170131199819659154192583127 : Rat) / 81091876199265344441293245906365502496622533746920271044920346993747394786158534775055212045676449765)
def q11EdgeS005G019082P00LogH2 : Rat := ((1148335211813627309342308521488724097139847510333504193629468984166702964384 : Rat) / 5740936495286461944765941987089319213965712245277272473524581634632671228295)
def q11EdgeS005G019082P00LogH3 : Rat := ((243893543572541463911969246795436118317174246977815 : Rat) / 1707015353795507422507339308712258333063161482631917)
def q11EdgeS005G019082P00LogH4 : Rat := ((51800041461934095775910228 : Rat) / 466131600092229796017521811)
def q11EdgeS005G019082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082P00LogP1 : Rat := ((849050187371184761361 : Rat) / 4708400000931614101187089)
def q11EdgeS005G019082P00LogP2 : Rat := ((720886220675043951227992976080622518572321 : Rat) / 22169030568772823668926484528730627702118980293921)
def q11EdgeS005G019082P00LogP3 : Rat := ((612068580737451312813045689340688172199710168726616760804888881 : Rat) / 104380663550662944450289854310714894799376586277768590427719666084230385969)
def q11EdgeS005G019082P00LogP4 : Rat := ((519676943159148165124908765516121725120365200728600206050879462535536244576107327041 : Rat) / 491465916359183905704807550947669712100742628769213763908608163598469059310051725909425527549554241)
def q11EdgeS005G019082P00LogP5 : Rat := ((441231805961759282491353038835332585113207419723940937229352069990827664128050622681379735457037167262801 : Rat) / 2314018121043438079553566047114584488143668350079876830287714332301379393223393816656862650648187325947597219703670894394449)
def q11EdgeS005G019082P00LogP6 : Rat := ((374627947525957956249067799869436856863657266866712658391062218198485045136891309101339436333923328374273118392337230757432161 : Rat) / 10895322923276695765736529460914667305168022449615221313830802661595127370386490457540842396284438655020270628642147514735368534518290628486712068961)
theorem q11EdgeS005G019082P00LogH6_exact : hsum (q11EdgeS005G019082P00LogY ^ 2) 6 0 = q11EdgeS005G019082P00LogH6 := by
  have hBridge1 : q11EdgeS005G019082P00LogY = N3.frac (-29138465769) (2169884789783) := by simp only [q11EdgeS005G019082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29138465769 : Int) * (-29138465769 : Int) * (4708400000931614101187089 : Int) = (849050187371184761361 : Int) * 2169884789783 * 2169884789783 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) = N3.frac (849050187371184761361) (4708400000931614101187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P00LogY ^ 2) = (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) := pow_two q11EdgeS005G019082P00LogY
  have hBridge8 : (q11EdgeS005G019082P00LogY ^ 2) = N3.frac (849050187371184761361) (4708400000931614101187089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G019082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G019082P00LogH5_exact : hsum (q11EdgeS005G019082P00LogY ^ 2) 5 1 = q11EdgeS005G019082P00LogH5 := by
  have hBridge1 : q11EdgeS005G019082P00LogY = N3.frac (-29138465769) (2169884789783) := by simp only [q11EdgeS005G019082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29138465769 : Int) * (-29138465769 : Int) * (4708400000931614101187089 : Int) = (849050187371184761361 : Int) * 2169884789783 * 2169884789783 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) = N3.frac (849050187371184761361) (4708400000931614101187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P00LogY ^ 2) = (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) := pow_two q11EdgeS005G019082P00LogY
  have hBridge8 : (q11EdgeS005G019082P00LogY ^ 2) = N3.frac (849050187371184761361) (4708400000931614101187089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (849050187371184761361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4708400000931614101187089 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P00LogY ^ 2) * q11EdgeS005G019082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082P00LogY ^ 2) * q11EdgeS005G019082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082P00LogY ^ 2) * q11EdgeS005G019082P00LogH6)) = q11EdgeS005G019082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P00LogY ^ 2) 5 0 q11EdgeS005G019082P00LogH6 q11EdgeS005G019082P00LogH5 q11EdgeS005G019082P00LogH6_exact hBridge32
theorem q11EdgeS005G019082P00LogH4_exact : hsum (q11EdgeS005G019082P00LogY ^ 2) 4 2 = q11EdgeS005G019082P00LogH4 := by
  have hBridge1 : q11EdgeS005G019082P00LogY = N3.frac (-29138465769) (2169884789783) := by simp only [q11EdgeS005G019082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29138465769 : Int) * (-29138465769 : Int) * (4708400000931614101187089 : Int) = (849050187371184761361 : Int) * 2169884789783 * 2169884789783 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) = N3.frac (849050187371184761361) (4708400000931614101187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P00LogY ^ 2) = (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) := pow_two q11EdgeS005G019082P00LogY
  have hBridge8 : (q11EdgeS005G019082P00LogY ^ 2) = N3.frac (849050187371184761361) (4708400000931614101187089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P00LogH4 = N3.frac (51800041461934095775910228) (466131600092229796017521811) := by simp only [q11EdgeS005G019082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51792400010247755113057979 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (849050187371184761361 : Int) * (1 : Int) * (51792400010247755113057979 : Int) = (849050187371184761361 : Int) * 4708400000931614101187089 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P00LogY ^ 2) * q11EdgeS005G019082P00LogH5) = N3.frac (849050187371184761361) (51792400010247755113057979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51792400010247755113057979 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (466131600092229796017521811 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51792400010247755113057979 + (849050187371184761361 : Int) * 9) * (466131600092229796017521811 : Int) = (51800041461934095775910228 : Int) * 9 * 51792400010247755113057979 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082P00LogY ^ 2) * q11EdgeS005G019082P00LogH5)) = N3.frac (51800041461934095775910228) (466131600092229796017521811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (466131600092229796017521811 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (466131600092229796017521811 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51800041461934095775910228 : Int) * 466131600092229796017521811 = (51800041461934095775910228 : Int) * 466131600092229796017521811 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082P00LogY ^ 2) * q11EdgeS005G019082P00LogH5)) = q11EdgeS005G019082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P00LogY ^ 2) 4 1 q11EdgeS005G019082P00LogH5 q11EdgeS005G019082P00LogH4 q11EdgeS005G019082P00LogH5_exact hBridge32
theorem q11EdgeS005G019082P00LogH3_exact : hsum (q11EdgeS005G019082P00LogY ^ 2) 3 3 = q11EdgeS005G019082P00LogH3 := by
  have hBridge1 : q11EdgeS005G019082P00LogY = N3.frac (-29138465769) (2169884789783) := by simp only [q11EdgeS005G019082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29138465769 : Int) * (-29138465769 : Int) * (4708400000931614101187089 : Int) = (849050187371184761361 : Int) * 2169884789783 * 2169884789783 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) = N3.frac (849050187371184761361) (4708400000931614101187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P00LogY ^ 2) = (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) := pow_two q11EdgeS005G019082P00LogY
  have hBridge8 : (q11EdgeS005G019082P00LogY ^ 2) = N3.frac (849050187371184761361) (4708400000931614101187089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P00LogH3 = N3.frac (243893543572541463911969246795436118317174246977815) (1707015353795507422507339308712258333063161482631917) := by simp only [q11EdgeS005G019082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P00LogH4 = N3.frac (51800041461934095775910228) (466131600092229796017521811) := by simp only [q11EdgeS005G019082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (466131600092229796017521811 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (243859336256501060358191329816036904723308783233131 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (849050187371184761361 : Int) * (51800041461934095775910228 : Int) * (243859336256501060358191329816036904723308783233131 : Int) = (4886759434343364825416711342744799123637677812 : Int) * 4708400000931614101187089 * 466131600092229796017521811 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P00LogY ^ 2) * q11EdgeS005G019082P00LogH4) = N3.frac (4886759434343364825416711342744799123637677812) (243859336256501060358191329816036904723308783233131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (243859336256501060358191329816036904723308783233131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1707015353795507422507339308712258333063161482631917 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 243859336256501060358191329816036904723308783233131 + (4886759434343364825416711342744799123637677812 : Int) * 7) * (1707015353795507422507339308712258333063161482631917 : Int) = (243893543572541463911969246795436118317174246977815 : Int) * 7 * 243859336256501060358191329816036904723308783233131 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082P00LogY ^ 2) * q11EdgeS005G019082P00LogH4)) = N3.frac (243893543572541463911969246795436118317174246977815) (1707015353795507422507339308712258333063161482631917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1707015353795507422507339308712258333063161482631917 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1707015353795507422507339308712258333063161482631917 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (243893543572541463911969246795436118317174246977815 : Int) * 1707015353795507422507339308712258333063161482631917 = (243893543572541463911969246795436118317174246977815 : Int) * 1707015353795507422507339308712258333063161482631917 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082P00LogY ^ 2) * q11EdgeS005G019082P00LogH4)) = q11EdgeS005G019082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P00LogY ^ 2) 3 2 q11EdgeS005G019082P00LogH4 q11EdgeS005G019082P00LogH3 q11EdgeS005G019082P00LogH4_exact hBridge32
theorem q11EdgeS005G019082P00LogH2_exact : hsum (q11EdgeS005G019082P00LogY ^ 2) 2 4 = q11EdgeS005G019082P00LogH2 := by
  have hBridge1 : q11EdgeS005G019082P00LogY = N3.frac (-29138465769) (2169884789783) := by simp only [q11EdgeS005G019082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29138465769 : Int) * (-29138465769 : Int) * (4708400000931614101187089 : Int) = (849050187371184761361 : Int) * 2169884789783 * 2169884789783 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) = N3.frac (849050187371184761361) (4708400000931614101187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P00LogY ^ 2) = (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) := pow_two q11EdgeS005G019082P00LogY
  have hBridge8 : (q11EdgeS005G019082P00LogY ^ 2) = N3.frac (849050187371184761361) (4708400000931614101187089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P00LogH2 = N3.frac (1148335211813627309342308521488724097139847510333504193629468984166702964384) (5740936495286461944765941987089319213965712245277272473524581634632671228295) := by simp only [q11EdgeS005G019082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P00LogH3 = N3.frac (243893543572541463911969246795436118317174246977815) (1707015353795507422507339308712258333063161482631917) := by simp only [q11EdgeS005G019082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1707015353795507422507339308712258333063161482631917 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1148187299057292388953188397417863842793142449055454494704916326926534245659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (849050187371184761361 : Int) * (243893543572541463911969246795436118317174246977815 : Int) * (1148187299057292388953188397417863842793142449055454494704916326926534245659 : Int) = (29582551266984077824024814172050869341012255609939784910531448033743745 : Int) * 4708400000931614101187089 * 1707015353795507422507339308712258333063161482631917 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P00LogY ^ 2) * q11EdgeS005G019082P00LogH3) = N3.frac (29582551266984077824024814172050869341012255609939784910531448033743745) (1148187299057292388953188397417863842793142449055454494704916326926534245659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1148187299057292388953188397417863842793142449055454494704916326926534245659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5740936495286461944765941987089319213965712245277272473524581634632671228295 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1148187299057292388953188397417863842793142449055454494704916326926534245659 + (29582551266984077824024814172050869341012255609939784910531448033743745 : Int) * 5) * (5740936495286461944765941987089319213965712245277272473524581634632671228295 : Int) = (1148335211813627309342308521488724097139847510333504193629468984166702964384 : Int) * 5 * 1148187299057292388953188397417863842793142449055454494704916326926534245659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082P00LogY ^ 2) * q11EdgeS005G019082P00LogH3)) = N3.frac (1148335211813627309342308521488724097139847510333504193629468984166702964384) (5740936495286461944765941987089319213965712245277272473524581634632671228295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5740936495286461944765941987089319213965712245277272473524581634632671228295 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5740936495286461944765941987089319213965712245277272473524581634632671228295 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1148335211813627309342308521488724097139847510333504193629468984166702964384 : Int) * 5740936495286461944765941987089319213965712245277272473524581634632671228295 = (1148335211813627309342308521488724097139847510333504193629468984166702964384 : Int) * 5740936495286461944765941987089319213965712245277272473524581634632671228295 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082P00LogY ^ 2) * q11EdgeS005G019082P00LogH3)) = q11EdgeS005G019082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P00LogY ^ 2) 2 3 q11EdgeS005G019082P00LogH3 q11EdgeS005G019082P00LogH2 q11EdgeS005G019082P00LogH3_exact hBridge32
theorem q11EdgeS005G019082P00LogH1_exact : hsum (q11EdgeS005G019082P00LogY ^ 2) 1 5 = q11EdgeS005G019082P00LogH1 := by
  have hBridge1 : q11EdgeS005G019082P00LogY = N3.frac (-29138465769) (2169884789783) := by simp only [q11EdgeS005G019082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29138465769 : Int) * (-29138465769 : Int) * (4708400000931614101187089 : Int) = (849050187371184761361 : Int) * 2169884789783 * 2169884789783 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) = N3.frac (849050187371184761361) (4708400000931614101187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P00LogY ^ 2) = (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) := pow_two q11EdgeS005G019082P00LogY
  have hBridge8 : (q11EdgeS005G019082P00LogY ^ 2) = N3.frac (849050187371184761361) (4708400000931614101187089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P00LogH1 = N3.frac (27033550382435380681987529907735857301623277449771505126919649367671856321170131199819659154192583127) (81091876199265344441293245906365502496622533746920271044920346993747394786158534775055212045676449765) := by simp only [q11EdgeS005G019082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P00LogH2 = N3.frac (1148335211813627309342308521488724097139847510333504193629468984166702964384) (5740936495286461944765941987089319213965712245277272473524581634632671228295) := by simp only [q11EdgeS005G019082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5740936495286461944765941987089319213965712245277272473524581634632671228295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (27030625399755114813764415302121834165540844582306757014973448997915798262052844925018404015225483255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (849050187371184761361 : Int) * (1148335211813627309342308521488724097139847510333504193629468984166702964384 : Int) * (27030625399755114813764415302121834165540844582306757014973448997915798262052844925018404015225483255 : Int) = (974994226755289407704868538007712027477622488249370648733456585352686372428758267085046322366624 : Int) * 4708400000931614101187089 * 5740936495286461944765941987089319213965712245277272473524581634632671228295 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P00LogY ^ 2) * q11EdgeS005G019082P00LogH2) = N3.frac (974994226755289407704868538007712027477622488249370648733456585352686372428758267085046322366624) (27030625399755114813764415302121834165540844582306757014973448997915798262052844925018404015225483255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27030625399755114813764415302121834165540844582306757014973448997915798262052844925018404015225483255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (81091876199265344441293245906365502496622533746920271044920346993747394786158534775055212045676449765 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 27030625399755114813764415302121834165540844582306757014973448997915798262052844925018404015225483255 + (974994226755289407704868538007712027477622488249370648733456585352686372428758267085046322366624 : Int) * 3) * (81091876199265344441293245906365502496622533746920271044920346993747394786158534775055212045676449765 : Int) = (27033550382435380681987529907735857301623277449771505126919649367671856321170131199819659154192583127 : Int) * 3 * 27030625399755114813764415302121834165540844582306757014973448997915798262052844925018404015225483255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082P00LogY ^ 2) * q11EdgeS005G019082P00LogH2)) = N3.frac (27033550382435380681987529907735857301623277449771505126919649367671856321170131199819659154192583127) (81091876199265344441293245906365502496622533746920271044920346993747394786158534775055212045676449765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81091876199265344441293245906365502496622533746920271044920346993747394786158534775055212045676449765 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (81091876199265344441293245906365502496622533746920271044920346993747394786158534775055212045676449765 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27033550382435380681987529907735857301623277449771505126919649367671856321170131199819659154192583127 : Int) * 81091876199265344441293245906365502496622533746920271044920346993747394786158534775055212045676449765 = (27033550382435380681987529907735857301623277449771505126919649367671856321170131199819659154192583127 : Int) * 81091876199265344441293245906365502496622533746920271044920346993747394786158534775055212045676449765 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082P00LogY ^ 2) * q11EdgeS005G019082P00LogH2)) = q11EdgeS005G019082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P00LogY ^ 2) 1 4 q11EdgeS005G019082P00LogH2 q11EdgeS005G019082P00LogH1 q11EdgeS005G019082P00LogH2_exact hBridge32
theorem q11EdgeS005G019082P00LogH0_exact : hsum (q11EdgeS005G019082P00LogY ^ 2) 0 6 = q11EdgeS005G019082P00LogH0 := by
  have hBridge1 : q11EdgeS005G019082P00LogY = N3.frac (-29138465769) (2169884789783) := by simp only [q11EdgeS005G019082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29138465769 : Int) * (-29138465769 : Int) * (4708400000931614101187089 : Int) = (849050187371184761361 : Int) * 2169884789783 * 2169884789783 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) = N3.frac (849050187371184761361) (4708400000931614101187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P00LogY ^ 2) = (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) := pow_two q11EdgeS005G019082P00LogY
  have hBridge8 : (q11EdgeS005G019082P00LogY ^ 2) = N3.frac (849050187371184761361) (4708400000931614101187089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P00LogH0 = N3.frac (127278647604394932749923100106923572832271269035614094720882087848517236520430555817624362729147912792226972992975109741746644) (127270996657389094375446132591302146847901759254393225665824288276575866627286659916127445785650302927117847083701899191694695) := by simp only [q11EdgeS005G019082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P00LogH1 = N3.frac (27033550382435380681987529907735857301623277449771505126919649367671856321170131199819659154192583127) (81091876199265344441293245906365502496622533746920271044920346993747394786158534775055212045676449765) := by simp only [q11EdgeS005G019082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (81091876199265344441293245906365502496622533746920271044920346993747394786158534775055212045676449765 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (127270996657389094375446132591302146847901759254393225665824288276575866627286659916127445785650302927117847083701899191694695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (849050187371184761361 : Int) * (27033550382435380681987529907735857301623277449771505126919649367671856321170131199819659154192583127 : Int) * (127270996657389094375446132591302146847901759254393225665824288276575866627286659916127445785650302927117847083701899191694695 : Int) = (7650947005838374476967515621425984369509781220869055057799571941369893143895901496916943497609865109125909273210550051949 : Int) * 4708400000931614101187089 * 81091876199265344441293245906365502496622533746920271044920346993747394786158534775055212045676449765 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P00LogY ^ 2) * q11EdgeS005G019082P00LogH1) = N3.frac (7650947005838374476967515621425984369509781220869055057799571941369893143895901496916943497609865109125909273210550051949) (127270996657389094375446132591302146847901759254393225665824288276575866627286659916127445785650302927117847083701899191694695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (127270996657389094375446132591302146847901759254393225665824288276575866627286659916127445785650302927117847083701899191694695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (127270996657389094375446132591302146847901759254393225665824288276575866627286659916127445785650302927117847083701899191694695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 127270996657389094375446132591302146847901759254393225665824288276575866627286659916127445785650302927117847083701899191694695 + (7650947005838374476967515621425984369509781220869055057799571941369893143895901496916943497609865109125909273210550051949 : Int) * 1) * (127270996657389094375446132591302146847901759254393225665824288276575866627286659916127445785650302927117847083701899191694695 : Int) = (127278647604394932749923100106923572832271269035614094720882087848517236520430555817624362729147912792226972992975109741746644 : Int) * 1 * 127270996657389094375446132591302146847901759254393225665824288276575866627286659916127445785650302927117847083701899191694695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082P00LogY ^ 2) * q11EdgeS005G019082P00LogH1)) = N3.frac (127278647604394932749923100106923572832271269035614094720882087848517236520430555817624362729147912792226972992975109741746644) (127270996657389094375446132591302146847901759254393225665824288276575866627286659916127445785650302927117847083701899191694695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127270996657389094375446132591302146847901759254393225665824288276575866627286659916127445785650302927117847083701899191694695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (127270996657389094375446132591302146847901759254393225665824288276575866627286659916127445785650302927117847083701899191694695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (127278647604394932749923100106923572832271269035614094720882087848517236520430555817624362729147912792226972992975109741746644 : Int) * 127270996657389094375446132591302146847901759254393225665824288276575866627286659916127445785650302927117847083701899191694695 = (127278647604394932749923100106923572832271269035614094720882087848517236520430555817624362729147912792226972992975109741746644 : Int) * 127270996657389094375446132591302146847901759254393225665824288276575866627286659916127445785650302927117847083701899191694695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082P00LogY ^ 2) * q11EdgeS005G019082P00LogH1)) = q11EdgeS005G019082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P00LogY ^ 2) 0 5 q11EdgeS005G019082P00LogH1 q11EdgeS005G019082P00LogH0 q11EdgeS005G019082P00LogH1_exact hBridge32
theorem q11EdgeS005G019082P00LogP0_exact : (q11EdgeS005G019082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G019082P00LogP0 := by
  have hBridge1 : q11EdgeS005G019082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G019082P00LogP1_exact : (q11EdgeS005G019082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G019082P00LogP1 := by
  have hBridge1 : q11EdgeS005G019082P00LogP1 = N3.frac (849050187371184761361) (4708400000931614101187089) := by simp only [q11EdgeS005G019082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P00LogY = N3.frac (-29138465769) (2169884789783) := by simp only [q11EdgeS005G019082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29138465769 : Int) * (-29138465769 : Int) * (4708400000931614101187089 : Int) = (849050187371184761361 : Int) * 2169884789783 * 2169884789783 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) = N3.frac (849050187371184761361) (4708400000931614101187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P00LogY ^ 2) = (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) := pow_two q11EdgeS005G019082P00LogY
  have hBridge10 : (q11EdgeS005G019082P00LogY ^ 2) = N3.frac (849050187371184761361) (4708400000931614101187089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (849050187371184761361 : Int) * (4708400000931614101187089 : Int) = (849050187371184761361 : Int) * 1 * 4708400000931614101187089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P00LogP0 * (q11EdgeS005G019082P00LogY ^ 2)) = N3.frac (849050187371184761361) (4708400000931614101187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (849050187371184761361 : Int) * 4708400000931614101187089 = (849050187371184761361 : Int) * 4708400000931614101187089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P00LogP0 * (q11EdgeS005G019082P00LogY ^ 2)) = q11EdgeS005G019082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P00LogY ^ 2) 0 q11EdgeS005G019082P00LogP0 q11EdgeS005G019082P00LogP1 q11EdgeS005G019082P00LogP0_exact hBridge19
theorem q11EdgeS005G019082P00LogP2_exact : (q11EdgeS005G019082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G019082P00LogP2 := by
  have hBridge1 : q11EdgeS005G019082P00LogP2 = N3.frac (720886220675043951227992976080622518572321) (22169030568772823668926484528730627702118980293921) := by simp only [q11EdgeS005G019082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P00LogP1 = N3.frac (849050187371184761361) (4708400000931614101187089) := by simp only [q11EdgeS005G019082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P00LogY = N3.frac (-29138465769) (2169884789783) := by simp only [q11EdgeS005G019082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29138465769 : Int) * (-29138465769 : Int) * (4708400000931614101187089 : Int) = (849050187371184761361 : Int) * 2169884789783 * 2169884789783 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) = N3.frac (849050187371184761361) (4708400000931614101187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P00LogY ^ 2) = (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) := pow_two q11EdgeS005G019082P00LogY
  have hBridge10 : (q11EdgeS005G019082P00LogY ^ 2) = N3.frac (849050187371184761361) (4708400000931614101187089) := hBridge9.trans hBridge8
  have hInt11 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (22169030568772823668926484528730627702118980293921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (849050187371184761361 : Int) * (849050187371184761361 : Int) * (22169030568772823668926484528730627702118980293921 : Int) = (720886220675043951227992976080622518572321 : Int) * 4708400000931614101187089 * 4708400000931614101187089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P00LogP1 * (q11EdgeS005G019082P00LogY ^ 2)) = N3.frac (720886220675043951227992976080622518572321) (22169030568772823668926484528730627702118980293921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22169030568772823668926484528730627702118980293921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (22169030568772823668926484528730627702118980293921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (720886220675043951227992976080622518572321 : Int) * 22169030568772823668926484528730627702118980293921 = (720886220675043951227992976080622518572321 : Int) * 22169030568772823668926484528730627702118980293921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P00LogP1 * (q11EdgeS005G019082P00LogY ^ 2)) = q11EdgeS005G019082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P00LogY ^ 2) 1 q11EdgeS005G019082P00LogP1 q11EdgeS005G019082P00LogP2 q11EdgeS005G019082P00LogP1_exact hBridge19
theorem q11EdgeS005G019082P00LogP3_exact : (q11EdgeS005G019082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G019082P00LogP3 := by
  have hBridge1 : q11EdgeS005G019082P00LogP3 = N3.frac (612068580737451312813045689340688172199710168726616760804888881) (104380663550662944450289854310714894799376586277768590427719666084230385969) := by simp only [q11EdgeS005G019082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P00LogP2 = N3.frac (720886220675043951227992976080622518572321) (22169030568772823668926484528730627702118980293921) := by simp only [q11EdgeS005G019082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P00LogY = N3.frac (-29138465769) (2169884789783) := by simp only [q11EdgeS005G019082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29138465769 : Int) * (-29138465769 : Int) * (4708400000931614101187089 : Int) = (849050187371184761361 : Int) * 2169884789783 * 2169884789783 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) = N3.frac (849050187371184761361) (4708400000931614101187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P00LogY ^ 2) = (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) := pow_two q11EdgeS005G019082P00LogY
  have hBridge10 : (q11EdgeS005G019082P00LogY ^ 2) = N3.frac (849050187371184761361) (4708400000931614101187089) := hBridge9.trans hBridge8
  have hInt11 : (22169030568772823668926484528730627702118980293921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (104380663550662944450289854310714894799376586277768590427719666084230385969 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (720886220675043951227992976080622518572321 : Int) * (849050187371184761361 : Int) * (104380663550662944450289854310714894799376586277768590427719666084230385969 : Int) = (612068580737451312813045689340688172199710168726616760804888881 : Int) * 22169030568772823668926484528730627702118980293921 * 4708400000931614101187089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P00LogP2 * (q11EdgeS005G019082P00LogY ^ 2)) = N3.frac (612068580737451312813045689340688172199710168726616760804888881) (104380663550662944450289854310714894799376586277768590427719666084230385969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (104380663550662944450289854310714894799376586277768590427719666084230385969 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (104380663550662944450289854310714894799376586277768590427719666084230385969 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (612068580737451312813045689340688172199710168726616760804888881 : Int) * 104380663550662944450289854310714894799376586277768590427719666084230385969 = (612068580737451312813045689340688172199710168726616760804888881 : Int) * 104380663550662944450289854310714894799376586277768590427719666084230385969 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P00LogP2 * (q11EdgeS005G019082P00LogY ^ 2)) = q11EdgeS005G019082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P00LogY ^ 2) 2 q11EdgeS005G019082P00LogP2 q11EdgeS005G019082P00LogP3 q11EdgeS005G019082P00LogP2_exact hBridge19
theorem q11EdgeS005G019082P00LogP4_exact : (q11EdgeS005G019082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G019082P00LogP4 := by
  have hBridge1 : q11EdgeS005G019082P00LogP4 = N3.frac (519676943159148165124908765516121725120365200728600206050879462535536244576107327041) (491465916359183905704807550947669712100742628769213763908608163598469059310051725909425527549554241) := by simp only [q11EdgeS005G019082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P00LogP3 = N3.frac (612068580737451312813045689340688172199710168726616760804888881) (104380663550662944450289854310714894799376586277768590427719666084230385969) := by simp only [q11EdgeS005G019082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P00LogY = N3.frac (-29138465769) (2169884789783) := by simp only [q11EdgeS005G019082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29138465769 : Int) * (-29138465769 : Int) * (4708400000931614101187089 : Int) = (849050187371184761361 : Int) * 2169884789783 * 2169884789783 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) = N3.frac (849050187371184761361) (4708400000931614101187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P00LogY ^ 2) = (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) := pow_two q11EdgeS005G019082P00LogY
  have hBridge10 : (q11EdgeS005G019082P00LogY ^ 2) = N3.frac (849050187371184761361) (4708400000931614101187089) := hBridge9.trans hBridge8
  have hInt11 : (104380663550662944450289854310714894799376586277768590427719666084230385969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (491465916359183905704807550947669712100742628769213763908608163598469059310051725909425527549554241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (612068580737451312813045689340688172199710168726616760804888881 : Int) * (849050187371184761361 : Int) * (491465916359183905704807550947669712100742628769213763908608163598469059310051725909425527549554241 : Int) = (519676943159148165124908765516121725120365200728600206050879462535536244576107327041 : Int) * 104380663550662944450289854310714894799376586277768590427719666084230385969 * 4708400000931614101187089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P00LogP3 * (q11EdgeS005G019082P00LogY ^ 2)) = N3.frac (519676943159148165124908765516121725120365200728600206050879462535536244576107327041) (491465916359183905704807550947669712100742628769213763908608163598469059310051725909425527549554241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (491465916359183905704807550947669712100742628769213763908608163598469059310051725909425527549554241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (491465916359183905704807550947669712100742628769213763908608163598469059310051725909425527549554241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (519676943159148165124908765516121725120365200728600206050879462535536244576107327041 : Int) * 491465916359183905704807550947669712100742628769213763908608163598469059310051725909425527549554241 = (519676943159148165124908765516121725120365200728600206050879462535536244576107327041 : Int) * 491465916359183905704807550947669712100742628769213763908608163598469059310051725909425527549554241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P00LogP3 * (q11EdgeS005G019082P00LogY ^ 2)) = q11EdgeS005G019082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P00LogY ^ 2) 3 q11EdgeS005G019082P00LogP3 q11EdgeS005G019082P00LogP4 q11EdgeS005G019082P00LogP3_exact hBridge19
theorem q11EdgeS005G019082P00LogP5_exact : (q11EdgeS005G019082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G019082P00LogP5 := by
  have hBridge1 : q11EdgeS005G019082P00LogP5 = N3.frac (441231805961759282491353038835332585113207419723940937229352069990827664128050622681379735457037167262801) (2314018121043438079553566047114584488143668350079876830287714332301379393223393816656862650648187325947597219703670894394449) := by simp only [q11EdgeS005G019082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P00LogP4 = N3.frac (519676943159148165124908765516121725120365200728600206050879462535536244576107327041) (491465916359183905704807550947669712100742628769213763908608163598469059310051725909425527549554241) := by simp only [q11EdgeS005G019082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P00LogY = N3.frac (-29138465769) (2169884789783) := by simp only [q11EdgeS005G019082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29138465769 : Int) * (-29138465769 : Int) * (4708400000931614101187089 : Int) = (849050187371184761361 : Int) * 2169884789783 * 2169884789783 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) = N3.frac (849050187371184761361) (4708400000931614101187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P00LogY ^ 2) = (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) := pow_two q11EdgeS005G019082P00LogY
  have hBridge10 : (q11EdgeS005G019082P00LogY ^ 2) = N3.frac (849050187371184761361) (4708400000931614101187089) := hBridge9.trans hBridge8
  have hInt11 : (491465916359183905704807550947669712100742628769213763908608163598469059310051725909425527549554241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2314018121043438079553566047114584488143668350079876830287714332301379393223393816656862650648187325947597219703670894394449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (519676943159148165124908765516121725120365200728600206050879462535536244576107327041 : Int) * (849050187371184761361 : Int) * (2314018121043438079553566047114584488143668350079876830287714332301379393223393816656862650648187325947597219703670894394449 : Int) = (441231805961759282491353038835332585113207419723940937229352069990827664128050622681379735457037167262801 : Int) * 491465916359183905704807550947669712100742628769213763908608163598469059310051725909425527549554241 * 4708400000931614101187089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P00LogP4 * (q11EdgeS005G019082P00LogY ^ 2)) = N3.frac (441231805961759282491353038835332585113207419723940937229352069990827664128050622681379735457037167262801) (2314018121043438079553566047114584488143668350079876830287714332301379393223393816656862650648187325947597219703670894394449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2314018121043438079553566047114584488143668350079876830287714332301379393223393816656862650648187325947597219703670894394449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2314018121043438079553566047114584488143668350079876830287714332301379393223393816656862650648187325947597219703670894394449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (441231805961759282491353038835332585113207419723940937229352069990827664128050622681379735457037167262801 : Int) * 2314018121043438079553566047114584488143668350079876830287714332301379393223393816656862650648187325947597219703670894394449 = (441231805961759282491353038835332585113207419723940937229352069990827664128050622681379735457037167262801 : Int) * 2314018121043438079553566047114584488143668350079876830287714332301379393223393816656862650648187325947597219703670894394449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P00LogP4 * (q11EdgeS005G019082P00LogY ^ 2)) = q11EdgeS005G019082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P00LogY ^ 2) 4 q11EdgeS005G019082P00LogP4 q11EdgeS005G019082P00LogP5 q11EdgeS005G019082P00LogP4_exact hBridge19
theorem q11EdgeS005G019082P00LogP6_exact : (q11EdgeS005G019082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G019082P00LogP6 := by
  have hBridge1 : q11EdgeS005G019082P00LogP6 = N3.frac (374627947525957956249067799869436856863657266866712658391062218198485045136891309101339436333923328374273118392337230757432161) (10895322923276695765736529460914667305168022449615221313830802661595127370386490457540842396284438655020270628642147514735368534518290628486712068961) := by simp only [q11EdgeS005G019082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P00LogP5 = N3.frac (441231805961759282491353038835332585113207419723940937229352069990827664128050622681379735457037167262801) (2314018121043438079553566047114584488143668350079876830287714332301379393223393816656862650648187325947597219703670894394449) := by simp only [q11EdgeS005G019082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P00LogY = N3.frac (-29138465769) (2169884789783) := by simp only [q11EdgeS005G019082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29138465769 : Int) * (-29138465769 : Int) * (4708400000931614101187089 : Int) = (849050187371184761361 : Int) * 2169884789783 * 2169884789783 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) = N3.frac (849050187371184761361) (4708400000931614101187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P00LogY ^ 2) = (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) := pow_two q11EdgeS005G019082P00LogY
  have hBridge10 : (q11EdgeS005G019082P00LogY ^ 2) = N3.frac (849050187371184761361) (4708400000931614101187089) := hBridge9.trans hBridge8
  have hInt11 : (2314018121043438079553566047114584488143668350079876830287714332301379393223393816656862650648187325947597219703670894394449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10895322923276695765736529460914667305168022449615221313830802661595127370386490457540842396284438655020270628642147514735368534518290628486712068961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (441231805961759282491353038835332585113207419723940937229352069990827664128050622681379735457037167262801 : Int) * (849050187371184761361 : Int) * (10895322923276695765736529460914667305168022449615221313830802661595127370386490457540842396284438655020270628642147514735368534518290628486712068961 : Int) = (374627947525957956249067799869436856863657266866712658391062218198485045136891309101339436333923328374273118392337230757432161 : Int) * 2314018121043438079553566047114584488143668350079876830287714332301379393223393816656862650648187325947597219703670894394449 * 4708400000931614101187089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P00LogP5 * (q11EdgeS005G019082P00LogY ^ 2)) = N3.frac (374627947525957956249067799869436856863657266866712658391062218198485045136891309101339436333923328374273118392337230757432161) (10895322923276695765736529460914667305168022449615221313830802661595127370386490457540842396284438655020270628642147514735368534518290628486712068961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10895322923276695765736529460914667305168022449615221313830802661595127370386490457540842396284438655020270628642147514735368534518290628486712068961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10895322923276695765736529460914667305168022449615221313830802661595127370386490457540842396284438655020270628642147514735368534518290628486712068961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (374627947525957956249067799869436856863657266866712658391062218198485045136891309101339436333923328374273118392337230757432161 : Int) * 10895322923276695765736529460914667305168022449615221313830802661595127370386490457540842396284438655020270628642147514735368534518290628486712068961 = (374627947525957956249067799869436856863657266866712658391062218198485045136891309101339436333923328374273118392337230757432161 : Int) * 10895322923276695765736529460914667305168022449615221313830802661595127370386490457540842396284438655020270628642147514735368534518290628486712068961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P00LogP5 * (q11EdgeS005G019082P00LogY ^ 2)) = q11EdgeS005G019082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P00LogY ^ 2) 5 q11EdgeS005G019082P00LogP5 q11EdgeS005G019082P00LogP6 q11EdgeS005G019082P00LogP5_exact hBridge19
def q11EdgeS005G019082P00LogPositive : QI := ⟨((-1845720569 : Rat) / 68719476736), ((-14765764551 : Rat) / 549755813888)⟩
theorem q11EdgeS005G019082P00LogPositive_exact : logPos q11EdgeS005G019082P00LogArgument q11EdgeS005G019082P00LogK = q11EdgeS005G019082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G019082P00LogArgument q11EdgeS005G019082P00LogK q11EdgeS005G019082P00LogDown q11EdgeS005G019082P00LogUp q11EdgeS005G019082P00LogY q11EdgeS005G019082P00LogH0 q11EdgeS005G019082P00LogP6 q11EdgeS005G019082P00LogPositive
    q11EdgeS005G019082P00LogDown_exact q11EdgeS005G019082P00LogUp_exact q11EdgeS005G019082P00LogY_exact q11EdgeS005G019082P00LogH0_exact q11EdgeS005G019082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P00LogDown = N3.frac (1070373162007) (1099511627776) := by simp only [q11EdgeS005G019082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082P00LogUp = N3.frac (133796645251) (137438953472) := by simp only [q11EdgeS005G019082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082P00LogY = N3.frac (-29138465769) (2169884789783) := by simp only [q11EdgeS005G019082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G019082P00LogH0 = N3.frac (127278647604394932749923100106923572832271269035614094720882087848517236520430555817624362729147912792226972992975109741746644) (127270996657389094375446132591302146847901759254393225665824288276575866627286659916127445785650302927117847083701899191694695) := by simp only [q11EdgeS005G019082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082P00LogP6 = N3.frac (374627947525957956249067799869436856863657266866712658391062218198485045136891309101339436333923328374273118392337230757432161) (10895322923276695765736529460914667305168022449615221313830802661595127370386490457540842396284438655020270628642147514735368534518290628486712068961) := by simp only [q11EdgeS005G019082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1070373162007 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G019082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2169884789783 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-29138465769 : Int) * 1 < (0 : Int) * 2169884789783 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G019082P00LogY) = N3.frac (29138465769) (2169884789783) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-29138465769) (2169884789783))
  have hInt18 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (127270996657389094375446132591302146847901759254393225665824288276575866627286659916127445785650302927117847083701899191694695 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (276163399827391630722501679094718003967295904954354919293106415974433415719600959263786415110032536844959379189286035133008300879591301185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-29138465769 : Int) * (127278647604394932749923100106923572832271269035614094720882087848517236520430555817624362729147912792226972992975109741746644 : Int) * (276163399827391630722501679094718003967295904954354919293106415974433415719600959263786415110032536844959379189286035133008300879591301185 : Int) = (-3708704516345275601890691289847952766872314751316430940918346326259270353757042419833491300283715875434102861834292712678903016464629236 : Int) * 2169884789783 * 127270996657389094375446132591302146847901759254393225665824288276575866627286659916127445785650302927117847083701899191694695 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogH0) = N3.frac (-3708704516345275601890691289847952766872314751316430940918346326259270353757042419833491300283715875434102861834292712678903016464629236) (276163399827391630722501679094718003967295904954354919293106415974433415719600959263786415110032536844959379189286035133008300879591301185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (276163399827391630722501679094718003967295904954354919293106415974433415719600959263786415110032536844959379189286035133008300879591301185 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (276163399827391630722501679094718003967295904954354919293106415974433415719600959263786415110032536844959379189286035133008300879591301185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-3708704516345275601890691289847952766872314751316430940918346326259270353757042419833491300283715875434102861834292712678903016464629236 : Int) * (276163399827391630722501679094718003967295904954354919293106415974433415719600959263786415110032536844959379189286035133008300879591301185 : Int) = (-7417409032690551203781382579695905533744629502632861881836692652518540707514084839666982600567431750868205723668585425357806032929258472 : Int) * 1 * 276163399827391630722501679094718003967295904954354919293106415974433415719600959263786415110032536844959379189286035133008300879591301185 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogH0)) = N3.frac (-7417409032690551203781382579695905533744629502632861881836692652518540707514084839666982600567431750868205723668585425357806032929258472) (276163399827391630722501679094718003967295904954354919293106415974433415719600959263786415110032536844959379189286035133008300879591301185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10895322923276695765736529460914667305168022449615221313830802661595127370386490457540842396284438655020270628642147514735368534518290628486712068961 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23641595490992154029178055443460809180375897502577149209798772303785499841548199425924146290198393151222819190634935518745231047398253839562388169166288484225463 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29138465769 : Int) * (374627947525957956249067799869436856863657266866712658391062218198485045136891309101339436333923328374273118392337230757432161 : Int) * (23641595490992154029178055443460809180375897502577149209798772303785499841548199425924146290198393151222819190634935518745231047398253839562388169166288484225463 : Int) = (10916083625095854147096661724655728523028629970743804682086957060525765335379727329322977317665779757304303680532002710329690965638196809 : Int) * 2169884789783 * 10895322923276695765736529460914667305168022449615221313830802661595127370386490457540842396284438655020270628642147514735368534518290628486712068961 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G019082P00LogY) * q11EdgeS005G019082P00LogP6) = N3.frac (10916083625095854147096661724655728523028629970743804682086957060525765335379727329322977317665779757304303680532002710329690965638196809) (23641595490992154029178055443460809180375897502577149209798772303785499841548199425924146290198393151222819190634935518745231047398253839562388169166288484225463) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2169884789783 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-29138465769 : Int) * (-29138465769 : Int) * (4708400000931614101187089 : Int) = (849050187371184761361 : Int) * 2169884789783 * 2169884789783 := by decide +kernel
  have hBridge37 : (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) = N3.frac (849050187371184761361) (4708400000931614101187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G019082P00LogY ^ 2) = (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogY) := pow_two q11EdgeS005G019082P00LogY
  have hBridge39 : (q11EdgeS005G019082P00LogY ^ 2) = N3.frac (849050187371184761361) (4708400000931614101187089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4708400000931614101187089 - (849050187371184761361 : Int) * 1) * (4708400000931614101187089 : Int) = (4707550950744242916425728 : Int) * 1 * 4708400000931614101187089 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G019082P00LogY ^ 2)) = N3.frac (4707550950744242916425728) (4708400000931614101187089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (23641595490992154029178055443460809180375897502577149209798772303785499841548199425924146290198393151222819190634935518745231047398253839562388169166288484225463 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4708400000931614101187089 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (23637332280330908387769896392792009094307744883762530659754788000538054376117988080474703355175998460427797585859411720498934990774014115802193246345914562379776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4707550950744242916425728 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (10916083625095854147096661724655728523028629970743804682086957060525765335379727329322977317665779757304303680532002710329690965638196809 : Int) * 4708400000931614101187089 * (23637332280330908387769896392792009094307744883762530659754788000538054376117988080474703355175998460427797585859411720498934990774014115802193246345914562379776 : Int) = (10916083625095854147096661724655728523028629970743804682086957060525765335379727329322977317665779757304303680532002710329690965638196809 : Int) * 23641595490992154029178055443460809180375897502577149209798772303785499841548199425924146290198393151222819190634935518745231047398253839562388169166288484225463 * (4707550950744242916425728 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G019082P00LogY) * q11EdgeS005G019082P00LogP6) / ((1 : Rat) - (q11EdgeS005G019082P00LogY ^ 2))) = N3.frac (10916083625095854147096661724655728523028629970743804682086957060525765335379727329322977317665779757304303680532002710329690965638196809) (23637332280330908387769896392792009094307744883762530659754788000538054376117988080474703355175998460427797585859411720498934990774014115802193246345914562379776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (23637332280330908387769896392792009094307744883762530659754788000538054376117988080474703355175998460427797585859411720498934990774014115802193246345914562379776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (11818666140165454193884948196396004547153872441881265329877394000269027188058994040237351677587999230213898792929705860249467495387007057901096623172957281189888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (10916083625095854147096661724655728523028629970743804682086957060525765335379727329322977317665779757304303680532002710329690965638196809 : Int) * (11818666140165454193884948196396004547153872441881265329877394000269027188058994040237351677587999230213898792929705860249467495387007057901096623172957281189888 : Int) = (10916083625095854147096661724655728523028629970743804682086957060525765335379727329322977317665779757304303680532002710329690965638196809 : Int) * 1 * 23637332280330908387769896392792009094307744883762530659754788000538054376117988080474703355175998460427797585859411720498934990774014115802193246345914562379776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G019082P00LogY) * q11EdgeS005G019082P00LogP6) / ((1 : Rat) - (q11EdgeS005G019082P00LogY ^ 2)))) = N3.frac (10916083625095854147096661724655728523028629970743804682086957060525765335379727329322977317665779757304303680532002710329690965638196809) (11818666140165454193884948196396004547153872441881265329877394000269027188058994040237351677587999230213898792929705860249467495387007057901096623172957281189888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G019082P00LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G019082P00LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G019082P00LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G019082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((133796645251 : Int) * 1099511627776 - (1070373162007 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G019082P00LogUp - q11EdgeS005G019082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1070373162007 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1070373162007 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1070373162007 : Int) = (1 : Int) * 1099511627776 * (1070373162007 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082P00LogUp - q11EdgeS005G019082P00LogDown) / q11EdgeS005G019082P00LogDown) = N3.frac (1) (1070373162007) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (276163399827391630722501679094718003967295904954354919293106415974433415719600959263786415110032536844959379189286035133008300879591301185 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (11818666140165454193884948196396004547153872441881265329877394000269027188058994040237351677587999230213898792929705860249467495387007057901096623172957281189888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-7417409032690551203781382579695905533744629502632861881836692652518540707514084839666982600567431750868205723668585425357806032929258472 : Int) * 11818666140165454193884948196396004547153872441881265329877394000269027188058994040237351677587999230213898792929705860249467495387007057901096623172957281189888 - (10916083625095854147096661724655728523028629970743804682086957060525765335379727329322977317665779757304303680532002710329690965638196809 : Int) * 276163399827391630722501679094718003967295904954354919293106415974433415719600959263786415110032536844959379189286035133008300879591301185) * (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 : Int) = (-17458915471950669753099022895389260365476945937945243257322893911889364308761688380213979184797639779027662268113970291988607537263046982116838029856055952208303 : Int) * 276163399827391630722501679094718003967295904954354919293106415974433415719600959263786415110032536844959379189286035133008300879591301185 * 11818666140165454193884948196396004547153872441881265329877394000269027188058994040237351677587999230213898792929705860249467495387007057901096623172957281189888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P00LogY) * q11EdgeS005G019082P00LogP6) / ((1 : Rat) - (q11EdgeS005G019082P00LogY ^ 2))))) = N3.frac (-17458915471950669753099022895389260365476945937945243257322893911889364308761688380213979184797639779027662268113970291988607537263046982116838029856055952208303) (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G019082P00LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-17458915471950669753099022895389260365476945937945243257322893911889364308761688380213979184797639779027662268113970291988607537263046982116838029856055952208303 : Int) * 1 + (0 : Int) * 650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840) * (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 : Int) = (-17458915471950669753099022895389260365476945937945243257322893911889364308761688380213979184797639779027662268113970291988607537263046982116838029856055952208303 : Int) * 650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P00LogY) * q11EdgeS005G019082P00LogP6) / ((1 : Rat) - (q11EdgeS005G019082P00LogY ^ 2))))) + ((q11EdgeS005G019082P00LogK : Rat) * L2.lo)) = N3.frac (-17458915471950669753099022895389260365476945937945243257322893911889364308761688380213979184797639779027662268113970291988607537263046982116838029856055952208303) (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (276163399827391630722501679094718003967295904954354919293106415974433415719600959263786415110032536844959379189286035133008300879591301185 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (11818666140165454193884948196396004547153872441881265329877394000269027188058994040237351677587999230213898792929705860249467495387007057901096623172957281189888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-7417409032690551203781382579695905533744629502632861881836692652518540707514084839666982600567431750868205723668585425357806032929258472 : Int) * 11818666140165454193884948196396004547153872441881265329877394000269027188058994040237351677587999230213898792929705860249467495387007057901096623172957281189888 + (10916083625095854147096661724655728523028629970743804682086957060525765335379727329322977317665779757304303680532002710329690965638196809 : Int) * 276163399827391630722501679094718003967295904954354919293106415974433415719600959263786415110032536844959379189286035133008300879591301185) * (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 : Int) = (-17458915471950669753097822126190499821520765305155531127185360762592582490246658814937321350610748009021436740609027056215304063858188461818701763849835750559313 : Int) * 276163399827391630722501679094718003967295904954354919293106415974433415719600959263786415110032536844959379189286035133008300879591301185 * 11818666140165454193884948196396004547153872441881265329877394000269027188058994040237351677587999230213898792929705860249467495387007057901096623172957281189888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P00LogY) * q11EdgeS005G019082P00LogP6) / ((1 : Rat) - (q11EdgeS005G019082P00LogY ^ 2))))) = N3.frac (-17458915471950669753097822126190499821520765305155531127185360762592582490246658814937321350610748009021436740609027056215304063858188461818701763849835750559313) (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1070373162007 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-17458915471950669753097822126190499821520765305155531127185360762592582490246658814937321350610748009021436740609027056215304063858188461818701763849835750559313 : Int) * 1070373162007 + (1 : Int) * 650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840) * (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 : Int) = (-17458915471343380014545082747534625997256112139903980834534517242008589404879381506702949036392154273327781707139579091509283448441470298683022955562777295130193 : Int) * 650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 * 1070373162007 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P00LogY) * q11EdgeS005G019082P00LogP6) / ((1 : Rat) - (q11EdgeS005G019082P00LogY ^ 2))))) + ((q11EdgeS005G019082P00LogUp - q11EdgeS005G019082P00LogDown) / q11EdgeS005G019082P00LogDown)) = N3.frac (-17458915471343380014545082747534625997256112139903980834534517242008589404879381506702949036392154273327781707139579091509283448441470298683022955562777295130193) (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G019082P00LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-17458915471343380014545082747534625997256112139903980834534517242008589404879381506702949036392154273327781707139579091509283448441470298683022955562777295130193 : Int) * 1 + (0 : Int) * 650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840) * (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 : Int) = (-17458915471343380014545082747534625997256112139903980834534517242008589404879381506702949036392154273327781707139579091509283448441470298683022955562777295130193 : Int) * 650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P00LogY) * q11EdgeS005G019082P00LogP6) / ((1 : Rat) - (q11EdgeS005G019082P00LogY ^ 2))))) + ((q11EdgeS005G019082P00LogUp - q11EdgeS005G019082P00LogDown) / q11EdgeS005G019082P00LogDown)) + ((q11EdgeS005G019082P00LogK : Rat) * L2.hi)) = N3.frac (-17458915471343380014545082747534625997256112139903980834534517242008589404879381506702949036392154273327781707139579091509283448441470298683022955562777295130193) (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 : Nat) := by decide +kernel
  have hInt114 : (-29531529104 : Int) * 650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 ≤ (-17458915471950669753099022895389260365476945937945243257322893911889364308761688380213979184797639779027662268113970291988607537263046982116838029856055952208303 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-17458915471950669753099022895389260365476945937945243257322893911889364308761688380213979184797639779027662268113970291988607537263046982116838029856055952208303 : Int) * 1099511627776 < ((-29531529104 : Int)+1) * 650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P00LogY) * q11EdgeS005G019082P00LogP6) / ((1 : Rat) - (q11EdgeS005G019082P00LogY ^ 2))))) + ((q11EdgeS005G019082P00LogK : Rat) * L2.lo))) = N3.frac (-29531529104) 1099511627776 := root129_rdn_cert (-29531529104 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 : Nat) := by decide +kernel
  have hInt118 : ((-29531529102 : Int)-1) * 650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 < (-17458915471343380014545082747534625997256112139903980834534517242008589404879381506702949036392154273327781707139579091509283448441470298683022955562777295130193 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-17458915471343380014545082747534625997256112139903980834534517242008589404879381506702949036392154273327781707139579091509283448441470298683022955562777295130193 : Int) * 1099511627776 ≤ (-29531529102 : Int) * 650026637709099980663672150801780250093462984303469593143256670014796495343244672213054342267339957661764433611133822313720712246285388184560314274512650465443840 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P00LogY) * q11EdgeS005G019082P00LogP6) / ((1 : Rat) - (q11EdgeS005G019082P00LogY ^ 2))))) + ((q11EdgeS005G019082P00LogUp - q11EdgeS005G019082P00LogDown) / q11EdgeS005G019082P00LogDown)) + ((q11EdgeS005G019082P00LogK : Rat) * L2.hi))) = N3.frac (-29531529102) 1099511627776 := root129_rup_cert (-29531529102 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G019082P00LogPositive.lo = N3.frac (-1845720569) (68719476736) := by simp only [q11EdgeS005G019082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G019082P00LogPositive.hi = N3.frac (-14765764551) (549755813888) := by simp only [q11EdgeS005G019082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-29531529104 : Int) * 68719476736 = (-1845720569 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P00LogY) * q11EdgeS005G019082P00LogP6) / ((1 : Rat) - (q11EdgeS005G019082P00LogY ^ 2))))) + ((q11EdgeS005G019082P00LogK : Rat) * L2.lo))) = q11EdgeS005G019082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-29531529102 : Int) * 549755813888 = (-14765764551 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G019082P00LogY * q11EdgeS005G019082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P00LogY) * q11EdgeS005G019082P00LogP6) / ((1 : Rat) - (q11EdgeS005G019082P00LogY ^ 2))))) + ((q11EdgeS005G019082P00LogUp - q11EdgeS005G019082P00LogDown) / q11EdgeS005G019082P00LogDown)) + ((q11EdgeS005G019082P00LogK : Rat) * L2.hi))) = q11EdgeS005G019082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G019082P00LogValue : QI := ⟨((-1845720569 : Rat) / 68719476736), ((-14765764551 : Rat) / 549755813888)⟩
theorem q11EdgeS005G019082P00LogValue_exact : logI q11EdgeS005G019082P00LogArgument = q11EdgeS005G019082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G019082P00LogArgument q11EdgeS005G019082P00LogK q11EdgeS005G019082P00LogPositive q11EdgeS005G019082P00LogValue q11EdgeS005G019082P00LogK_exact q11EdgeS005G019082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P00LogArgument = N3.frac (109917055334832209210242056953986916218641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 112909296235436908513360843341366025000000 < (109917055334832209210242056953986916218641 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G019082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P00LogPositive.lo = N3.frac (-1845720569) (68719476736) := by simp only [q11EdgeS005G019082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G019082P00LogPositive.hi = N3.frac (-14765764551) (549755813888) := by simp only [q11EdgeS005G019082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G019082P00LogValue.lo = N3.frac (-1845720569) (68719476736) := by simp only [q11EdgeS005G019082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G019082P00LogValue.hi = N3.frac (-14765764551) (549755813888) := by simp only [q11EdgeS005G019082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1845720569 : Int) * 68719476736 = (-1845720569 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082P00LogPositive.lo = q11EdgeS005G019082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-14765764551 : Int) * 549755813888 = (-14765764551 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G019082P00LogPositive.hi = q11EdgeS005G019082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G019082P00AtanMagnitude : Rat := ((21753085616687779293 : Rat) / 108350401081250000000)
def q11EdgeS005G019082P00AtanReduced : Rat := ((21753085616687779293 : Rat) / 108350401081250000000)
def q11EdgeS005G019082P00AtanRatio : Rat := ((-1255179918499934284 : Rat) / 26773805290687516429)
def q11EdgeS005G019082P00AtanDown : Rat := ((-12886521923 : Rat) / 274877906944)
def q11EdgeS005G019082P00AtanUp : Rat := ((-51546087691 : Rat) / 1099511627776)
def q11EdgeS005G019082P00AtanIndex : Nat := 1
theorem q11EdgeS005G019082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G019082P00AtanArgument = q11EdgeS005G019082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G019082P00AtanArgument = N3.frac (21753085616687779293) (108350401081250000000) := by simp only [q11EdgeS005G019082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 108350401081250000000 ≤ (21753085616687779293 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G019082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082P00AtanMagnitude = N3.frac (21753085616687779293) (108350401081250000000) := by simp only [q11EdgeS005G019082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (21753085616687779293 : Int) * 108350401081250000000 = (21753085616687779293 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082P00AtanArgument = q11EdgeS005G019082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G019082P00AtanMagnitude = q11EdgeS005G019082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G019082P00AtanMagnitude = N3.frac (21753085616687779293) (108350401081250000000) := by simp only [q11EdgeS005G019082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (21753085616687779293 : Int) * 1 ≤ (1 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082P00AtanReduced = N3.frac (21753085616687779293) (108350401081250000000) := by simp only [q11EdgeS005G019082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (21753085616687779293 : Int) * 108350401081250000000 = (21753085616687779293 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082P00AtanMagnitude = q11EdgeS005G019082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082P00AtanIndex_exact : atIdx q11EdgeS005G019082P00AtanReduced = q11EdgeS005G019082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G019082P00AtanReduced = N3.frac (21753085616687779293) (108350401081250000000) := by simp only [q11EdgeS005G019082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 108350401081250000000 ≤ (21753085616687779293 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (21753085616687779293 : Int) * 8 < (3 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G019082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G019082P00AtanIndex]
theorem q11EdgeS005G019082P00AtanRatio_exact : (q11EdgeS005G019082P00AtanReduced - (q11EdgeS005G019082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G019082P00AtanReduced * ((q11EdgeS005G019082P00AtanIndex : Rat) / 4)) = q11EdgeS005G019082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G019082P00AtanReduced = N3.frac (21753085616687779293) (108350401081250000000) := by simp only [q11EdgeS005G019082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G019082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G019082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G019082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G019082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((21753085616687779293 : Int) * 4 - (1 : Int) * 108350401081250000000) * (108350401081250000000 : Int) = (-5334514653624720707 : Int) * 108350401081250000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G019082P00AtanReduced - ((q11EdgeS005G019082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5334514653624720707) (108350401081250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (433401604325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21753085616687779293 : Int) * (1 : Int) * (433401604325000000000 : Int) = (21753085616687779293 : Int) * 108350401081250000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P00AtanReduced * ((q11EdgeS005G019082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (21753085616687779293) (433401604325000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (433401604325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (433401604325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 433401604325000000000 + (21753085616687779293 : Int) * 1) * (433401604325000000000 : Int) = (455154689941687779293 : Int) * 1 * 433401604325000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G019082P00AtanReduced * ((q11EdgeS005G019082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (455154689941687779293) (433401604325000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (433401604325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26773805290687516429 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (455154689941687779293 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-5334514653624720707 : Int) * 433401604325000000000 * (26773805290687516429 : Int) = (-1255179918499934284 : Int) * 108350401081250000000 * (455154689941687779293 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G019082P00AtanReduced - ((q11EdgeS005G019082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082P00AtanReduced * ((q11EdgeS005G019082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1255179918499934284) (26773805290687516429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G019082P00AtanRatio = N3.frac (-1255179918499934284) (26773805290687516429) := by simp only [q11EdgeS005G019082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (26773805290687516429 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (26773805290687516429 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1255179918499934284 : Int) * 26773805290687516429 = (-1255179918499934284 : Int) * 26773805290687516429 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G019082P00AtanReduced - ((q11EdgeS005G019082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082P00AtanReduced * ((q11EdgeS005G019082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G019082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G019082P00AtanDown_exact : rdn q11EdgeS005G019082P00AtanRatio = q11EdgeS005G019082P00AtanDown := by
  have hBridge1 : q11EdgeS005G019082P00AtanRatio = N3.frac (-1255179918499934284) (26773805290687516429) := by simp only [q11EdgeS005G019082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (26773805290687516429 : Nat) := by decide +kernel
  have hInt3 : (-51546087692 : Int) * 26773805290687516429 ≤ (-1255179918499934284 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1255179918499934284 : Int) * 1099511627776 < ((-51546087692 : Int)+1) * 26773805290687516429 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G019082P00AtanRatio) = N3.frac (-51546087692) 1099511627776 := root129_rdn_cert (-51546087692 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082P00AtanDown = N3.frac (-12886521923) (274877906944) := by simp only [q11EdgeS005G019082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-51546087692 : Int) * 274877906944 = (-12886521923 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G019082P00AtanRatio) = q11EdgeS005G019082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G019082P00AtanUp_exact : rup q11EdgeS005G019082P00AtanRatio = q11EdgeS005G019082P00AtanUp := by
  have hBridge1 : q11EdgeS005G019082P00AtanRatio = N3.frac (-1255179918499934284) (26773805290687516429) := by simp only [q11EdgeS005G019082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (26773805290687516429 : Nat) := by decide +kernel
  have hInt3 : ((-51546087691 : Int)-1) * 26773805290687516429 < (-1255179918499934284 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1255179918499934284 : Int) * 1099511627776 ≤ (-51546087691 : Int) * 26773805290687516429 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G019082P00AtanRatio) = N3.frac (-51546087691) 1099511627776 := root129_rup_cert (-51546087691 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082P00AtanUp = N3.frac (-51546087691) (1099511627776) := by simp only [q11EdgeS005G019082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-51546087691 : Int) * 1099511627776 = (-51546087691 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G019082P00AtanRatio) = q11EdgeS005G019082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G019082P00AtanH0 : Rat := ((775159442930709912550134859866141424183975720179097136181211065754912969388116061951728352208178233745083913382597063 : Rat) / (315 * 2 ^ 380))
def q11EdgeS005G019082P00AtanH1 : Rat := ((3417714661743582328463556739105907136030526338140305263715352582147745377874911967871808465713 : Rat) / (315 * 2 ^ 304))
def q11EdgeS005G019082P00AtanH2 : Rat := ((27133036832675397931262158852712081314936185413522254355827706205398423 : Rat) / (315 * 2 ^ 228))
def q11EdgeS005G019082P00AtanH3 : Rat := ((51293243610578046087485059906129714067410552109 : Rat) / (63 * 2 ^ 152))
def q11EdgeS005G019082P00AtanH4 : Rat := ((75421994450873629186285 : Rat) / (9 * 2 ^ 76))
def q11EdgeS005G019082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082P00AtanP1 : Rat := ((166062447271959617929 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G019082P00AtanP2 : Rat := ((27576736393952368350911658310087658249041 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G019082P00AtanP3 : Rat := ((4579460333353444983225779982739647706178721207234515490656089 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G019082P00AtanP4 : Rat := ((760476390141537072374160850371368600054866267856584017347064238330044933977419681 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G019082P00AtanP5 : Rat := ((126286570439449191086586814819936334263062568929770825625210698808073953802302172218720493758045060649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G019082P00AtanP6 : Rat := ((20971456944757645450285542984050754567053072308871242476094493705211928323342141128506639959719172411316512167067672775921 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G019082P00AtanH6_exact : hsum (-q11EdgeS005G019082P00AtanDown ^ 2) 6 0 = q11EdgeS005G019082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G019082P00AtanDown = N3.frac (-12886521923) (274877906944) := by simp only [q11EdgeS005G019082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12886521923 : Int) * (-12886521923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (166062447271959617929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P00AtanDown ^ 2) = (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) := pow_two q11EdgeS005G019082P00AtanDown
  have hBridge8 : (q11EdgeS005G019082P00AtanDown ^ 2) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P00AtanDown ^ 2)) = N3.frac (-166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G019082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G019082P00AtanH5_exact : hsum (-q11EdgeS005G019082P00AtanDown ^ 2) 5 1 = q11EdgeS005G019082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G019082P00AtanDown = N3.frac (-12886521923) (274877906944) := by simp only [q11EdgeS005G019082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12886521923 : Int) * (-12886521923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (166062447271959617929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P00AtanDown ^ 2) = (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) := pow_two q11EdgeS005G019082P00AtanDown
  have hBridge8 : (q11EdgeS005G019082P00AtanDown ^ 2) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P00AtanDown ^ 2)) = N3.frac (-166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-166062447271959617929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P00AtanDown ^ 2)) * q11EdgeS005G019082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082P00AtanDown ^ 2)) * q11EdgeS005G019082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082P00AtanDown ^ 2)) * q11EdgeS005G019082P00AtanH6)) = q11EdgeS005G019082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P00AtanDown ^ 2) 5 0 q11EdgeS005G019082P00AtanH6 q11EdgeS005G019082P00AtanH5 q11EdgeS005G019082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c14d72d8600d3848 : q11EdgeS005G019082P00AtanH4 = N3.frac (75421994450873629186285) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G019082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P00AtanH4_exact : hsum (-q11EdgeS005G019082P00AtanDown ^ 2) 4 2 = q11EdgeS005G019082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G019082P00AtanDown = N3.frac (-12886521923) (274877906944) := by simp only [q11EdgeS005G019082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12886521923 : Int) * (-12886521923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (166062447271959617929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P00AtanDown ^ 2) = (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) := pow_two q11EdgeS005G019082P00AtanDown
  have hBridge8 : (q11EdgeS005G019082P00AtanDown ^ 2) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P00AtanDown ^ 2)) = N3.frac (-166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P00AtanH4 = N3.frac (75421994450873629186285) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c14d72d8600d3848
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-166062447271959617929 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-15096586115632692539 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P00AtanDown ^ 2)) * q11EdgeS005G019082P00AtanH5) = N3.frac (-15096586115632692539) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-15096586115632692539 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75421994450873629186285 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082P00AtanDown ^ 2)) * q11EdgeS005G019082P00AtanH5)) = N3.frac (75421994450873629186285) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75421994450873629186285 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75421994450873629186285 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082P00AtanDown ^ 2)) * q11EdgeS005G019082P00AtanH5)) = q11EdgeS005G019082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P00AtanDown ^ 2) 4 1 q11EdgeS005G019082P00AtanH5 q11EdgeS005G019082P00AtanH4 q11EdgeS005G019082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9078e05e39ebe326 : q11EdgeS005G019082P00AtanH3 = N3.frac (51293243610578046087485059906129714067410552109) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G019082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P00AtanH3_exact : hsum (-q11EdgeS005G019082P00AtanDown ^ 2) 3 3 = q11EdgeS005G019082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G019082P00AtanDown = N3.frac (-12886521923) (274877906944) := by simp only [q11EdgeS005G019082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12886521923 : Int) * (-12886521923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (166062447271959617929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P00AtanDown ^ 2) = (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) := pow_two q11EdgeS005G019082P00AtanDown
  have hBridge8 : (q11EdgeS005G019082P00AtanDown ^ 2) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P00AtanDown ^ 2)) = N3.frac (-166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P00AtanH3 = N3.frac (51293243610578046087485059906129714067410552109) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9078e05e39ebe326
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P00AtanH4 = N3.frac (75421994450873629186285) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c14d72d8600d3848
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-166062447271959617929 : Int) * (75421994450873629186285 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-12524760976644232944747856293158691766903765 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P00AtanDown ^ 2)) * q11EdgeS005G019082P00AtanH4) = N3.frac (-12524760976644232944747856293158691766903765) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-12524760976644232944747856293158691766903765 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51293243610578046087485059906129714067410552109 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082P00AtanDown ^ 2)) * q11EdgeS005G019082P00AtanH4)) = N3.frac (51293243610578046087485059906129714067410552109) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51293243610578046087485059906129714067410552109 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51293243610578046087485059906129714067410552109 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082P00AtanDown ^ 2)) * q11EdgeS005G019082P00AtanH4)) = q11EdgeS005G019082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P00AtanDown ^ 2) 3 2 q11EdgeS005G019082P00AtanH4 q11EdgeS005G019082P00AtanH3 q11EdgeS005G019082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_655acb3455cdf1d0 : q11EdgeS005G019082P00AtanH2 = N3.frac (27133036832675397931262158852712081314936185413522254355827706205398423) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G019082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P00AtanH2_exact : hsum (-q11EdgeS005G019082P00AtanDown ^ 2) 2 4 = q11EdgeS005G019082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G019082P00AtanDown = N3.frac (-12886521923) (274877906944) := by simp only [q11EdgeS005G019082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12886521923 : Int) * (-12886521923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (166062447271959617929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P00AtanDown ^ 2) = (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) := pow_two q11EdgeS005G019082P00AtanDown
  have hBridge8 : (q11EdgeS005G019082P00AtanDown ^ 2) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P00AtanDown ^ 2)) = N3.frac (-166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P00AtanH2 = N3.frac (27133036832675397931262158852712081314936185413522254355827706205398423) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_655acb3455cdf1d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P00AtanH3 = N3.frac (51293243610578046087485059906129714067410552109) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9078e05e39ebe326
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-166062447271959617929 : Int) * (51293243610578046087485059906129714067410552109 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-8517881562489396352438471000741280818011232879728541024946585162261 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P00AtanDown ^ 2)) * q11EdgeS005G019082P00AtanH3) = N3.frac (-8517881562489396352438471000741280818011232879728541024946585162261) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-8517881562489396352438471000741280818011232879728541024946585162261 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27133036832675397931262158852712081314936185413522254355827706205398423 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082P00AtanDown ^ 2)) * q11EdgeS005G019082P00AtanH3)) = N3.frac (27133036832675397931262158852712081314936185413522254355827706205398423) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27133036832675397931262158852712081314936185413522254355827706205398423 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27133036832675397931262158852712081314936185413522254355827706205398423 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082P00AtanDown ^ 2)) * q11EdgeS005G019082P00AtanH3)) = q11EdgeS005G019082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P00AtanDown ^ 2) 2 3 q11EdgeS005G019082P00AtanH3 q11EdgeS005G019082P00AtanH2 q11EdgeS005G019082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c1baba9fbcf0bd7b : q11EdgeS005G019082P00AtanH1 = N3.frac (3417714661743582328463556739105907136030526338140305263715352582147745377874911967871808465713) (((315 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G019082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P00AtanH1_exact : hsum (-q11EdgeS005G019082P00AtanDown ^ 2) 1 5 = q11EdgeS005G019082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G019082P00AtanDown = N3.frac (-12886521923) (274877906944) := by simp only [q11EdgeS005G019082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12886521923 : Int) * (-12886521923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (166062447271959617929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P00AtanDown ^ 2) = (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) := pow_two q11EdgeS005G019082P00AtanDown
  have hBridge8 : (q11EdgeS005G019082P00AtanDown ^ 2) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P00AtanDown ^ 2)) = N3.frac (-166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P00AtanH1 = N3.frac (3417714661743582328463556739105907136030526338140305263715352582147745377874911967871808465713) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c1baba9fbcf0bd7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P00AtanH2 = N3.frac (27133036832675397931262158852712081314936185413522254355827706205398423) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_655acb3455cdf1d0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-166062447271959617929 : Int) * (27133036832675397931262158852712081314936185413522254355827706205398423 : Int) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (-4505778498354296467432017421848174535940563218467637353363372767615205727493698516299125967 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P00AtanDown ^ 2)) * q11EdgeS005G019082P00AtanH2) = N3.frac (-4505778498354296467432017421848174535940563218467637353363372767615205727493698516299125967) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 304 : Nat) : Int) + (-4505778498354296467432017421848174535940563218467637353363372767615205727493698516299125967 : Int) * 3) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (3417714661743582328463556739105907136030526338140305263715352582147745377874911967871808465713 : Int) * 3 * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082P00AtanDown ^ 2)) * q11EdgeS005G019082P00AtanH2)) = N3.frac (3417714661743582328463556739105907136030526338140305263715352582147745377874911967871808465713) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3417714661743582328463556739105907136030526338140305263715352582147745377874911967871808465713 : Int) * ((315 * 2 ^ 304 : Nat) : Int) = (3417714661743582328463556739105907136030526338140305263715352582147745377874911967871808465713 : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082P00AtanDown ^ 2)) * q11EdgeS005G019082P00AtanH2)) = q11EdgeS005G019082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P00AtanDown ^ 2) 1 4 q11EdgeS005G019082P00AtanH2 q11EdgeS005G019082P00AtanH1 q11EdgeS005G019082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8e2c249efe9d93c7 : q11EdgeS005G019082P00AtanH0 = N3.frac (775159442930709912550134859866141424183975720179097136181211065754912969388116061951728352208178233745083913382597063) (((315 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G019082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P00AtanH0_exact : hsum (-q11EdgeS005G019082P00AtanDown ^ 2) 0 6 = q11EdgeS005G019082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G019082P00AtanDown = N3.frac (-12886521923) (274877906944) := by simp only [q11EdgeS005G019082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12886521923 : Int) * (-12886521923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (166062447271959617929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P00AtanDown ^ 2) = (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) := pow_two q11EdgeS005G019082P00AtanDown
  have hBridge8 : (q11EdgeS005G019082P00AtanDown ^ 2) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P00AtanDown ^ 2)) = N3.frac (-166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P00AtanH0 = N3.frac (775159442930709912550134859866141424183975720179097136181211065754912969388116061951728352208178233745083913382597063) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8e2c249efe9d93c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P00AtanH1 = N3.frac (3417714661743582328463556739105907136030526338140305263715352582147745377874911967871808465713) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c1baba9fbcf0bd7b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-166062447271959617929 : Int) * (3417714661743582328463556739105907136030526338140305263715352582147745377874911967871808465713 : Int) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (-567554060806396941608742105435972603531646708191345094020960641174677988235271960490014684868542933296575176568377 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P00AtanDown ^ 2)) * q11EdgeS005G019082P00AtanH1) = N3.frac (-567554060806396941608742105435972603531646708191345094020960641174677988235271960490014684868542933296575176568377) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 380 : Nat) : Int) + (-567554060806396941608742105435972603531646708191345094020960641174677988235271960490014684868542933296575176568377 : Int) * 1) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (775159442930709912550134859866141424183975720179097136181211065754912969388116061951728352208178233745083913382597063 : Int) * 1 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082P00AtanDown ^ 2)) * q11EdgeS005G019082P00AtanH1)) = N3.frac (775159442930709912550134859866141424183975720179097136181211065754912969388116061951728352208178233745083913382597063) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (775159442930709912550134859866141424183975720179097136181211065754912969388116061951728352208178233745083913382597063 : Int) * ((315 * 2 ^ 380 : Nat) : Int) = (775159442930709912550134859866141424183975720179097136181211065754912969388116061951728352208178233745083913382597063 : Int) * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082P00AtanDown ^ 2)) * q11EdgeS005G019082P00AtanH1)) = q11EdgeS005G019082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P00AtanDown ^ 2) 0 5 q11EdgeS005G019082P00AtanH1 q11EdgeS005G019082P00AtanH0 q11EdgeS005G019082P00AtanH1_exact hBridge33
theorem q11EdgeS005G019082P00AtanP0_exact : (q11EdgeS005G019082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G019082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G019082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b915c49bf78f88d7 : q11EdgeS005G019082P00AtanP1 = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G019082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P00AtanP1_exact : (q11EdgeS005G019082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G019082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G019082P00AtanP1 = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b915c49bf78f88d7
  have hBridge2 : q11EdgeS005G019082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P00AtanDown = N3.frac (-12886521923) (274877906944) := by simp only [q11EdgeS005G019082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12886521923 : Int) * (-12886521923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (166062447271959617929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P00AtanDown ^ 2) = (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) := pow_two q11EdgeS005G019082P00AtanDown
  have hBridge10 : (q11EdgeS005G019082P00AtanDown ^ 2) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (166062447271959617929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (166062447271959617929 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P00AtanP0 * (q11EdgeS005G019082P00AtanDown ^ 2)) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166062447271959617929 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (166062447271959617929 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P00AtanP0 * (q11EdgeS005G019082P00AtanDown ^ 2)) = q11EdgeS005G019082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P00AtanDown ^ 2) 0 q11EdgeS005G019082P00AtanP0 q11EdgeS005G019082P00AtanP1 q11EdgeS005G019082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a4937b212e42977c : q11EdgeS005G019082P00AtanP2 = N3.frac (27576736393952368350911658310087658249041) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G019082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P00AtanP2_exact : (q11EdgeS005G019082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G019082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G019082P00AtanP2 = N3.frac (27576736393952368350911658310087658249041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a4937b212e42977c
  have hBridge2 : q11EdgeS005G019082P00AtanP1 = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b915c49bf78f88d7
  have hBridge3 : q11EdgeS005G019082P00AtanDown = N3.frac (-12886521923) (274877906944) := by simp only [q11EdgeS005G019082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12886521923 : Int) * (-12886521923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (166062447271959617929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P00AtanDown ^ 2) = (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) := pow_two q11EdgeS005G019082P00AtanDown
  have hBridge10 : (q11EdgeS005G019082P00AtanDown ^ 2) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166062447271959617929 : Int) * (166062447271959617929 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (27576736393952368350911658310087658249041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P00AtanP1 * (q11EdgeS005G019082P00AtanDown ^ 2)) = N3.frac (27576736393952368350911658310087658249041) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27576736393952368350911658310087658249041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (27576736393952368350911658310087658249041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P00AtanP1 * (q11EdgeS005G019082P00AtanDown ^ 2)) = q11EdgeS005G019082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P00AtanDown ^ 2) 1 q11EdgeS005G019082P00AtanP1 q11EdgeS005G019082P00AtanP2 q11EdgeS005G019082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fc11576d349e5c93 : q11EdgeS005G019082P00AtanP3 = N3.frac (4579460333353444983225779982739647706178721207234515490656089) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G019082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P00AtanP3_exact : (q11EdgeS005G019082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G019082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G019082P00AtanP3 = N3.frac (4579460333353444983225779982739647706178721207234515490656089) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fc11576d349e5c93
  have hBridge2 : q11EdgeS005G019082P00AtanP2 = N3.frac (27576736393952368350911658310087658249041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a4937b212e42977c
  have hBridge3 : q11EdgeS005G019082P00AtanDown = N3.frac (-12886521923) (274877906944) := by simp only [q11EdgeS005G019082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12886521923 : Int) * (-12886521923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (166062447271959617929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P00AtanDown ^ 2) = (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) := pow_two q11EdgeS005G019082P00AtanDown
  have hBridge10 : (q11EdgeS005G019082P00AtanDown ^ 2) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27576736393952368350911658310087658249041 : Int) * (166062447271959617929 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (4579460333353444983225779982739647706178721207234515490656089 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P00AtanP2 * (q11EdgeS005G019082P00AtanDown ^ 2)) = N3.frac (4579460333353444983225779982739647706178721207234515490656089) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4579460333353444983225779982739647706178721207234515490656089 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (4579460333353444983225779982739647706178721207234515490656089 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P00AtanP2 * (q11EdgeS005G019082P00AtanDown ^ 2)) = q11EdgeS005G019082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P00AtanDown ^ 2) 2 q11EdgeS005G019082P00AtanP2 q11EdgeS005G019082P00AtanP3 q11EdgeS005G019082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_36194b38302a1738 : q11EdgeS005G019082P00AtanP4 = N3.frac (760476390141537072374160850371368600054866267856584017347064238330044933977419681) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G019082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P00AtanP4_exact : (q11EdgeS005G019082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G019082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G019082P00AtanP4 = N3.frac (760476390141537072374160850371368600054866267856584017347064238330044933977419681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_36194b38302a1738
  have hBridge2 : q11EdgeS005G019082P00AtanP3 = N3.frac (4579460333353444983225779982739647706178721207234515490656089) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fc11576d349e5c93
  have hBridge3 : q11EdgeS005G019082P00AtanDown = N3.frac (-12886521923) (274877906944) := by simp only [q11EdgeS005G019082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12886521923 : Int) * (-12886521923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (166062447271959617929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P00AtanDown ^ 2) = (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) := pow_two q11EdgeS005G019082P00AtanDown
  have hBridge10 : (q11EdgeS005G019082P00AtanDown ^ 2) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4579460333353444983225779982739647706178721207234515490656089 : Int) * (166062447271959617929 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (760476390141537072374160850371368600054866267856584017347064238330044933977419681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P00AtanP3 * (q11EdgeS005G019082P00AtanDown ^ 2)) = N3.frac (760476390141537072374160850371368600054866267856584017347064238330044933977419681) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (760476390141537072374160850371368600054866267856584017347064238330044933977419681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (760476390141537072374160850371368600054866267856584017347064238330044933977419681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P00AtanP3 * (q11EdgeS005G019082P00AtanDown ^ 2)) = q11EdgeS005G019082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P00AtanDown ^ 2) 3 q11EdgeS005G019082P00AtanP3 q11EdgeS005G019082P00AtanP4 q11EdgeS005G019082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a0b869511897ab75 : q11EdgeS005G019082P00AtanP5 = N3.frac (126286570439449191086586814819936334263062568929770825625210698808073953802302172218720493758045060649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G019082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P00AtanP5_exact : (q11EdgeS005G019082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G019082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G019082P00AtanP5 = N3.frac (126286570439449191086586814819936334263062568929770825625210698808073953802302172218720493758045060649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a0b869511897ab75
  have hBridge2 : q11EdgeS005G019082P00AtanP4 = N3.frac (760476390141537072374160850371368600054866267856584017347064238330044933977419681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_36194b38302a1738
  have hBridge3 : q11EdgeS005G019082P00AtanDown = N3.frac (-12886521923) (274877906944) := by simp only [q11EdgeS005G019082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12886521923 : Int) * (-12886521923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (166062447271959617929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P00AtanDown ^ 2) = (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) := pow_two q11EdgeS005G019082P00AtanDown
  have hBridge10 : (q11EdgeS005G019082P00AtanDown ^ 2) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (760476390141537072374160850371368600054866267856584017347064238330044933977419681 : Int) * (166062447271959617929 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (126286570439449191086586814819936334263062568929770825625210698808073953802302172218720493758045060649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P00AtanP4 * (q11EdgeS005G019082P00AtanDown ^ 2)) = N3.frac (126286570439449191086586814819936334263062568929770825625210698808073953802302172218720493758045060649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126286570439449191086586814819936334263062568929770825625210698808073953802302172218720493758045060649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (126286570439449191086586814819936334263062568929770825625210698808073953802302172218720493758045060649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P00AtanP4 * (q11EdgeS005G019082P00AtanDown ^ 2)) = q11EdgeS005G019082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P00AtanDown ^ 2) 4 q11EdgeS005G019082P00AtanP4 q11EdgeS005G019082P00AtanP5 q11EdgeS005G019082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2c93e84f67d7e1a8 : q11EdgeS005G019082P00AtanP6 = N3.frac (20971456944757645450285542984050754567053072308871242476094493705211928323342141128506639959719172411316512167067672775921) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G019082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P00AtanP6_exact : (q11EdgeS005G019082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G019082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G019082P00AtanP6 = N3.frac (20971456944757645450285542984050754567053072308871242476094493705211928323342141128506639959719172411316512167067672775921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2c93e84f67d7e1a8
  have hBridge2 : q11EdgeS005G019082P00AtanP5 = N3.frac (126286570439449191086586814819936334263062568929770825625210698808073953802302172218720493758045060649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a0b869511897ab75
  have hBridge3 : q11EdgeS005G019082P00AtanDown = N3.frac (-12886521923) (274877906944) := by simp only [q11EdgeS005G019082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12886521923 : Int) * (-12886521923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (166062447271959617929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P00AtanDown ^ 2) = (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanDown) := pow_two q11EdgeS005G019082P00AtanDown
  have hBridge10 : (q11EdgeS005G019082P00AtanDown ^ 2) = N3.frac (166062447271959617929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126286570439449191086586814819936334263062568929770825625210698808073953802302172218720493758045060649 : Int) * (166062447271959617929 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (20971456944757645450285542984050754567053072308871242476094493705211928323342141128506639959719172411316512167067672775921 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P00AtanP5 * (q11EdgeS005G019082P00AtanDown ^ 2)) = N3.frac (20971456944757645450285542984050754567053072308871242476094493705211928323342141128506639959719172411316512167067672775921) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20971456944757645450285542984050754567053072308871242476094493705211928323342141128506639959719172411316512167067672775921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (20971456944757645450285542984050754567053072308871242476094493705211928323342141128506639959719172411316512167067672775921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P00AtanP5 * (q11EdgeS005G019082P00AtanDown ^ 2)) = q11EdgeS005G019082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P00AtanDown ^ 2) 5 q11EdgeS005G019082P00AtanP5 q11EdgeS005G019082P00AtanP6 q11EdgeS005G019082P00AtanP5_exact hBridge19
def q11EdgeS005G019082P00AtanSeries : QI := ⟨((-9811824727742502068746944347287493433519943560542912941590244859963518952037429843943537183919380604411262701545861964485991796497853570781337571348577 : Rat) / (4095 * 2 ^ 494)), ((-9811824727552012005626593697614227899260165879604311127777584960677645062598655071681399225266577856015910608330657435659806936912336395943883442171807 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS005G019082P00AtanShifted : QI := ⟨((3957551969153539470025003589639111769175727535064796742157330725806111079213759477907141542332932947771801631595336032467412177769179558470095975588915659038862411631 : Rat) / (390529632568359375 * 2 ^ 494)), ((3957551969171706018137800597583931690591822129062228367792752794508374657315677194364812715467876284767934535919155677055557184897414982290058944412861302596629624977 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS005G019082P00AtanPositive : QI := ⟨((3957551969153539470025003589639111769175727535064796742157330725806111079213759477907141542332932947771801631595336032467412177769179558470095975588915659038862411631 : Rat) / (390529632568359375 * 2 ^ 494)), ((3957551969171706018137800597583931690591822129062228367792752794508374657315677194364812715467876284767934535919155677055557184897414982290058944412861302596629624977 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS005G019082P00AtanValue : QI := ⟨((217848514229 : Rat) / 1099511627776), ((217848514231 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_afad7d21790a76f5 : q11EdgeS005G019082P00AtanSeries.lo = N3.frac (-9811824727742502068746944347287493433519943560542912941590244859963518952037429843943537183919380604411262701545861964485991796497853570781337571348577) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G019082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af88eb4d1fde8d40 : q11EdgeS005G019082P00AtanSeries.hi = N3.frac (-9811824727552012005626593697614227899260165879604311127777584960677645062598655071681399225266577856015910608330657435659806936912336395943883442171807) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G019082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P00AtanSeries_exact : atser q11EdgeS005G019082P00AtanRatio = q11EdgeS005G019082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G019082P00AtanRatio q11EdgeS005G019082P00AtanDown q11EdgeS005G019082P00AtanUp q11EdgeS005G019082P00AtanH0 q11EdgeS005G019082P00AtanP6 q11EdgeS005G019082P00AtanSeries
    q11EdgeS005G019082P00AtanDown_exact q11EdgeS005G019082P00AtanUp_exact q11EdgeS005G019082P00AtanH0_exact q11EdgeS005G019082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P00AtanDown = N3.frac (-12886521923) (274877906944) := by simp only [q11EdgeS005G019082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082P00AtanUp = N3.frac (-51546087691) (1099511627776) := by simp only [q11EdgeS005G019082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082P00AtanH0 = N3.frac (775159442930709912550134859866141424183975720179097136181211065754912969388116061951728352208178233745083913382597063) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8e2c249efe9d93c7
  have hBridge7 : q11EdgeS005G019082P00AtanP6 = N3.frac (20971456944757645450285542984050754567053072308871242476094493705211928323342141128506639959719172411316512167067672775921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2c93e84f67d7e1a8
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-12886521923 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-12886521923 : Int) * (775159442930709912550134859866141424183975720179097136181211065754912969388116061951728352208178233745083913382597063 : Int) * (((315 * 2 ^ 418 : Nat) : Int) : Int) = (-9989109155147060658030725708271564308165245503387648731745692899540880524976985528009373578471354269047442243279470139024912149 : Int) * 274877906944 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanH0) = N3.frac (-9989109155147060658030725708271564308165245503387648731745692899540880524976985528009373578471354269047442243279470139024912149) (((315 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G019082P00AtanDown) = N3.frac (12886521923) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12886521923) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12886521923 : Int) * (20971456944757645450285542984050754567053072308871242476094493705211928323342141128506639959719172411316512167067672775921 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (270249139675869998016965856273928888073021789812773493552440496551799013699853134282260776091988952201847007332813803851496233016083 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G019082P00AtanDown) * q11EdgeS005G019082P00AtanP6) = N3.frac (270249139675869998016965856273928888073021789812773493552440496551799013699853134282260776091988952201847007332813803851496233016083) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (270249139675869998016965856273928888073021789812773493552440496551799013699853134282260776091988952201847007332813803851496233016083 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (270249139675869998016965856273928888073021789812773493552440496551799013699853134282260776091988952201847007332813803851496233016083 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G019082P00AtanDown) * q11EdgeS005G019082P00AtanP6) / (13 : Rat)) = N3.frac (270249139675869998016965856273928888073021789812773493552440496551799013699853134282260776091988952201847007332813803851496233016083) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-9989109155147060658030725708271564308165245503387648731745692899540880524976985528009373578471354269047442243279470139024912149 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (270249139675869998016965856273928888073021789812773493552440496551799013699853134282260776091988952201847007332813803851496233016083 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (-9811824727742502068746944347287493433519943560542912941590244859963518952037429843943537183919380604411262701545861964485991796497853570781337571348577 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanH0) - (((-q11EdgeS005G019082P00AtanDown) * q11EdgeS005G019082P00AtanP6) / (13 : Rat))) = N3.frac (-9811824727742502068746944347287493433519943560542912941590244859963518952037429843943537183919380604411262701545861964485991796497853570781337571348577) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-9989109155147060658030725708271564308165245503387648731745692899540880524976985528009373578471354269047442243279470139024912149 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (270249139675869998016965856273928888073021789812773493552440496551799013699853134282260776091988952201847007332813803851496233016083 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (-9811824727742501898489986351489394682831454107967713455586517277916218013999917016310158553011906006586973763592822077322377176825157144338710771216287 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanH0) + (((-q11EdgeS005G019082P00AtanDown) * q11EdgeS005G019082P00AtanP6) / (13 : Rat))) = N3.frac (-9811824727742501898489986351489394682831454107967713455586517277916218013999917016310158553011906006586973763592822077322377176825157144338710771216287) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-51546087691 : Int) * 274877906944 - (-12886521923 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G019082P00AtanUp - q11EdgeS005G019082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-9811824727742501898489986351489394682831454107967713455586517277916218013999917016310158553011906006586973763592822077322377176825157144338710771216287 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 494 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (-9811824727552012005626593697614227899260165879604311127777584960677645062598655071681399225266577856015910608330657435659806936912336395943883442171807 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanH0) + (((-q11EdgeS005G019082P00AtanDown) * q11EdgeS005G019082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G019082P00AtanUp - q11EdgeS005G019082P00AtanDown)) = N3.frac (-9811824727552012005626593697614227899260165879604311127777584960677645062598655071681399225266577856015910608330657435659806936912336395943883442171807) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G019082P00AtanSeries.lo = N3.frac (-9811824727742502068746944347287493433519943560542912941590244859963518952037429843943537183919380604411262701545861964485991796497853570781337571348577) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_afad7d21790a76f5
  have hBridge53 : q11EdgeS005G019082P00AtanSeries.hi = N3.frac (-9811824727552012005626593697614227899260165879604311127777584960677645062598655071681399225266577856015910608330657435659806936912336395943883442171807) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_af88eb4d1fde8d40
  have hInt54 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-9811824727742502068746944347287493433519943560542912941590244859963518952037429843943537183919380604411262701545861964485991796497853570781337571348577 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (-9811824727742502068746944347287493433519943560542912941590244859963518952037429843943537183919380604411262701545861964485991796497853570781337571348577 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanH0) - (((-q11EdgeS005G019082P00AtanDown) * q11EdgeS005G019082P00AtanP6) / (13 : Rat))) = q11EdgeS005G019082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-9811824727552012005626593697614227899260165879604311127777584960677645062598655071681399225266577856015910608330657435659806936912336395943883442171807 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (-9811824727552012005626593697614227899260165879604311127777584960677645062598655071681399225266577856015910608330657435659806936912336395943883442171807 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G019082P00AtanDown * q11EdgeS005G019082P00AtanH0) + (((-q11EdgeS005G019082P00AtanDown) * q11EdgeS005G019082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G019082P00AtanUp - q11EdgeS005G019082P00AtanDown)) = q11EdgeS005G019082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5a759a565d8be034 : q11EdgeS005G019082P00AtanShifted.lo = N3.frac (3957551969153539470025003589639111769175727535064796742157330725806111079213759477907141542332932947771801631595336032467412177769179558470095975588915659038862411631) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G019082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4868f2a912613ec6 : q11EdgeS005G019082P00AtanShifted.hi = N3.frac (3957551969171706018137800597583931690591822129062228367792752794508374657315677194364812715467876284767934535919155677055557184897414982290058944412861302596629624977) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G019082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P00AtanShifted_exact : atanS q11EdgeS005G019082P00AtanReduced = q11EdgeS005G019082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G019082P00AtanReduced q11EdgeS005G019082P00AtanRatio q11EdgeS005G019082P00AtanIndex q11EdgeS005G019082P00AtanSeries q11EdgeS005G019082P00AtanShifted
    q11EdgeS005G019082P00AtanIndex_exact q11EdgeS005G019082P00AtanRatio_exact q11EdgeS005G019082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082P00AtanSeries.lo = N3.frac (-9811824727742502068746944347287493433519943560542912941590244859963518952037429843943537183919380604411262701545861964485991796497853570781337571348577) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_afad7d21790a76f5
  have hBridge9 : q11EdgeS005G019082P00AtanSeries.hi = N3.frac (-9811824727552012005626593697614227899260165879604311127777584960677645062598655071681399225266577856015910608330657435659806936912336395943883442171807) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_af88eb4d1fde8d40
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (-9811824727742502068746944347287493433519943560542912941590244859963518952037429843943537183919380604411262701545861964485991796497853570781337571348577 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (3957551969153539470025003589639111769175727535064796742157330725806111079213759477907141542332932947771801631595336032467412177769179558470095975588915659038862411631 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G019082P00AtanSeries.lo) = N3.frac (3957551969153539470025003589639111769175727535064796742157330725806111079213759477907141542332932947771801631595336032467412177769179558470095975588915659038862411631) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (-9811824727552012005626593697614227899260165879604311127777584960677645062598655071681399225266577856015910608330657435659806936912336395943883442171807 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (3957551969171706018137800597583931690591822129062228367792752794508374657315677194364812715467876284767934535919155677055557184897414982290058944412861302596629624977 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G019082P00AtanSeries.hi) = N3.frac (3957551969171706018137800597583931690591822129062228367792752794508374657315677194364812715467876284767934535919155677055557184897414982290058944412861302596629624977) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G019082P00AtanShifted.lo = N3.frac (3957551969153539470025003589639111769175727535064796742157330725806111079213759477907141542332932947771801631595336032467412177769179558470095975588915659038862411631) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5a759a565d8be034
  have hBridge21 : q11EdgeS005G019082P00AtanShifted.hi = N3.frac (3957551969171706018137800597583931690591822129062228367792752794508374657315677194364812715467876284767934535919155677055557184897414982290058944412861302596629624977) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4868f2a912613ec6
  have hInt22 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (3957551969153539470025003589639111769175727535064796742157330725806111079213759477907141542332932947771801631595336032467412177769179558470095975588915659038862411631 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (3957551969153539470025003589639111769175727535064796742157330725806111079213759477907141542332932947771801631595336032467412177769179558470095975588915659038862411631 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G019082P00AtanSeries.lo) = q11EdgeS005G019082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (3957551969171706018137800597583931690591822129062228367792752794508374657315677194364812715467876284767934535919155677055557184897414982290058944412861302596629624977 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (3957551969171706018137800597583931690591822129062228367792752794508374657315677194364812715467876284767934535919155677055557184897414982290058944412861302596629624977 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G019082P00AtanSeries.hi) = q11EdgeS005G019082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G019082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_17d3f79822d68fb1 : q11EdgeS005G019082P00AtanPositive.lo = N3.frac (3957551969153539470025003589639111769175727535064796742157330725806111079213759477907141542332932947771801631595336032467412177769179558470095975588915659038862411631) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G019082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d44e620999b5c631 : q11EdgeS005G019082P00AtanPositive.hi = N3.frac (3957551969171706018137800597583931690591822129062228367792752794508374657315677194364812715467876284767934535919155677055557184897414982290058944412861302596629624977) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G019082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P00AtanPositive_exact : atanP q11EdgeS005G019082P00AtanMagnitude = q11EdgeS005G019082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G019082P00AtanMagnitude q11EdgeS005G019082P00AtanReduced q11EdgeS005G019082P00AtanShifted q11EdgeS005G019082P00AtanPositive
    q11EdgeS005G019082P00AtanReduced_exact q11EdgeS005G019082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P00AtanMagnitude = N3.frac (21753085616687779293) (108350401081250000000) := by simp only [q11EdgeS005G019082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (21753085616687779293 : Int) * 1 ≤ (1 : Int) * 108350401081250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P00AtanShifted.lo = N3.frac (3957551969153539470025003589639111769175727535064796742157330725806111079213759477907141542332932947771801631595336032467412177769179558470095975588915659038862411631) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5a759a565d8be034
  have hBridge10 : q11EdgeS005G019082P00AtanShifted.hi = N3.frac (3957551969171706018137800597583931690591822129062228367792752794508374657315677194364812715467876284767934535919155677055557184897414982290058944412861302596629624977) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4868f2a912613ec6
  have hBridge11 : q11EdgeS005G019082P00AtanPositive.lo = N3.frac (3957551969153539470025003589639111769175727535064796742157330725806111079213759477907141542332932947771801631595336032467412177769179558470095975588915659038862411631) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_17d3f79822d68fb1
  have hBridge12 : q11EdgeS005G019082P00AtanPositive.hi = N3.frac (3957551969171706018137800597583931690591822129062228367792752794508374657315677194364812715467876284767934535919155677055557184897414982290058944412861302596629624977) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d44e620999b5c631
  have hInt13 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt14 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt15 : (3957551969153539470025003589639111769175727535064796742157330725806111079213759477907141542332932947771801631595336032467412177769179558470095975588915659038862411631 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (3957551969153539470025003589639111769175727535064796742157330725806111079213759477907141542332932947771801631595336032467412177769179558470095975588915659038862411631 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G019082P00AtanShifted.lo = q11EdgeS005G019082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt19 : (3957551969171706018137800597583931690591822129062228367792752794508374657315677194364812715467876284767934535919155677055557184897414982290058944412861302596629624977 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (3957551969171706018137800597583931690591822129062228367792752794508374657315677194364812715467876284767934535919155677055557184897414982290058944412861302596629624977 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G019082P00AtanShifted.hi = q11EdgeS005G019082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G019082P00AtanValue_exact : atanI q11EdgeS005G019082P00AtanArgument = q11EdgeS005G019082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G019082P00AtanArgument q11EdgeS005G019082P00AtanMagnitude q11EdgeS005G019082P00AtanPositive q11EdgeS005G019082P00AtanValue
    q11EdgeS005G019082P00AtanMagnitude_exact q11EdgeS005G019082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P00AtanArgument = N3.frac (21753085616687779293) (108350401081250000000) := by simp only [q11EdgeS005G019082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (108350401081250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 108350401081250000000 ≤ (21753085616687779293 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G019082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P00AtanPositive.lo = N3.frac (3957551969153539470025003589639111769175727535064796742157330725806111079213759477907141542332932947771801631595336032467412177769179558470095975588915659038862411631) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_17d3f79822d68fb1
  have hBridge10 : q11EdgeS005G019082P00AtanPositive.hi = N3.frac (3957551969171706018137800597583931690591822129062228367792752794508374657315677194364812715467876284767934535919155677055557184897414982290058944412861302596629624977) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d44e620999b5c631
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (217848514229 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) ≤ (3957551969153539470025003589639111769175727535064796742157330725806111079213759477907141542332932947771801631595336032467412177769179558470095975588915659038862411631 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14673554678327657052636768870567600774984895750309217874618516972448938733338036900039882874849749835237727083735798613067111667222689673150019500595417855701765062656 rfl
  have hInt13 : (3957551969153539470025003589639111769175727535064796742157330725806111079213759477907141542332932947771801631595336032467412177769179558470095975588915659038862411631 : Int) * 1099511627776 < ((217848514229 : Int)+1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5300758311584824490343919654437111759453400178148683473456870136404025751766557184948638206470562073980228045861326575615481239662756464864446547404582144298234937343 rfl
  have hBridge14 : (rdn q11EdgeS005G019082P00AtanPositive.lo) = N3.frac (217848514229) 1099511627776 := root129_rdn_cert (217848514229 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((217848514231 : Int)-1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) < (3957551969171706018137800597583931690591822129062228367792752794508374657315677194364812715467876284767934535919155677055557184897414982290058944412861302596629624977 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14673572574987634571327436528965458291456485287516085610162260518233631097820298990804431159672849776337177985095779324277772775169971350793568367739934489845696561151 rfl
  have hInt17 : (3957551969171706018137800597583931690591822129062228367792752794508374657315677194364812715467876284767934535919155677055557184897414982290058944412861302596629624977 : Int) * 1099511627776 ≤ (217848514231 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5300740414924846971653251996039254242981810640941815737913126590619333387284295094184089921647462132880777144501345864404820131715474787220897680260065510154303438848 rfl
  have hBridge18 : (rup q11EdgeS005G019082P00AtanPositive.hi) = N3.frac (217848514231) 1099511627776 := root129_rup_cert (217848514231 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G019082P00AtanValue.lo = N3.frac (217848514229) (1099511627776) := by simp only [q11EdgeS005G019082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G019082P00AtanValue.hi = N3.frac (217848514231) (1099511627776) := by simp only [q11EdgeS005G019082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (217848514229 : Int) * 1099511627776 = (217848514229 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G019082P00AtanPositive.lo) = q11EdgeS005G019082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (217848514231 : Int) * 1099511627776 = (217848514231 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G019082P00AtanPositive.hi) = q11EdgeS005G019082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G019082P00 : EV := ⟨⟨((-5669287809 : Rat) / 1099511627776), ((-2834643903 : Rat) / 549755813888)⟩, ⟨((-1845720569 : Rat) / 137438953472), ((-14765764551 : Rat) / 1099511627776)⟩, ⟨((217848514229 : Rat) / 1099511627776), ((217848514231 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G019082P00AtU_exact : edge q11EdgeS005G019082P00U q11EdgeS005G019082Y = q11EdgeS005G019082P00 := by
  refine q11Edge082_exact q11EdgeS005G019082P00U q11EdgeS005G019082Y q11EdgeS005G019082P00LogArgument q11EdgeS005G019082P00AtanArgument q11EdgeS005G019082P00LogValue q11EdgeS005G019082P00AtanValue q11EdgeS005G019082P00
    q11EdgeS005G019082P00LogArgument_exact q11EdgeS005G019082P00AtanArgument_exact q11EdgeS005G019082P00LogValue_exact q11EdgeS005G019082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P00U = N3.frac (65259256850063337879) (336019785482100605000) := by simp only [q11EdgeS005G019082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (336019785482100605000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 336019785482100605000 ≤ (65259256850063337879 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G019082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (67203957096420121 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 67203957096420121 ≤ (65010240648750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G019082P00LogValue.lo = N3.frac (-1845720569) (68719476736) := by simp only [q11EdgeS005G019082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G019082P00LogValue.hi = N3.frac (-14765764551) (549755813888) := by simp only [q11EdgeS005G019082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1845720569 : Int) * (137438953472 : Int) = (-1845720569 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P00LogValue.lo) = N3.frac (-1845720569) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-14765764551 : Int) * (1099511627776 : Int) = (-14765764551 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P00LogValue.hi) = N3.frac (-14765764551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G019082P00AtanValue.lo = N3.frac (217848514229) (1099511627776) := by simp only [q11EdgeS005G019082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G019082P00AtanValue.hi = N3.frac (217848514231) (1099511627776) := by simp only [q11EdgeS005G019082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1845720569 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-139284674041 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P00LogValue.lo) - (1 : Rat)) = N3.frac (-139284674041) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (46182207662545846139418050560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (65259256850063337879 : Int) * (-139284674041 : Int) * (46182207662545846139418050560000 : Int) = (-9089614318518968426680963299039 : Int) * 336019785482100605000 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P00LogValue.lo) - (1 : Rat))) = N3.frac (-9089614318518968426680963299039) (46182207662545846139418050560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (65010240648750000 : Int) * (217848514229 : Int) * (4618220766254584613941805056 : Int) = (885149020937495535378984375 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G019082Y * q11EdgeS005G019082P00AtanValue.lo) = N3.frac (885149020937495535378984375) (4618220766254584613941805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (46182207662545846139418050560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (46182207662545846139418050560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-9089614318518968426680963299039 : Int) * 4618220766254584613941805056 + (885149020937495535378984375 : Int) * 46182207662545846139418050560000) * (46182207662545846139418050560000 : Int) = (-238124109144013072891119549039 : Int) * 46182207662545846139418050560000 * 4618220766254584613941805056 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P00AtanValue.lo)) = N3.frac (-238124109144013072891119549039) (46182207662545846139418050560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-14765764551 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1114277392327 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P00LogValue.hi) - (1 : Rat)) = N3.frac (-1114277392327) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (65259256850063337879 : Int) * (-1114277392327 : Int) * (369457661300366769115344404480000 : Int) = (-72716914548086488156597643054433 : Int) * 336019785482100605000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P00LogValue.hi) - (1 : Rat))) = N3.frac (-72716914548086488156597643054433) (369457661300366769115344404480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (65010240648750000 : Int) * (217848514231 : Int) * (4618220766254584613941805056 : Int) = (885149020945621815460078125 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G019082Y * q11EdgeS005G019082P00AtanValue.hi) = N3.frac (885149020945621815460078125) (4618220766254584613941805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (369457661300366769115344404480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-72716914548086488156597643054433 : Int) * 4618220766254584613941805056 + (885149020945621815460078125 : Int) * 369457661300366769115344404480000) * (369457661300366769115344404480000 : Int) = (-1904992872436742919791393054433 : Int) * 369457661300366769115344404480000 * 4618220766254584613941805056 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P00AtanValue.hi)) = N3.frac (-1904992872436742919791393054433) (369457661300366769115344404480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (46182207662545846139418050560000 : Nat) := by decide +kernel
  have hInt79 : (-5669287809 : Int) * 46182207662545846139418050560000 ≤ (-238124109144013072891119549039 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-238124109144013072891119549039 : Int) * 1099511627776 < ((-5669287809 : Int)+1) * 46182207662545846139418050560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P00AtanValue.lo))) = N3.frac (-5669287809) 1099511627776 := root129_rdn_cert (-5669287809 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (369457661300366769115344404480000 : Nat) := by decide +kernel
  have hInt83 : ((-5669287806 : Int)-1) * 369457661300366769115344404480000 < (-1904992872436742919791393054433 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-1904992872436742919791393054433 : Int) * 1099511627776 ≤ (-5669287806 : Int) * 369457661300366769115344404480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P00AtanValue.hi))) = N3.frac (-5669287806) 1099511627776 := root129_rup_cert (-5669287806 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G019082P00.g.lo = N3.frac (-5669287809) (1099511627776) := by simp only [q11EdgeS005G019082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-5669287809 : Int) * 1099511627776 = (-5669287809 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P00AtanValue.lo))) = q11EdgeS005G019082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G019082P00.g.hi = N3.frac (-2834643903) (549755813888) := by simp only [q11EdgeS005G019082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-5669287806 : Int) * 549755813888 = (-2834643903 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P00AtanValue.hi))) = q11EdgeS005G019082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G019082P00.l.lo = N3.frac (-1845720569) (137438953472) := by simp only [q11EdgeS005G019082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1845720569 : Int) * 137438953472 = (-1845720569 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P00LogValue.lo) = q11EdgeS005G019082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G019082P00.l.hi = N3.frac (-14765764551) (1099511627776) := by simp only [q11EdgeS005G019082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-14765764551 : Int) * 1099511627776 = (-14765764551 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P00LogValue.hi) = q11EdgeS005G019082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G019082P00.a.lo = N3.frac (217848514229) (1099511627776) := by simp only [q11EdgeS005G019082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (217848514229 : Int) * 1099511627776 = (217848514229 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G019082P00AtanValue.lo = q11EdgeS005G019082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G019082P00.a.hi = N3.frac (217848514231) (1099511627776) := by simp only [q11EdgeS005G019082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (217848514231 : Int) * 1099511627776 = (217848514231 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G019082P00AtanValue.hi = q11EdgeS005G019082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G019082P00_exact : edge (q11EdgeS005G019082X - pinnedEdge 0) q11EdgeS005G019082Y = q11EdgeS005G019082P00 := by
  rw [q11EdgeS005G019082P00U_exact]
  exact q11EdgeS005G019082P00AtU_exact

end Li2Lean.P0.Q11Data
end
