/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G038.Coordinates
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

def q11EdgeS005G038082P04U : Rat := ((-827387021033840975721389 : Rat) / 922664708991158604445000)
def q11EdgeS005G038082P04LogArgument : Rat := ((690609271169529277727814483647113639748952089321 : Rat) / 851310165217739393686262233285359973758025000000)
def q11EdgeS005G038082P04AtanArgument : Rat := ((-827387021033840975721389 : Rat) / 77717363531425000000000)
theorem q11EdgeS005G038082P04U_exact : q11EdgeS005G038082X - pinnedEdge 4 = q11EdgeS005G038082P04U := by
  have hBridge1 : q11EdgeS005G038082X = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-135388489290472022387639 : Int) * 32 - (24 : Int) * 922664708991158604445000) * (922664708991158604445000 : Int) = (-827387021033840975721389 : Int) * 922664708991158604445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082X - pinnedEdge 4) = N3.frac (-827387021033840975721389) (922664708991158604445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G038082P04U = N3.frac (-827387021033840975721389) (922664708991158604445000) := by simp only [q11EdgeS005G038082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-827387021033840975721389 : Int) * 922664708991158604445000 = (-827387021033840975721389 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G038082X - pinnedEdge 4) = q11EdgeS005G038082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G038082P04LogArgument_exact : q11EdgeS005G038082P04U ^ 2 + q11EdgeS005G038082Y ^ 2 = q11EdgeS005G038082P04LogArgument := by
  have hBridge1 : q11EdgeS005G038082P04U = N3.frac (-827387021033840975721389) (922664708991158604445000) := by simp only [q11EdgeS005G038082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-827387021033840975721389 : Int) * (-827387021033840975721389 : Int) * (851310165217739393686262233285359973758025000000 : Int) = (684569282575253609180851953022113639748952089321 : Int) * 922664708991158604445000 * 922664708991158604445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P04U * q11EdgeS005G038082P04U) = N3.frac (684569282575253609180851953022113639748952089321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P04U ^ 2) = (q11EdgeS005G038082P04U * q11EdgeS005G038082P04U) := pow_two q11EdgeS005G038082P04U
  have hBridge8 : (q11EdgeS005G038082P04U ^ 2) = N3.frac (684569282575253609180851953022113639748952089321) (851310165217739393686262233285359973758025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34052406608709575747450489331414398950321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15543472706285000000 : Int) * (15543472706285000000 : Int) * (34052406608709575747450489331414398950321 : Int) = (241599543771026741878501225000000000000 : Int) * 184532941798231720889 * 184532941798231720889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G038082Y * q11EdgeS005G038082Y) = N3.frac (241599543771026741878501225000000000000) (34052406608709575747450489331414398950321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G038082Y ^ 2) = (q11EdgeS005G038082Y * q11EdgeS005G038082Y) := pow_two q11EdgeS005G038082Y
  have hBridge16 : (q11EdgeS005G038082Y ^ 2) = N3.frac (241599543771026741878501225000000000000) (34052406608709575747450489331414398950321) := hBridge15.trans hBridge14
  have hInt17 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34052406608709575747450489331414398950321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((684569282575253609180851953022113639748952089321 : Int) * 34052406608709575747450489331414398950321 + (241599543771026741878501225000000000000 : Int) * 851310165217739393686262233285359973758025000000) * (851310165217739393686262233285359973758025000000 : Int) = (690609271169529277727814483647113639748952089321 : Int) * 851310165217739393686262233285359973758025000000 * 34052406608709575747450489331414398950321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G038082P04U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = N3.frac (690609271169529277727814483647113639748952089321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082P04LogArgument = N3.frac (690609271169529277727814483647113639748952089321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (690609271169529277727814483647113639748952089321 : Int) * 851310165217739393686262233285359973758025000000 = (690609271169529277727814483647113639748952089321 : Int) * 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G038082P04U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = q11EdgeS005G038082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G038082P04AtanArgument_exact : q11EdgeS005G038082P04U / q11EdgeS005G038082Y = q11EdgeS005G038082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G038082P04U = N3.frac (-827387021033840975721389) (922664708991158604445000) := by simp only [q11EdgeS005G038082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15543472706285000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-827387021033840975721389 : Int) * 184532941798231720889 * (77717363531425000000000 : Int) = (-827387021033840975721389 : Int) * 922664708991158604445000 * (15543472706285000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P04U / q11EdgeS005G038082Y) = N3.frac (-827387021033840975721389) (77717363531425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G038082P04AtanArgument = N3.frac (-827387021033840975721389) (77717363531425000000000) := by simp only [q11EdgeS005G038082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-827387021033840975721389 : Int) * 77717363531425000000000 = (-827387021033840975721389 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082P04U / q11EdgeS005G038082Y) = q11EdgeS005G038082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G038082P04LogK : Int := 0
def q11EdgeS005G038082P04LogDown : Rat := ((891958013571 : Rat) / 1099511627776)
def q11EdgeS005G038082P04LogUp : Rat := ((222989503393 : Rat) / 274877906944)
def q11EdgeS005G038082P04LogY : Rat := ((-207553614205 : Rat) / 1991469641347)
theorem q11EdgeS005G038082P04LogK_exact : logRed q11EdgeS005G038082P04LogArgument = q11EdgeS005G038082P04LogK := by
  have hBridge1 : q11EdgeS005G038082P04LogArgument = N3.frac (690609271169529277727814483647113639748952089321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (851310165217739393686262233285359973758025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (395874620215409581092168102411611809960891965081 : Int) * 690609271169529277727814483647113639748952089321 + (-321145798689661036420012237717869221962739283293 : Int) * 851310165217739393686262233285359973758025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G038082P04LogArgument.num = (690609271169529277727814483647113639748952089321 : Int) ∧ q11EdgeS005G038082P04LogArgument.den = (851310165217739393686262233285359973758025000000 : Nat) := N3.canonical hInt2 (395874620215409581092168102411611809960891965081) (-321145798689661036420012237717869221962739283293) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 158 ≤ 690609271169529277727814483647113639748952089321 := by decide +kernel
  have hInt6 : (690609271169529277727814483647113639748952089321 : Nat) < 2 ^ (158 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 690609271169529277727814483647113639748952089321 = 158 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 159 ≤ 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hInt9 : (851310165217739393686262233285359973758025000000 : Nat) < 2 ^ (159 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 851310165217739393686262233285359973758025000000 = 159 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (425655082608869696843131116642679986879012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (690609271169529277727814483647113639748952089321 : Int) * 2 * (425655082608869696843131116642679986879012500000 : Int) = (690609271169529277727814483647113639748952089321 : Int) * 851310165217739393686262233285359973758025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G038082P04LogArgument / pow2z (-1 : Int)) = N3.frac (690609271169529277727814483647113639748952089321) (425655082608869696843131116642679986879012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : 0 < (425655082608869696843131116642679986879012500000 : Int) := by decide +kernel
  have hInt42 : (4 : Int) * 425655082608869696843131116642679986879012500000 < (690609271169529277727814483647113639748952089321 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G038082P04LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (158 : Int) - 159 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G038082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G038082P04LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 690609271169529277727814483647113639748952089321 : Int) - (Nat.log2 851310165217739393686262233285359973758025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G038082P04LogArgument (-1) he hBridge43
theorem q11EdgeS005G038082P04LogDown_exact : rdn (q11EdgeS005G038082P04LogArgument / pow2z q11EdgeS005G038082P04LogK) = q11EdgeS005G038082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G038082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G038082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P04LogArgument = N3.frac (690609271169529277727814483647113639748952089321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (690609271169529277727814483647113639748952089321 : Int) * 1 * (851310165217739393686262233285359973758025000000 : Int) = (690609271169529277727814483647113639748952089321 : Int) * 851310165217739393686262233285359973758025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P04LogArgument / pow2z q11EdgeS005G038082P04LogK) = N3.frac (690609271169529277727814483647113639748952089321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (851310165217739393686262233285359973758025000000 : Nat) := by decide +kernel
  have hInt17 : (891958013571 : Int) * 851310165217739393686262233285359973758025000000 ≤ (690609271169529277727814483647113639748952089321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (690609271169529277727814483647113639748952089321 : Int) * 1099511627776 < ((891958013571 : Int)+1) * 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G038082P04LogArgument / pow2z q11EdgeS005G038082P04LogK)) = N3.frac (891958013571) 1099511627776 := root129_rdn_cert (891958013571 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082P04LogDown = N3.frac (891958013571) (1099511627776) := by simp only [q11EdgeS005G038082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (891958013571 : Int) * 1099511627776 = (891958013571 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G038082P04LogArgument / pow2z q11EdgeS005G038082P04LogK)) = q11EdgeS005G038082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082P04LogUp_exact : rup (q11EdgeS005G038082P04LogArgument / pow2z q11EdgeS005G038082P04LogK) = q11EdgeS005G038082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G038082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G038082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P04LogArgument = N3.frac (690609271169529277727814483647113639748952089321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (690609271169529277727814483647113639748952089321 : Int) * 1 * (851310165217739393686262233285359973758025000000 : Int) = (690609271169529277727814483647113639748952089321 : Int) * 851310165217739393686262233285359973758025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P04LogArgument / pow2z q11EdgeS005G038082P04LogK) = N3.frac (690609271169529277727814483647113639748952089321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (851310165217739393686262233285359973758025000000 : Nat) := by decide +kernel
  have hInt17 : ((891958013572 : Int)-1) * 851310165217739393686262233285359973758025000000 < (690609271169529277727814483647113639748952089321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (690609271169529277727814483647113639748952089321 : Int) * 1099511627776 ≤ (891958013572 : Int) * 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G038082P04LogArgument / pow2z q11EdgeS005G038082P04LogK)) = N3.frac (891958013572) 1099511627776 := root129_rup_cert (891958013572 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082P04LogUp = N3.frac (222989503393) (274877906944) := by simp only [q11EdgeS005G038082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (891958013572 : Int) * 274877906944 = (222989503393 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G038082P04LogArgument / pow2z q11EdgeS005G038082P04LogK)) = q11EdgeS005G038082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082P04LogY_exact : logCoordinate q11EdgeS005G038082P04LogDown = q11EdgeS005G038082P04LogY := by
  have hBridge1 : q11EdgeS005G038082P04LogDown = N3.frac (891958013571) (1099511627776) := by simp only [q11EdgeS005G038082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((891958013571 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-207553614205 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082P04LogDown - (1 : Rat)) = N3.frac (-207553614205) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((891958013571 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1991469641347 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082P04LogDown + (1 : Rat)) = N3.frac (1991469641347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-207553614205 : Int) * 1099511627776 * (1991469641347 : Int) = (-207553614205 : Int) * 1099511627776 * (1991469641347 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G038082P04LogDown - (1 : Rat)) / (q11EdgeS005G038082P04LogDown + (1 : Rat))) = N3.frac (-207553614205) (1991469641347) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G038082P04LogDown = ((q11EdgeS005G038082P04LogDown - (1 : Rat)) / (q11EdgeS005G038082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G038082P04LogDown = N3.frac (-207553614205) (1991469641347) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G038082P04LogY = N3.frac (-207553614205) (1991469641347) := by simp only [q11EdgeS005G038082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-207553614205 : Int) * 1991469641347 = (-207553614205 : Int) * 1991469641347 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G038082P04LogDown = q11EdgeS005G038082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G038082P04LogH0 : Rat := ((97488187522255519612878016330940810862718288266534096385850623735278181193147130513866300268904949629255932306195005075044676 : Rat) / 97134184239951443342884025337751511651090193296640302527953824723773345797710770563573436813580100755364225112089238030453851)
def q11EdgeS005G038082P04LogH1 : Rat := ((8217631986834918634088685852535671819299066863301923778572482499152660242976621915487839136894074593 : Rat) / 24492026275321257712436067354465470766606051626397186363479640601262056080416942200342000158985379139)
def q11EdgeS005G038082P04LogH2 : Rat := ((6223896485138870196133131809226871040484533502314025678018881947438291240096 : Rat) / 30877870430722358508302613918568829619148663354539847254316941974229307464855)
def q11EdgeS005G038082P04LogH3 : Rat := ((1570420377747312617665928229652433672090208019631519 : Rat) / 10900037589916074283144757448976941204529275533201733)
def q11EdgeS005G038082P04LogH4 : Rat := ((44013171181400258731756724 : Rat) / 392629181908268132385466491)
def q11EdgeS005G038082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082P04LogP1 : Rat := ((43078502769557977782025 : Rat) / 3965951332406748811974409)
def q11EdgeS005G038082P04LogP2 : Rat := ((1855757400866814362217320221059683538413100625 : Rat) / 15728769971018866209444094442968169126304870899281)
def q11EdgeS005G038082P04LogP3 : Rat := ((79943250332868776901499942012936704721778538055850276399940641265625 : Rat) / 62379536223681532340005280643573393169997299706141105564276650452988499929)
def q11EdgeS005G038082P04LogP4 : Rat := ((3443835530871954334973511955348506757718916662601088341921908658997984307870674626375390625 : Rat) / 247394204801224825378142094489550209763697491175729155186663036376384404852696385862040405646316961)
def q11EdgeS005G038082P04LogP5 : Rat := ((148355278454569653514772809804240856810379744210108948047680531488786415191327742729261739251084526650980478515625 : Rat) / 981153376161125690332161872098500117687779730269093964928826512361346927249603743066398351652324250054184092041305434651049)
def q11EdgeS005G038082P04LogP6 : Rat := ((6390923273783723808863293114551945776035223806618631341936026346182328016175082045056429271556524052920330869056807660959346601806640625 : Rat) / 3891206539481596448310475198164607536272477296765805804335527231370251776240260639387155827925905917662821397535621572757129752121296767925633005041)
theorem q11EdgeS005G038082P04LogH6_exact : hsum (q11EdgeS005G038082P04LogY ^ 2) 6 0 = q11EdgeS005G038082P04LogH6 := by
  have hBridge1 : q11EdgeS005G038082P04LogY = N3.frac (-207553614205) (1991469641347) := by simp only [q11EdgeS005G038082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-207553614205 : Int) * (-207553614205 : Int) * (3965951332406748811974409 : Int) = (43078502769557977782025 : Int) * 1991469641347 * 1991469641347 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) = N3.frac (43078502769557977782025) (3965951332406748811974409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P04LogY ^ 2) = (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) := pow_two q11EdgeS005G038082P04LogY
  have hBridge8 : (q11EdgeS005G038082P04LogY ^ 2) = N3.frac (43078502769557977782025) (3965951332406748811974409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G038082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G038082P04LogH5_exact : hsum (q11EdgeS005G038082P04LogY ^ 2) 5 1 = q11EdgeS005G038082P04LogH5 := by
  have hBridge1 : q11EdgeS005G038082P04LogY = N3.frac (-207553614205) (1991469641347) := by simp only [q11EdgeS005G038082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-207553614205 : Int) * (-207553614205 : Int) * (3965951332406748811974409 : Int) = (43078502769557977782025 : Int) * 1991469641347 * 1991469641347 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) = N3.frac (43078502769557977782025) (3965951332406748811974409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P04LogY ^ 2) = (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) := pow_two q11EdgeS005G038082P04LogY
  have hBridge8 : (q11EdgeS005G038082P04LogY ^ 2) = N3.frac (43078502769557977782025) (3965951332406748811974409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43078502769557977782025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3965951332406748811974409 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P04LogY ^ 2) * q11EdgeS005G038082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082P04LogY ^ 2) * q11EdgeS005G038082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082P04LogY ^ 2) * q11EdgeS005G038082P04LogH6)) = q11EdgeS005G038082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P04LogY ^ 2) 5 0 q11EdgeS005G038082P04LogH6 q11EdgeS005G038082P04LogH5 q11EdgeS005G038082P04LogH6_exact hBridge32
theorem q11EdgeS005G038082P04LogH4_exact : hsum (q11EdgeS005G038082P04LogY ^ 2) 4 2 = q11EdgeS005G038082P04LogH4 := by
  have hBridge1 : q11EdgeS005G038082P04LogY = N3.frac (-207553614205) (1991469641347) := by simp only [q11EdgeS005G038082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-207553614205 : Int) * (-207553614205 : Int) * (3965951332406748811974409 : Int) = (43078502769557977782025 : Int) * 1991469641347 * 1991469641347 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) = N3.frac (43078502769557977782025) (3965951332406748811974409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P04LogY ^ 2) = (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) := pow_two q11EdgeS005G038082P04LogY
  have hBridge8 : (q11EdgeS005G038082P04LogY ^ 2) = N3.frac (43078502769557977782025) (3965951332406748811974409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P04LogH4 = N3.frac (44013171181400258731756724) (392629181908268132385466491) := by simp only [q11EdgeS005G038082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43625464656474236931718499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43078502769557977782025 : Int) * (1 : Int) * (43625464656474236931718499 : Int) = (43078502769557977782025 : Int) * 3965951332406748811974409 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P04LogY ^ 2) * q11EdgeS005G038082P04LogH5) = N3.frac (43078502769557977782025) (43625464656474236931718499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43625464656474236931718499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (392629181908268132385466491 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43625464656474236931718499 + (43078502769557977782025 : Int) * 9) * (392629181908268132385466491 : Int) = (44013171181400258731756724 : Int) * 9 * 43625464656474236931718499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082P04LogY ^ 2) * q11EdgeS005G038082P04LogH5)) = N3.frac (44013171181400258731756724) (392629181908268132385466491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (392629181908268132385466491 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (392629181908268132385466491 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44013171181400258731756724 : Int) * 392629181908268132385466491 = (44013171181400258731756724 : Int) * 392629181908268132385466491 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082P04LogY ^ 2) * q11EdgeS005G038082P04LogH5)) = q11EdgeS005G038082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P04LogY ^ 2) 4 1 q11EdgeS005G038082P04LogH5 q11EdgeS005G038082P04LogH4 q11EdgeS005G038082P04LogH5_exact hBridge32
theorem q11EdgeS005G038082P04LogH3_exact : hsum (q11EdgeS005G038082P04LogY ^ 2) 3 3 = q11EdgeS005G038082P04LogH3 := by
  have hBridge1 : q11EdgeS005G038082P04LogY = N3.frac (-207553614205) (1991469641347) := by simp only [q11EdgeS005G038082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-207553614205 : Int) * (-207553614205 : Int) * (3965951332406748811974409 : Int) = (43078502769557977782025 : Int) * 1991469641347 * 1991469641347 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) = N3.frac (43078502769557977782025) (3965951332406748811974409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P04LogY ^ 2) = (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) := pow_two q11EdgeS005G038082P04LogY
  have hBridge8 : (q11EdgeS005G038082P04LogY ^ 2) = N3.frac (43078502769557977782025) (3965951332406748811974409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P04LogH3 = N3.frac (1570420377747312617665928229652433672090208019631519) (10900037589916074283144757448976941204529275533201733) := by simp only [q11EdgeS005G038082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P04LogH4 = N3.frac (44013171181400258731756724) (392629181908268132385466491) := by simp only [q11EdgeS005G038082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (392629181908268132385466491 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1557148227130867754734965349853848743504182219028819 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43078502769557977782025 : Int) * (44013171181400258731756724 : Int) * (1557148227130867754734965349853848743504182219028819 : Int) = (1896021516634980418708982828369275512289400086100 : Int) * 3965951332406748811974409 * 392629181908268132385466491 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P04LogY ^ 2) * q11EdgeS005G038082P04LogH4) = N3.frac (1896021516634980418708982828369275512289400086100) (1557148227130867754734965349853848743504182219028819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1557148227130867754734965349853848743504182219028819 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10900037589916074283144757448976941204529275533201733 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1557148227130867754734965349853848743504182219028819 + (1896021516634980418708982828369275512289400086100 : Int) * 7) * (10900037589916074283144757448976941204529275533201733 : Int) = (1570420377747312617665928229652433672090208019631519 : Int) * 7 * 1557148227130867754734965349853848743504182219028819 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082P04LogY ^ 2) * q11EdgeS005G038082P04LogH4)) = N3.frac (1570420377747312617665928229652433672090208019631519) (10900037589916074283144757448976941204529275533201733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10900037589916074283144757448976941204529275533201733 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10900037589916074283144757448976941204529275533201733 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1570420377747312617665928229652433672090208019631519 : Int) * 10900037589916074283144757448976941204529275533201733 = (1570420377747312617665928229652433672090208019631519 : Int) * 10900037589916074283144757448976941204529275533201733 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082P04LogY ^ 2) * q11EdgeS005G038082P04LogH4)) = q11EdgeS005G038082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P04LogY ^ 2) 3 2 q11EdgeS005G038082P04LogH4 q11EdgeS005G038082P04LogH3 q11EdgeS005G038082P04LogH4_exact hBridge32
theorem q11EdgeS005G038082P04LogH2_exact : hsum (q11EdgeS005G038082P04LogY ^ 2) 2 4 = q11EdgeS005G038082P04LogH2 := by
  have hBridge1 : q11EdgeS005G038082P04LogY = N3.frac (-207553614205) (1991469641347) := by simp only [q11EdgeS005G038082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-207553614205 : Int) * (-207553614205 : Int) * (3965951332406748811974409 : Int) = (43078502769557977782025 : Int) * 1991469641347 * 1991469641347 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) = N3.frac (43078502769557977782025) (3965951332406748811974409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P04LogY ^ 2) = (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) := pow_two q11EdgeS005G038082P04LogY
  have hBridge8 : (q11EdgeS005G038082P04LogY ^ 2) = N3.frac (43078502769557977782025) (3965951332406748811974409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P04LogH2 = N3.frac (6223896485138870196133131809226871040484533502314025678018881947438291240096) (30877870430722358508302613918568829619148663354539847254316941974229307464855) := by simp only [q11EdgeS005G038082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P04LogH3 = N3.frac (1570420377747312617665928229652433672090208019631519) (10900037589916074283144757448976941204529275533201733) := by simp only [q11EdgeS005G038082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10900037589916074283144757448976941204529275533201733 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6175574086144471701660522783713765923829732670907969450863388394845861492971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43078502769557977782025 : Int) * (1570420377747312617665928229652433672090208019631519 : Int) * (6175574086144471701660522783713765923829732670907969450863388394845861492971 : Int) = (9664479798879698894521805102621023330960166281211245431098710518485949425 : Int) * 3965951332406748811974409 * 10900037589916074283144757448976941204529275533201733 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P04LogY ^ 2) * q11EdgeS005G038082P04LogH3) = N3.frac (9664479798879698894521805102621023330960166281211245431098710518485949425) (6175574086144471701660522783713765923829732670907969450863388394845861492971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6175574086144471701660522783713765923829732670907969450863388394845861492971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (30877870430722358508302613918568829619148663354539847254316941974229307464855 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6175574086144471701660522783713765923829732670907969450863388394845861492971 + (9664479798879698894521805102621023330960166281211245431098710518485949425 : Int) * 5) * (30877870430722358508302613918568829619148663354539847254316941974229307464855 : Int) = (6223896485138870196133131809226871040484533502314025678018881947438291240096 : Int) * 5 * 6175574086144471701660522783713765923829732670907969450863388394845861492971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082P04LogY ^ 2) * q11EdgeS005G038082P04LogH3)) = N3.frac (6223896485138870196133131809226871040484533502314025678018881947438291240096) (30877870430722358508302613918568829619148663354539847254316941974229307464855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30877870430722358508302613918568829619148663354539847254316941974229307464855 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30877870430722358508302613918568829619148663354539847254316941974229307464855 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6223896485138870196133131809226871040484533502314025678018881947438291240096 : Int) * 30877870430722358508302613918568829619148663354539847254316941974229307464855 = (6223896485138870196133131809226871040484533502314025678018881947438291240096 : Int) * 30877870430722358508302613918568829619148663354539847254316941974229307464855 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082P04LogY ^ 2) * q11EdgeS005G038082P04LogH3)) = q11EdgeS005G038082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P04LogY ^ 2) 2 3 q11EdgeS005G038082P04LogH3 q11EdgeS005G038082P04LogH2 q11EdgeS005G038082P04LogH3_exact hBridge32
theorem q11EdgeS005G038082P04LogH1_exact : hsum (q11EdgeS005G038082P04LogY ^ 2) 1 5 = q11EdgeS005G038082P04LogH1 := by
  have hBridge1 : q11EdgeS005G038082P04LogY = N3.frac (-207553614205) (1991469641347) := by simp only [q11EdgeS005G038082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-207553614205 : Int) * (-207553614205 : Int) * (3965951332406748811974409 : Int) = (43078502769557977782025 : Int) * 1991469641347 * 1991469641347 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) = N3.frac (43078502769557977782025) (3965951332406748811974409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P04LogY ^ 2) = (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) := pow_two q11EdgeS005G038082P04LogY
  have hBridge8 : (q11EdgeS005G038082P04LogY ^ 2) = N3.frac (43078502769557977782025) (3965951332406748811974409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P04LogH1 = N3.frac (8217631986834918634088685852535671819299066863301923778572482499152660242976621915487839136894074593) (24492026275321257712436067354465470766606051626397186363479640601262056080416942200342000158985379139) := by simp only [q11EdgeS005G038082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P04LogH2 = N3.frac (6223896485138870196133131809226871040484533502314025678018881947438291240096) (30877870430722358508302613918568829619148663354539847254316941974229307464855) := by simp only [q11EdgeS005G038082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30877870430722358508302613918568829619148663354539847254316941974229307464855 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (24492026275321257712436067354465470766606051626397186363479640601262056080416942200342000158985379139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43078502769557977782025 : Int) * (6223896485138870196133131809226871040484533502314025678018881947438291240096 : Int) * (24492026275321257712436067354465470766606051626397186363479640601262056080416942200342000158985379139 : Int) = (53623228394499396609996734380514897097049654502861657412602298731974882837641182040505750565614880 : Int) * 3965951332406748811974409 * 30877870430722358508302613918568829619148663354539847254316941974229307464855 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P04LogY ^ 2) * q11EdgeS005G038082P04LogH2) = N3.frac (53623228394499396609996734380514897097049654502861657412602298731974882837641182040505750565614880) (24492026275321257712436067354465470766606051626397186363479640601262056080416942200342000158985379139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24492026275321257712436067354465470766606051626397186363479640601262056080416942200342000158985379139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (24492026275321257712436067354465470766606051626397186363479640601262056080416942200342000158985379139 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 24492026275321257712436067354465470766606051626397186363479640601262056080416942200342000158985379139 + (53623228394499396609996734380514897097049654502861657412602298731974882837641182040505750565614880 : Int) * 3) * (24492026275321257712436067354465470766606051626397186363479640601262056080416942200342000158985379139 : Int) = (8217631986834918634088685852535671819299066863301923778572482499152660242976621915487839136894074593 : Int) * 3 * 24492026275321257712436067354465470766606051626397186363479640601262056080416942200342000158985379139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082P04LogY ^ 2) * q11EdgeS005G038082P04LogH2)) = N3.frac (8217631986834918634088685852535671819299066863301923778572482499152660242976621915487839136894074593) (24492026275321257712436067354465470766606051626397186363479640601262056080416942200342000158985379139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24492026275321257712436067354465470766606051626397186363479640601262056080416942200342000158985379139 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24492026275321257712436067354465470766606051626397186363479640601262056080416942200342000158985379139 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8217631986834918634088685852535671819299066863301923778572482499152660242976621915487839136894074593 : Int) * 24492026275321257712436067354465470766606051626397186363479640601262056080416942200342000158985379139 = (8217631986834918634088685852535671819299066863301923778572482499152660242976621915487839136894074593 : Int) * 24492026275321257712436067354465470766606051626397186363479640601262056080416942200342000158985379139 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082P04LogY ^ 2) * q11EdgeS005G038082P04LogH2)) = q11EdgeS005G038082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P04LogY ^ 2) 1 4 q11EdgeS005G038082P04LogH2 q11EdgeS005G038082P04LogH1 q11EdgeS005G038082P04LogH2_exact hBridge32
theorem q11EdgeS005G038082P04LogH0_exact : hsum (q11EdgeS005G038082P04LogY ^ 2) 0 6 = q11EdgeS005G038082P04LogH0 := by
  have hBridge1 : q11EdgeS005G038082P04LogY = N3.frac (-207553614205) (1991469641347) := by simp only [q11EdgeS005G038082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-207553614205 : Int) * (-207553614205 : Int) * (3965951332406748811974409 : Int) = (43078502769557977782025 : Int) * 1991469641347 * 1991469641347 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) = N3.frac (43078502769557977782025) (3965951332406748811974409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P04LogY ^ 2) = (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) := pow_two q11EdgeS005G038082P04LogY
  have hBridge8 : (q11EdgeS005G038082P04LogY ^ 2) = N3.frac (43078502769557977782025) (3965951332406748811974409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P04LogH0 = N3.frac (97488187522255519612878016330940810862718288266534096385850623735278181193147130513866300268904949629255932306195005075044676) (97134184239951443342884025337751511651090193296640302527953824723773345797710770563573436813580100755364225112089238030453851) := by simp only [q11EdgeS005G038082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P04LogH1 = N3.frac (8217631986834918634088685852535671819299066863301923778572482499152660242976621915487839136894074593) (24492026275321257712436067354465470766606051626397186363479640601262056080416942200342000158985379139) := by simp only [q11EdgeS005G038082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (24492026275321257712436067354465470766606051626397186363479640601262056080416942200342000158985379139 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (97134184239951443342884025337751511651090193296640302527953824723773345797710770563573436813580100755364225112089238030453851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43078502769557977782025 : Int) * (8217631986834918634088685852535671819299066863301923778572482499152660242976621915487839136894074593 : Int) * (97134184239951443342884025337751511651090193296640302527953824723773345797710770563573436813580100755364225112089238030453851 : Int) = (354003282304076269993990993189299211628094969893793857896799011504835395436359950292863455324848873891707194105767044590825 : Int) * 3965951332406748811974409 * 24492026275321257712436067354465470766606051626397186363479640601262056080416942200342000158985379139 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P04LogY ^ 2) * q11EdgeS005G038082P04LogH1) = N3.frac (354003282304076269993990993189299211628094969893793857896799011504835395436359950292863455324848873891707194105767044590825) (97134184239951443342884025337751511651090193296640302527953824723773345797710770563573436813580100755364225112089238030453851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (97134184239951443342884025337751511651090193296640302527953824723773345797710770563573436813580100755364225112089238030453851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (97134184239951443342884025337751511651090193296640302527953824723773345797710770563573436813580100755364225112089238030453851 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 97134184239951443342884025337751511651090193296640302527953824723773345797710770563573436813580100755364225112089238030453851 + (354003282304076269993990993189299211628094969893793857896799011504835395436359950292863455324848873891707194105767044590825 : Int) * 1) * (97134184239951443342884025337751511651090193296640302527953824723773345797710770563573436813580100755364225112089238030453851 : Int) = (97488187522255519612878016330940810862718288266534096385850623735278181193147130513866300268904949629255932306195005075044676 : Int) * 1 * 97134184239951443342884025337751511651090193296640302527953824723773345797710770563573436813580100755364225112089238030453851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082P04LogY ^ 2) * q11EdgeS005G038082P04LogH1)) = N3.frac (97488187522255519612878016330940810862718288266534096385850623735278181193147130513866300268904949629255932306195005075044676) (97134184239951443342884025337751511651090193296640302527953824723773345797710770563573436813580100755364225112089238030453851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97134184239951443342884025337751511651090193296640302527953824723773345797710770563573436813580100755364225112089238030453851 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (97134184239951443342884025337751511651090193296640302527953824723773345797710770563573436813580100755364225112089238030453851 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (97488187522255519612878016330940810862718288266534096385850623735278181193147130513866300268904949629255932306195005075044676 : Int) * 97134184239951443342884025337751511651090193296640302527953824723773345797710770563573436813580100755364225112089238030453851 = (97488187522255519612878016330940810862718288266534096385850623735278181193147130513866300268904949629255932306195005075044676 : Int) * 97134184239951443342884025337751511651090193296640302527953824723773345797710770563573436813580100755364225112089238030453851 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082P04LogY ^ 2) * q11EdgeS005G038082P04LogH1)) = q11EdgeS005G038082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P04LogY ^ 2) 0 5 q11EdgeS005G038082P04LogH1 q11EdgeS005G038082P04LogH0 q11EdgeS005G038082P04LogH1_exact hBridge32
theorem q11EdgeS005G038082P04LogP0_exact : (q11EdgeS005G038082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G038082P04LogP0 := by
  have hBridge1 : q11EdgeS005G038082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G038082P04LogP1_exact : (q11EdgeS005G038082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G038082P04LogP1 := by
  have hBridge1 : q11EdgeS005G038082P04LogP1 = N3.frac (43078502769557977782025) (3965951332406748811974409) := by simp only [q11EdgeS005G038082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P04LogY = N3.frac (-207553614205) (1991469641347) := by simp only [q11EdgeS005G038082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-207553614205 : Int) * (-207553614205 : Int) * (3965951332406748811974409 : Int) = (43078502769557977782025 : Int) * 1991469641347 * 1991469641347 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) = N3.frac (43078502769557977782025) (3965951332406748811974409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P04LogY ^ 2) = (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) := pow_two q11EdgeS005G038082P04LogY
  have hBridge10 : (q11EdgeS005G038082P04LogY ^ 2) = N3.frac (43078502769557977782025) (3965951332406748811974409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (43078502769557977782025 : Int) * (3965951332406748811974409 : Int) = (43078502769557977782025 : Int) * 1 * 3965951332406748811974409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P04LogP0 * (q11EdgeS005G038082P04LogY ^ 2)) = N3.frac (43078502769557977782025) (3965951332406748811974409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43078502769557977782025 : Int) * 3965951332406748811974409 = (43078502769557977782025 : Int) * 3965951332406748811974409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P04LogP0 * (q11EdgeS005G038082P04LogY ^ 2)) = q11EdgeS005G038082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P04LogY ^ 2) 0 q11EdgeS005G038082P04LogP0 q11EdgeS005G038082P04LogP1 q11EdgeS005G038082P04LogP0_exact hBridge19
theorem q11EdgeS005G038082P04LogP2_exact : (q11EdgeS005G038082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G038082P04LogP2 := by
  have hBridge1 : q11EdgeS005G038082P04LogP2 = N3.frac (1855757400866814362217320221059683538413100625) (15728769971018866209444094442968169126304870899281) := by simp only [q11EdgeS005G038082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P04LogP1 = N3.frac (43078502769557977782025) (3965951332406748811974409) := by simp only [q11EdgeS005G038082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P04LogY = N3.frac (-207553614205) (1991469641347) := by simp only [q11EdgeS005G038082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-207553614205 : Int) * (-207553614205 : Int) * (3965951332406748811974409 : Int) = (43078502769557977782025 : Int) * 1991469641347 * 1991469641347 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) = N3.frac (43078502769557977782025) (3965951332406748811974409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P04LogY ^ 2) = (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) := pow_two q11EdgeS005G038082P04LogY
  have hBridge10 : (q11EdgeS005G038082P04LogY ^ 2) = N3.frac (43078502769557977782025) (3965951332406748811974409) := hBridge9.trans hBridge8
  have hInt11 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15728769971018866209444094442968169126304870899281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43078502769557977782025 : Int) * (43078502769557977782025 : Int) * (15728769971018866209444094442968169126304870899281 : Int) = (1855757400866814362217320221059683538413100625 : Int) * 3965951332406748811974409 * 3965951332406748811974409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P04LogP1 * (q11EdgeS005G038082P04LogY ^ 2)) = N3.frac (1855757400866814362217320221059683538413100625) (15728769971018866209444094442968169126304870899281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15728769971018866209444094442968169126304870899281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15728769971018866209444094442968169126304870899281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1855757400866814362217320221059683538413100625 : Int) * 15728769971018866209444094442968169126304870899281 = (1855757400866814362217320221059683538413100625 : Int) * 15728769971018866209444094442968169126304870899281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P04LogP1 * (q11EdgeS005G038082P04LogY ^ 2)) = q11EdgeS005G038082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P04LogY ^ 2) 1 q11EdgeS005G038082P04LogP1 q11EdgeS005G038082P04LogP2 q11EdgeS005G038082P04LogP1_exact hBridge19
theorem q11EdgeS005G038082P04LogP3_exact : (q11EdgeS005G038082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G038082P04LogP3 := by
  have hBridge1 : q11EdgeS005G038082P04LogP3 = N3.frac (79943250332868776901499942012936704721778538055850276399940641265625) (62379536223681532340005280643573393169997299706141105564276650452988499929) := by simp only [q11EdgeS005G038082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P04LogP2 = N3.frac (1855757400866814362217320221059683538413100625) (15728769971018866209444094442968169126304870899281) := by simp only [q11EdgeS005G038082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P04LogY = N3.frac (-207553614205) (1991469641347) := by simp only [q11EdgeS005G038082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-207553614205 : Int) * (-207553614205 : Int) * (3965951332406748811974409 : Int) = (43078502769557977782025 : Int) * 1991469641347 * 1991469641347 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) = N3.frac (43078502769557977782025) (3965951332406748811974409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P04LogY ^ 2) = (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) := pow_two q11EdgeS005G038082P04LogY
  have hBridge10 : (q11EdgeS005G038082P04LogY ^ 2) = N3.frac (43078502769557977782025) (3965951332406748811974409) := hBridge9.trans hBridge8
  have hInt11 : (15728769971018866209444094442968169126304870899281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (62379536223681532340005280643573393169997299706141105564276650452988499929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1855757400866814362217320221059683538413100625 : Int) * (43078502769557977782025 : Int) * (62379536223681532340005280643573393169997299706141105564276650452988499929 : Int) = (79943250332868776901499942012936704721778538055850276399940641265625 : Int) * 15728769971018866209444094442968169126304870899281 * 3965951332406748811974409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P04LogP2 * (q11EdgeS005G038082P04LogY ^ 2)) = N3.frac (79943250332868776901499942012936704721778538055850276399940641265625) (62379536223681532340005280643573393169997299706141105564276650452988499929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62379536223681532340005280643573393169997299706141105564276650452988499929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (62379536223681532340005280643573393169997299706141105564276650452988499929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (79943250332868776901499942012936704721778538055850276399940641265625 : Int) * 62379536223681532340005280643573393169997299706141105564276650452988499929 = (79943250332868776901499942012936704721778538055850276399940641265625 : Int) * 62379536223681532340005280643573393169997299706141105564276650452988499929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P04LogP2 * (q11EdgeS005G038082P04LogY ^ 2)) = q11EdgeS005G038082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P04LogY ^ 2) 2 q11EdgeS005G038082P04LogP2 q11EdgeS005G038082P04LogP3 q11EdgeS005G038082P04LogP2_exact hBridge19
theorem q11EdgeS005G038082P04LogP4_exact : (q11EdgeS005G038082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G038082P04LogP4 := by
  have hBridge1 : q11EdgeS005G038082P04LogP4 = N3.frac (3443835530871954334973511955348506757718916662601088341921908658997984307870674626375390625) (247394204801224825378142094489550209763697491175729155186663036376384404852696385862040405646316961) := by simp only [q11EdgeS005G038082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P04LogP3 = N3.frac (79943250332868776901499942012936704721778538055850276399940641265625) (62379536223681532340005280643573393169997299706141105564276650452988499929) := by simp only [q11EdgeS005G038082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P04LogY = N3.frac (-207553614205) (1991469641347) := by simp only [q11EdgeS005G038082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-207553614205 : Int) * (-207553614205 : Int) * (3965951332406748811974409 : Int) = (43078502769557977782025 : Int) * 1991469641347 * 1991469641347 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) = N3.frac (43078502769557977782025) (3965951332406748811974409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P04LogY ^ 2) = (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) := pow_two q11EdgeS005G038082P04LogY
  have hBridge10 : (q11EdgeS005G038082P04LogY ^ 2) = N3.frac (43078502769557977782025) (3965951332406748811974409) := hBridge9.trans hBridge8
  have hInt11 : (62379536223681532340005280643573393169997299706141105564276650452988499929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (247394204801224825378142094489550209763697491175729155186663036376384404852696385862040405646316961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (79943250332868776901499942012936704721778538055850276399940641265625 : Int) * (43078502769557977782025 : Int) * (247394204801224825378142094489550209763697491175729155186663036376384404852696385862040405646316961 : Int) = (3443835530871954334973511955348506757718916662601088341921908658997984307870674626375390625 : Int) * 62379536223681532340005280643573393169997299706141105564276650452988499929 * 3965951332406748811974409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P04LogP3 * (q11EdgeS005G038082P04LogY ^ 2)) = N3.frac (3443835530871954334973511955348506757718916662601088341921908658997984307870674626375390625) (247394204801224825378142094489550209763697491175729155186663036376384404852696385862040405646316961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (247394204801224825378142094489550209763697491175729155186663036376384404852696385862040405646316961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (247394204801224825378142094489550209763697491175729155186663036376384404852696385862040405646316961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3443835530871954334973511955348506757718916662601088341921908658997984307870674626375390625 : Int) * 247394204801224825378142094489550209763697491175729155186663036376384404852696385862040405646316961 = (3443835530871954334973511955348506757718916662601088341921908658997984307870674626375390625 : Int) * 247394204801224825378142094489550209763697491175729155186663036376384404852696385862040405646316961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P04LogP3 * (q11EdgeS005G038082P04LogY ^ 2)) = q11EdgeS005G038082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P04LogY ^ 2) 3 q11EdgeS005G038082P04LogP3 q11EdgeS005G038082P04LogP4 q11EdgeS005G038082P04LogP3_exact hBridge19
theorem q11EdgeS005G038082P04LogP5_exact : (q11EdgeS005G038082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G038082P04LogP5 := by
  have hBridge1 : q11EdgeS005G038082P04LogP5 = N3.frac (148355278454569653514772809804240856810379744210108948047680531488786415191327742729261739251084526650980478515625) (981153376161125690332161872098500117687779730269093964928826512361346927249603743066398351652324250054184092041305434651049) := by simp only [q11EdgeS005G038082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P04LogP4 = N3.frac (3443835530871954334973511955348506757718916662601088341921908658997984307870674626375390625) (247394204801224825378142094489550209763697491175729155186663036376384404852696385862040405646316961) := by simp only [q11EdgeS005G038082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P04LogY = N3.frac (-207553614205) (1991469641347) := by simp only [q11EdgeS005G038082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-207553614205 : Int) * (-207553614205 : Int) * (3965951332406748811974409 : Int) = (43078502769557977782025 : Int) * 1991469641347 * 1991469641347 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) = N3.frac (43078502769557977782025) (3965951332406748811974409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P04LogY ^ 2) = (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) := pow_two q11EdgeS005G038082P04LogY
  have hBridge10 : (q11EdgeS005G038082P04LogY ^ 2) = N3.frac (43078502769557977782025) (3965951332406748811974409) := hBridge9.trans hBridge8
  have hInt11 : (247394204801224825378142094489550209763697491175729155186663036376384404852696385862040405646316961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (981153376161125690332161872098500117687779730269093964928826512361346927249603743066398351652324250054184092041305434651049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3443835530871954334973511955348506757718916662601088341921908658997984307870674626375390625 : Int) * (43078502769557977782025 : Int) * (981153376161125690332161872098500117687779730269093964928826512361346927249603743066398351652324250054184092041305434651049 : Int) = (148355278454569653514772809804240856810379744210108948047680531488786415191327742729261739251084526650980478515625 : Int) * 247394204801224825378142094489550209763697491175729155186663036376384404852696385862040405646316961 * 3965951332406748811974409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P04LogP4 * (q11EdgeS005G038082P04LogY ^ 2)) = N3.frac (148355278454569653514772809804240856810379744210108948047680531488786415191327742729261739251084526650980478515625) (981153376161125690332161872098500117687779730269093964928826512361346927249603743066398351652324250054184092041305434651049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (981153376161125690332161872098500117687779730269093964928826512361346927249603743066398351652324250054184092041305434651049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (981153376161125690332161872098500117687779730269093964928826512361346927249603743066398351652324250054184092041305434651049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (148355278454569653514772809804240856810379744210108948047680531488786415191327742729261739251084526650980478515625 : Int) * 981153376161125690332161872098500117687779730269093964928826512361346927249603743066398351652324250054184092041305434651049 = (148355278454569653514772809804240856810379744210108948047680531488786415191327742729261739251084526650980478515625 : Int) * 981153376161125690332161872098500117687779730269093964928826512361346927249603743066398351652324250054184092041305434651049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P04LogP4 * (q11EdgeS005G038082P04LogY ^ 2)) = q11EdgeS005G038082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P04LogY ^ 2) 4 q11EdgeS005G038082P04LogP4 q11EdgeS005G038082P04LogP5 q11EdgeS005G038082P04LogP4_exact hBridge19
theorem q11EdgeS005G038082P04LogP6_exact : (q11EdgeS005G038082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G038082P04LogP6 := by
  have hBridge1 : q11EdgeS005G038082P04LogP6 = N3.frac (6390923273783723808863293114551945776035223806618631341936026346182328016175082045056429271556524052920330869056807660959346601806640625) (3891206539481596448310475198164607536272477296765805804335527231370251776240260639387155827925905917662821397535621572757129752121296767925633005041) := by simp only [q11EdgeS005G038082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P04LogP5 = N3.frac (148355278454569653514772809804240856810379744210108948047680531488786415191327742729261739251084526650980478515625) (981153376161125690332161872098500117687779730269093964928826512361346927249603743066398351652324250054184092041305434651049) := by simp only [q11EdgeS005G038082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P04LogY = N3.frac (-207553614205) (1991469641347) := by simp only [q11EdgeS005G038082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-207553614205 : Int) * (-207553614205 : Int) * (3965951332406748811974409 : Int) = (43078502769557977782025 : Int) * 1991469641347 * 1991469641347 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) = N3.frac (43078502769557977782025) (3965951332406748811974409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P04LogY ^ 2) = (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) := pow_two q11EdgeS005G038082P04LogY
  have hBridge10 : (q11EdgeS005G038082P04LogY ^ 2) = N3.frac (43078502769557977782025) (3965951332406748811974409) := hBridge9.trans hBridge8
  have hInt11 : (981153376161125690332161872098500117687779730269093964928826512361346927249603743066398351652324250054184092041305434651049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3891206539481596448310475198164607536272477296765805804335527231370251776240260639387155827925905917662821397535621572757129752121296767925633005041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (148355278454569653514772809804240856810379744210108948047680531488786415191327742729261739251084526650980478515625 : Int) * (43078502769557977782025 : Int) * (3891206539481596448310475198164607536272477296765805804335527231370251776240260639387155827925905917662821397535621572757129752121296767925633005041 : Int) = (6390923273783723808863293114551945776035223806618631341936026346182328016175082045056429271556524052920330869056807660959346601806640625 : Int) * 981153376161125690332161872098500117687779730269093964928826512361346927249603743066398351652324250054184092041305434651049 * 3965951332406748811974409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P04LogP5 * (q11EdgeS005G038082P04LogY ^ 2)) = N3.frac (6390923273783723808863293114551945776035223806618631341936026346182328016175082045056429271556524052920330869056807660959346601806640625) (3891206539481596448310475198164607536272477296765805804335527231370251776240260639387155827925905917662821397535621572757129752121296767925633005041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3891206539481596448310475198164607536272477296765805804335527231370251776240260639387155827925905917662821397535621572757129752121296767925633005041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3891206539481596448310475198164607536272477296765805804335527231370251776240260639387155827925905917662821397535621572757129752121296767925633005041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6390923273783723808863293114551945776035223806618631341936026346182328016175082045056429271556524052920330869056807660959346601806640625 : Int) * 3891206539481596448310475198164607536272477296765805804335527231370251776240260639387155827925905917662821397535621572757129752121296767925633005041 = (6390923273783723808863293114551945776035223806618631341936026346182328016175082045056429271556524052920330869056807660959346601806640625 : Int) * 3891206539481596448310475198164607536272477296765805804335527231370251776240260639387155827925905917662821397535621572757129752121296767925633005041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P04LogP5 * (q11EdgeS005G038082P04LogY ^ 2)) = q11EdgeS005G038082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P04LogY ^ 2) 5 q11EdgeS005G038082P04LogP5 q11EdgeS005G038082P04LogP6 q11EdgeS005G038082P04LogP5_exact hBridge19
def q11EdgeS005G038082P04LogPositive : QI := ⟨((-14376274235 : Rat) / 68719476736), ((-230020387757 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G038082P04LogPositive_exact : logPos q11EdgeS005G038082P04LogArgument q11EdgeS005G038082P04LogK = q11EdgeS005G038082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G038082P04LogArgument q11EdgeS005G038082P04LogK q11EdgeS005G038082P04LogDown q11EdgeS005G038082P04LogUp q11EdgeS005G038082P04LogY q11EdgeS005G038082P04LogH0 q11EdgeS005G038082P04LogP6 q11EdgeS005G038082P04LogPositive
    q11EdgeS005G038082P04LogDown_exact q11EdgeS005G038082P04LogUp_exact q11EdgeS005G038082P04LogY_exact q11EdgeS005G038082P04LogH0_exact q11EdgeS005G038082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P04LogDown = N3.frac (891958013571) (1099511627776) := by simp only [q11EdgeS005G038082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082P04LogUp = N3.frac (222989503393) (274877906944) := by simp only [q11EdgeS005G038082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082P04LogY = N3.frac (-207553614205) (1991469641347) := by simp only [q11EdgeS005G038082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G038082P04LogH0 = N3.frac (97488187522255519612878016330940810862718288266534096385850623735278181193147130513866300268904949629255932306195005075044676) (97134184239951443342884025337751511651090193296640302527953824723773345797710770563573436813580100755364225112089238030453851) := by simp only [q11EdgeS005G038082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082P04LogP6 = N3.frac (6390923273783723808863293114551945776035223806618631341936026346182328016175082045056429271556524052920330869056807660959346601806640625) (3891206539481596448310475198164607536272477296765805804335527231370251776240260639387155827925905917662821397535621572757129752121296767925633005041) := by simp only [q11EdgeS005G038082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (891958013571 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G038082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1991469641347 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-207553614205 : Int) * 1 < (0 : Int) * 1991469641347 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G038082P04LogY) = N3.frac (207553614205) (1991469641347) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-207553614205) (1991469641347))
  have hInt18 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (97134184239951443342884025337751511651090193296640302527953824723773345797710770563573436813580100755364225112089238030453851 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (193439779050869520662748240683987663447203679046009166855409780764429806300285277867878597273836529750341317170326925734366443314604977297 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-207553614205 : Int) * (97488187522255519612878016330940810862718288266534096385850623735278181193147130513866300268904949629255932306195005075044676 : Int) * (193439779050869520662748240683987663447203679046009166855409780764429806300285277867878597273836529750341317170326925734366443314604977297 : Int) = (-20234025662538916969163094751277778662490504820470196053747125179510543667716546116477789488962985673165543555087594014843839755643222580 : Int) * 1991469641347 * 97134184239951443342884025337751511651090193296640302527953824723773345797710770563573436813580100755364225112089238030453851 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogH0) = N3.frac (-20234025662538916969163094751277778662490504820470196053747125179510543667716546116477789488962985673165543555087594014843839755643222580) (193439779050869520662748240683987663447203679046009166855409780764429806300285277867878597273836529750341317170326925734366443314604977297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (193439779050869520662748240683987663447203679046009166855409780764429806300285277867878597273836529750341317170326925734366443314604977297 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (193439779050869520662748240683987663447203679046009166855409780764429806300285277867878597273836529750341317170326925734366443314604977297 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-20234025662538916969163094751277778662490504820470196053747125179510543667716546116477789488962985673165543555087594014843839755643222580 : Int) * (193439779050869520662748240683987663447203679046009166855409780764429806300285277867878597273836529750341317170326925734366443314604977297 : Int) = (-40468051325077833938326189502555557324981009640940392107494250359021087335433092232955578977925971346331087110175188029687679511286445160 : Int) * 1 * 193439779050869520662748240683987663447203679046009166855409780764429806300285277867878597273836529750341317170326925734366443314604977297 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogH0)) = N3.frac (-40468051325077833938326189502555557324981009640940392107494250359021087335433092232955578977925971346331087110175188029687679511286445160) (193439779050869520662748240683987663447203679046009166855409780764429806300285277867878597273836529750341317170326925734366443314604977297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3891206539481596448310475198164607536272477296765805804335527231370251776240260639387155827925905917662821397535621572757129752121296767925633005041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7749219691588515874223851066992009722929563655457399368213523273107067192194281551622140118518004704738043841026381603155357253394141886861410653716946113030227 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (207553614205 : Int) * (6390923273783723808863293114551945776035223806618631341936026346182328016175082045056429271556524052920330869056807660959346601806640625 : Int) * (7749219691588515874223851066992009722929563655457399368213523273107067192194281551622140118518004704738043841026381603155357253394141886861410653716946113030227 : Int) = (1326459223580662602033085098683547425031294176449754935109311450046242683657965978513864548483511973130629356797169029491644664780253244288330078125 : Int) * 1991469641347 * 3891206539481596448310475198164607536272477296765805804335527231370251776240260639387155827925905917662821397535621572757129752121296767925633005041 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G038082P04LogY) * q11EdgeS005G038082P04LogP6) = N3.frac (1326459223580662602033085098683547425031294176449754935109311450046242683657965978513864548483511973130629356797169029491644664780253244288330078125) (7749219691588515874223851066992009722929563655457399368213523273107067192194281551622140118518004704738043841026381603155357253394141886861410653716946113030227) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1991469641347 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-207553614205 : Int) * (-207553614205 : Int) * (3965951332406748811974409 : Int) = (43078502769557977782025 : Int) * 1991469641347 * 1991469641347 := by decide +kernel
  have hBridge37 : (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) = N3.frac (43078502769557977782025) (3965951332406748811974409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G038082P04LogY ^ 2) = (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogY) := pow_two q11EdgeS005G038082P04LogY
  have hBridge39 : (q11EdgeS005G038082P04LogY ^ 2) = N3.frac (43078502769557977782025) (3965951332406748811974409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3965951332406748811974409 - (43078502769557977782025 : Int) * 1) * (3965951332406748811974409 : Int) = (3922872829637190834192384 : Int) * 1 * 3965951332406748811974409 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G038082P04LogY ^ 2)) = N3.frac (3922872829637190834192384) (3965951332406748811974409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7749219691588515874223851066992009722929563655457399368213523273107067192194281551622140118518004704738043841026381603155357253394141886861410653716946113030227 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3965951332406748811974409 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7665047004138156622339021642383503498837139149614235468745819581933936161479570430001386824383799830810748357906689137599553432647128849134246332404681410609152 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3922872829637190834192384 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1326459223580662602033085098683547425031294176449754935109311450046242683657965978513864548483511973130629356797169029491644664780253244288330078125 : Int) * 3965951332406748811974409 * (7665047004138156622339021642383503498837139149614235468745819581933936161479570430001386824383799830810748357906689137599553432647128849134246332404681410609152 : Int) = (1326459223580662602033085098683547425031294176449754935109311450046242683657965978513864548483511973130629356797169029491644664780253244288330078125 : Int) * 7749219691588515874223851066992009722929563655457399368213523273107067192194281551622140118518004704738043841026381603155357253394141886861410653716946113030227 * (3922872829637190834192384 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G038082P04LogY) * q11EdgeS005G038082P04LogP6) / ((1 : Rat) - (q11EdgeS005G038082P04LogY ^ 2))) = N3.frac (1326459223580662602033085098683547425031294176449754935109311450046242683657965978513864548483511973130629356797169029491644664780253244288330078125) (7665047004138156622339021642383503498837139149614235468745819581933936161479570430001386824383799830810748357906689137599553432647128849134246332404681410609152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7665047004138156622339021642383503498837139149614235468745819581933936161479570430001386824383799830810748357906689137599553432647128849134246332404681410609152 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3832523502069078311169510821191751749418569574807117734372909790966968080739785215000693412191899915405374178953344568799776716323564424567123166202340705304576 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1326459223580662602033085098683547425031294176449754935109311450046242683657965978513864548483511973130629356797169029491644664780253244288330078125 : Int) * (3832523502069078311169510821191751749418569574807117734372909790966968080739785215000693412191899915405374178953344568799776716323564424567123166202340705304576 : Int) = (1326459223580662602033085098683547425031294176449754935109311450046242683657965978513864548483511973130629356797169029491644664780253244288330078125 : Int) * 1 * 7665047004138156622339021642383503498837139149614235468745819581933936161479570430001386824383799830810748357906689137599553432647128849134246332404681410609152 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G038082P04LogY) * q11EdgeS005G038082P04LogP6) / ((1 : Rat) - (q11EdgeS005G038082P04LogY ^ 2)))) = N3.frac (1326459223580662602033085098683547425031294176449754935109311450046242683657965978513864548483511973130629356797169029491644664780253244288330078125) (3832523502069078311169510821191751749418569574807117734372909790966968080739785215000693412191899915405374178953344568799776716323564424567123166202340705304576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G038082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G038082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G038082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G038082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((222989503393 : Int) * 1099511627776 - (891958013571 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G038082P04LogUp - q11EdgeS005G038082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (891958013571 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (891958013571 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (891958013571 : Int) = (1 : Int) * 1099511627776 * (891958013571 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082P04LogUp - q11EdgeS005G038082P04LogDown) / q11EdgeS005G038082P04LogDown) = N3.frac (1) (891958013571) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (193439779050869520662748240683987663447203679046009166855409780764429806300285277867878597273836529750341317170326925734366443314604977297 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3832523502069078311169510821191751749418569574807117734372909790966968080739785215000693412191899915405374178953344568799776716323564424567123166202340705304576 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-40468051325077833938326189502555557324981009640940392107494250359021087335433092232955578977925971346331087110175188029687679511286445160 : Int) * 3832523502069078311169510821191751749418569574807117734372909790966968080739785215000693412191899915405374178953344568799776716323564424567123166202340705304576 - (1326459223580662602033085098683547425031294176449754935109311450046242683657965978513864548483511973130629356797169029491644664780253244288330078125 : Int) * 193439779050869520662748240683987663447203679046009166855409780764429806300285277867878597273836529750341317170326925734366443314604977297) * (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 : Int) = (-26458503168628965229178232907013686000037605732681235560285714839050486274165543740566336509545162769766158201956059578604236764678732139835634120310680710188365 : Int) * 193439779050869520662748240683987663447203679046009166855409780764429806300285277867878597273836529750341317170326925734366443314604977297 * 3832523502069078311169510821191751749418569574807117734372909790966968080739785215000693412191899915405374178953344568799776716323564424567123166202340705304576 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082P04LogY) * q11EdgeS005G038082P04LogP6) / ((1 : Rat) - (q11EdgeS005G038082P04LogY ^ 2))))) = N3.frac (-26458503168628965229178232907013686000037605732681235560285714839050486274165543740566336509545162769766158201956059578604236764678732139835634120310680710188365) (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G038082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-26458503168628965229178232907013686000037605732681235560285714839050486274165543740566336509545162769766158201956059578604236764678732139835634120310680710188365 : Int) * 1 + (0 : Int) * 126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008) * (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 : Int) = (-26458503168628965229178232907013686000037605732681235560285714839050486274165543740566336509545162769766158201956059578604236764678732139835634120310680710188365 : Int) * 126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082P04LogY) * q11EdgeS005G038082P04LogP6) / ((1 : Rat) - (q11EdgeS005G038082P04LogY ^ 2))))) + ((q11EdgeS005G038082P04LogK : Rat) * L2.lo)) = N3.frac (-26458503168628965229178232907013686000037605732681235560285714839050486274165543740566336509545162769766158201956059578604236764678732139835634120310680710188365) (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (193439779050869520662748240683987663447203679046009166855409780764429806300285277867878597273836529750341317170326925734366443314604977297 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3832523502069078311169510821191751749418569574807117734372909790966968080739785215000693412191899915405374178953344568799776716323564424567123166202340705304576 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-40468051325077833938326189502555557324981009640940392107494250359021087335433092232955578977925971346331087110175188029687679511286445160 : Int) * 3832523502069078311169510821191751749418569574807117734372909790966968080739785215000693412191899915405374178953344568799776716323564424567123166202340705304576 + (1326459223580662602033085098683547425031294176449754935109311450046242683657965978513864548483511973130629356797169029491644664780253244288330078125 : Int) * 193439779050869520662748240683987663447203679046009166855409780764429806300285277867878597273836529750341317170326925734366443314604977297) * (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 : Int) = (-26458503168541418920421909175279502383524491602629170144640031013333271718462491723444910754963247709566246411729438041055623608732283591960137406187650925032115 : Int) * 193439779050869520662748240683987663447203679046009166855409780764429806300285277867878597273836529750341317170326925734366443314604977297 * 3832523502069078311169510821191751749418569574807117734372909790966968080739785215000693412191899915405374178953344568799776716323564424567123166202340705304576 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P04LogY) * q11EdgeS005G038082P04LogP6) / ((1 : Rat) - (q11EdgeS005G038082P04LogY ^ 2))))) = N3.frac (-26458503168541418920421909175279502383524491602629170144640031013333271718462491723444910754963247709566246411729438041055623608732283591960137406187650925032115) (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (891958013571 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-26458503168541418920421909175279502383524491602629170144640031013333271718462491723444910754963247709566246411729438041055623608732283591960137406187650925032115 : Int) * 891958013571 + (1 : Int) * 126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008) * (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 : Int) = (-26458503168399626062861341621298113593897737266992144962917835412102732254942618716827764724215461267464574705834552152699934237825433517111528771879480261964467 : Int) * 126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 * 891958013571 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P04LogY) * q11EdgeS005G038082P04LogP6) / ((1 : Rat) - (q11EdgeS005G038082P04LogY ^ 2))))) + ((q11EdgeS005G038082P04LogUp - q11EdgeS005G038082P04LogDown) / q11EdgeS005G038082P04LogDown)) = N3.frac (-26458503168399626062861341621298113593897737266992144962917835412102732254942618716827764724215461267464574705834552152699934237825433517111528771879480261964467) (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G038082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-26458503168399626062861341621298113593897737266992144962917835412102732254942618716827764724215461267464574705834552152699934237825433517111528771879480261964467 : Int) * 1 + (0 : Int) * 126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008) * (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 : Int) = (-26458503168399626062861341621298113593897737266992144962917835412102732254942618716827764724215461267464574705834552152699934237825433517111528771879480261964467 : Int) * 126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P04LogY) * q11EdgeS005G038082P04LogP6) / ((1 : Rat) - (q11EdgeS005G038082P04LogY ^ 2))))) + ((q11EdgeS005G038082P04LogUp - q11EdgeS005G038082P04LogDown) / q11EdgeS005G038082P04LogDown)) + ((q11EdgeS005G038082P04LogK : Rat) * L2.hi)) = N3.frac (-26458503168399626062861341621298113593897737266992144962917835412102732254942618716827764724215461267464574705834552152699934237825433517111528771879480261964467) (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 : Nat) := by decide +kernel
  have hInt114 : (-230020387760 : Int) * 126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 ≤ (-26458503168628965229178232907013686000037605732681235560285714839050486274165543740566336509545162769766158201956059578604236764678732139835634120310680710188365 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-26458503168628965229178232907013686000037605732681235560285714839050486274165543740566336509545162769766158201956059578604236764678732139835634120310680710188365 : Int) * 1099511627776 < ((-230020387760 : Int)+1) * 126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082P04LogY) * q11EdgeS005G038082P04LogP6) / ((1 : Rat) - (q11EdgeS005G038082P04LogY ^ 2))))) + ((q11EdgeS005G038082P04LogK : Rat) * L2.lo))) = N3.frac (-230020387760) 1099511627776 := root129_rdn_cert (-230020387760 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 : Nat) := by decide +kernel
  have hInt118 : ((-230020387757 : Int)-1) * 126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 < (-26458503168399626062861341621298113593897737266992144962917835412102732254942618716827764724215461267464574705834552152699934237825433517111528771879480261964467 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-26458503168399626062861341621298113593897737266992144962917835412102732254942618716827764724215461267464574705834552152699934237825433517111528771879480261964467 : Int) * 1099511627776 ≤ (-230020387757 : Int) * 126473275568279584268593857099327807730812795968634885234306023101909946664412912095022882602332697208377347905460370770392631638677626010715064484677243275051008 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P04LogY) * q11EdgeS005G038082P04LogP6) / ((1 : Rat) - (q11EdgeS005G038082P04LogY ^ 2))))) + ((q11EdgeS005G038082P04LogUp - q11EdgeS005G038082P04LogDown) / q11EdgeS005G038082P04LogDown)) + ((q11EdgeS005G038082P04LogK : Rat) * L2.hi))) = N3.frac (-230020387757) 1099511627776 := root129_rup_cert (-230020387757 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G038082P04LogPositive.lo = N3.frac (-14376274235) (68719476736) := by simp only [q11EdgeS005G038082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G038082P04LogPositive.hi = N3.frac (-230020387757) (1099511627776) := by simp only [q11EdgeS005G038082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-230020387760 : Int) * 68719476736 = (-14376274235 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082P04LogY) * q11EdgeS005G038082P04LogP6) / ((1 : Rat) - (q11EdgeS005G038082P04LogY ^ 2))))) + ((q11EdgeS005G038082P04LogK : Rat) * L2.lo))) = q11EdgeS005G038082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-230020387757 : Int) * 1099511627776 = (-230020387757 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G038082P04LogY * q11EdgeS005G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P04LogY) * q11EdgeS005G038082P04LogP6) / ((1 : Rat) - (q11EdgeS005G038082P04LogY ^ 2))))) + ((q11EdgeS005G038082P04LogUp - q11EdgeS005G038082P04LogDown) / q11EdgeS005G038082P04LogDown)) + ((q11EdgeS005G038082P04LogK : Rat) * L2.hi))) = q11EdgeS005G038082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G038082P04LogValue : QI := ⟨((-14376274235 : Rat) / 68719476736), ((-230020387757 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G038082P04LogValue_exact : logI q11EdgeS005G038082P04LogArgument = q11EdgeS005G038082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G038082P04LogArgument q11EdgeS005G038082P04LogK q11EdgeS005G038082P04LogPositive q11EdgeS005G038082P04LogValue q11EdgeS005G038082P04LogK_exact q11EdgeS005G038082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P04LogArgument = N3.frac (690609271169529277727814483647113639748952089321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (851310165217739393686262233285359973758025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 851310165217739393686262233285359973758025000000 < (690609271169529277727814483647113639748952089321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G038082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082P04LogPositive.lo = N3.frac (-14376274235) (68719476736) := by simp only [q11EdgeS005G038082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G038082P04LogPositive.hi = N3.frac (-230020387757) (1099511627776) := by simp only [q11EdgeS005G038082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G038082P04LogValue.lo = N3.frac (-14376274235) (68719476736) := by simp only [q11EdgeS005G038082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G038082P04LogValue.hi = N3.frac (-230020387757) (1099511627776) := by simp only [q11EdgeS005G038082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-14376274235 : Int) * 68719476736 = (-14376274235 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082P04LogPositive.lo = q11EdgeS005G038082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-230020387757 : Int) * 1099511627776 = (-230020387757 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G038082P04LogPositive.hi = q11EdgeS005G038082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G038082P04AtanMagnitude : Rat := ((827387021033840975721389 : Rat) / 77717363531425000000000)
def q11EdgeS005G038082P04AtanReduced : Rat := ((77717363531425000000000 : Rat) / 827387021033840975721389)
def q11EdgeS005G038082P04AtanRatio : Rat := ((77717363531425000000000 : Rat) / 827387021033840975721389)
def q11EdgeS005G038082P04AtanDown : Rat := ((103278324061 : Rat) / 1099511627776)
def q11EdgeS005G038082P04AtanUp : Rat := ((51639162031 : Rat) / 549755813888)
def q11EdgeS005G038082P04AtanIndex : Nat := 0
theorem q11EdgeS005G038082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G038082P04AtanArgument = q11EdgeS005G038082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G038082P04AtanArgument = N3.frac (-827387021033840975721389) (77717363531425000000000) := by simp only [q11EdgeS005G038082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-827387021033840975721389 : Int) * 1 < (0 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G038082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G038082P04AtanArgument) = N3.frac (827387021033840975721389) (77717363531425000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-827387021033840975721389) (77717363531425000000000))
  have hBridge8 : q11EdgeS005G038082P04AtanMagnitude = N3.frac (827387021033840975721389) (77717363531425000000000) := by simp only [q11EdgeS005G038082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (827387021033840975721389 : Int) * 77717363531425000000000 = (827387021033840975721389 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G038082P04AtanArgument) = q11EdgeS005G038082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G038082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G038082P04AtanMagnitude = q11EdgeS005G038082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G038082P04AtanMagnitude = N3.frac (827387021033840975721389) (77717363531425000000000) := by simp only [q11EdgeS005G038082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 77717363531425000000000 < (827387021033840975721389 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G038082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (827387021033840975721389 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (827387021033840975721389 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 77717363531425000000000 * (827387021033840975721389 : Int) = (77717363531425000000000 : Int) * 1 * (827387021033840975721389 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G038082P04AtanMagnitude) = N3.frac (77717363531425000000000) (827387021033840975721389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G038082P04AtanReduced = N3.frac (77717363531425000000000) (827387021033840975721389) := by simp only [q11EdgeS005G038082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (827387021033840975721389 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (827387021033840975721389 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (77717363531425000000000 : Int) * 827387021033840975721389 = (77717363531425000000000 : Int) * 827387021033840975721389 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G038082P04AtanMagnitude) = q11EdgeS005G038082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G038082P04AtanIndex_exact : atIdx q11EdgeS005G038082P04AtanReduced = q11EdgeS005G038082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G038082P04AtanReduced = N3.frac (77717363531425000000000) (827387021033840975721389) := by simp only [q11EdgeS005G038082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (827387021033840975721389 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (77717363531425000000000 : Int) * 8 < (1 : Int) * 827387021033840975721389 := by decide +kernel
  have hBridge13 : q11EdgeS005G038082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G038082P04AtanIndex]
theorem q11EdgeS005G038082P04AtanRatio_exact : (q11EdgeS005G038082P04AtanReduced - (q11EdgeS005G038082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G038082P04AtanReduced * ((q11EdgeS005G038082P04AtanIndex : Rat) / 4)) = q11EdgeS005G038082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G038082P04AtanReduced = N3.frac (77717363531425000000000) (827387021033840975721389) := by simp only [q11EdgeS005G038082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G038082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G038082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G038082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G038082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (827387021033840975721389 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (827387021033840975721389 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((77717363531425000000000 : Int) * 1 - (0 : Int) * 827387021033840975721389) * (827387021033840975721389 : Int) = (77717363531425000000000 : Int) * 827387021033840975721389 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082P04AtanReduced - ((q11EdgeS005G038082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (77717363531425000000000) (827387021033840975721389) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (827387021033840975721389 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77717363531425000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 827387021033840975721389 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082P04AtanReduced * ((q11EdgeS005G038082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G038082P04AtanReduced * ((q11EdgeS005G038082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (827387021033840975721389 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (827387021033840975721389 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (77717363531425000000000 : Int) * 1 * (827387021033840975721389 : Int) = (77717363531425000000000 : Int) * 827387021033840975721389 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G038082P04AtanReduced - ((q11EdgeS005G038082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082P04AtanReduced * ((q11EdgeS005G038082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (77717363531425000000000) (827387021033840975721389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G038082P04AtanRatio = N3.frac (77717363531425000000000) (827387021033840975721389) := by simp only [q11EdgeS005G038082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (827387021033840975721389 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (827387021033840975721389 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (77717363531425000000000 : Int) * 827387021033840975721389 = (77717363531425000000000 : Int) * 827387021033840975721389 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G038082P04AtanReduced - ((q11EdgeS005G038082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082P04AtanReduced * ((q11EdgeS005G038082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G038082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G038082P04AtanDown_exact : rdn q11EdgeS005G038082P04AtanRatio = q11EdgeS005G038082P04AtanDown := by
  have hBridge1 : q11EdgeS005G038082P04AtanRatio = N3.frac (77717363531425000000000) (827387021033840975721389) := by simp only [q11EdgeS005G038082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (827387021033840975721389 : Nat) := by decide +kernel
  have hInt3 : (103278324061 : Int) * 827387021033840975721389 ≤ (77717363531425000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77717363531425000000000 : Int) * 1099511627776 < ((103278324061 : Int)+1) * 827387021033840975721389 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G038082P04AtanRatio) = N3.frac (103278324061) 1099511627776 := root129_rdn_cert (103278324061 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082P04AtanDown = N3.frac (103278324061) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (103278324061 : Int) * 1099511627776 = (103278324061 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G038082P04AtanRatio) = q11EdgeS005G038082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G038082P04AtanUp_exact : rup q11EdgeS005G038082P04AtanRatio = q11EdgeS005G038082P04AtanUp := by
  have hBridge1 : q11EdgeS005G038082P04AtanRatio = N3.frac (77717363531425000000000) (827387021033840975721389) := by simp only [q11EdgeS005G038082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (827387021033840975721389 : Nat) := by decide +kernel
  have hInt3 : ((103278324062 : Int)-1) * 827387021033840975721389 < (77717363531425000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77717363531425000000000 : Int) * 1099511627776 ≤ (103278324062 : Int) * 827387021033840975721389 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G038082P04AtanRatio) = N3.frac (103278324062) 1099511627776 := root129_rup_cert (103278324062 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082P04AtanUp = N3.frac (51639162031) (549755813888) := by simp only [q11EdgeS005G038082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (103278324062 : Int) * 549755813888 = (51639162031 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G038082P04AtanRatio) = q11EdgeS005G038082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G038082P04AtanH0 : Rat := ((811029048071436113978422404994752961728380702763814519773530605314327812597741185930750949429321389834496502672081619870343 : Rat) / (315 * 2 ^ 400))
def q11EdgeS005G038082P04AtanH1 : Rat := ((223098777421026409229758775111015444770264735187815369049128072055100749524056369348052865573035057 : Rat) / (315 * 2 ^ 320))
def q11EdgeS005G038082P04AtanH2 : Rat := ((110614640259538475415513862999052738407774012660894581106773040366823567063 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G038082P04AtanH3 : Rat := ((13063902033298419745809786050958241020216569985965 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G038082P04AtanH4 : Rat := ((1200198755070298230725677 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G038082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082P04AtanP1 : Rat := ((10666412220848931531721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G038082P04AtanP2 : Rat := ((113772349665075435728505068806790163229221841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G038082P04AtanP3 : Rat := ((1213542780862258469945020759244698713607627377008915929107037518361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G038082P04AtanP4 : Rat := ((12944147548312190612386431082571164644845421389326529330132751213014797979642818391429281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G038082P04AtanP5 : Rat := ((138067613597788885327939206686195029521494905747097374564431058185571292778425942524679580117727308857779722601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G038082P04AtanP6 : Rat := ((1472686080982903482134743547654973022319815166325607149613546516416828788403382138350095206203034951622409257033542775074881412126321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G038082P04AtanH6_exact : hsum (-q11EdgeS005G038082P04AtanDown ^ 2) 6 0 = q11EdgeS005G038082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G038082P04AtanDown = N3.frac (103278324061) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103278324061 : Int) * (103278324061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10666412220848931531721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P04AtanDown ^ 2) = (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) := pow_two q11EdgeS005G038082P04AtanDown
  have hBridge8 : (q11EdgeS005G038082P04AtanDown ^ 2) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P04AtanDown ^ 2)) = N3.frac (-10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G038082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G038082P04AtanH5_exact : hsum (-q11EdgeS005G038082P04AtanDown ^ 2) 5 1 = q11EdgeS005G038082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G038082P04AtanDown = N3.frac (103278324061) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103278324061 : Int) * (103278324061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10666412220848931531721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P04AtanDown ^ 2) = (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) := pow_two q11EdgeS005G038082P04AtanDown
  have hBridge8 : (q11EdgeS005G038082P04AtanDown ^ 2) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P04AtanDown ^ 2)) = N3.frac (-10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10666412220848931531721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P04AtanDown ^ 2)) * q11EdgeS005G038082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082P04AtanDown ^ 2)) * q11EdgeS005G038082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082P04AtanDown ^ 2)) * q11EdgeS005G038082P04AtanH6)) = q11EdgeS005G038082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P04AtanDown ^ 2) 5 0 q11EdgeS005G038082P04AtanH6 q11EdgeS005G038082P04AtanH5 q11EdgeS005G038082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_43c455b1d795905d : q11EdgeS005G038082P04AtanH4 = N3.frac (1200198755070298230725677) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G038082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P04AtanH4_exact : hsum (-q11EdgeS005G038082P04AtanDown ^ 2) 4 2 = q11EdgeS005G038082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G038082P04AtanDown = N3.frac (103278324061) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103278324061 : Int) * (103278324061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10666412220848931531721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P04AtanDown ^ 2) = (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) := pow_two q11EdgeS005G038082P04AtanDown
  have hBridge8 : (q11EdgeS005G038082P04AtanDown ^ 2) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P04AtanDown ^ 2)) = N3.frac (-10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P04AtanH4 = N3.frac (1200198755070298230725677) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_43c455b1d795905d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-10666412220848931531721 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-969673838258993775611 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P04AtanDown ^ 2)) * q11EdgeS005G038082P04AtanH5) = N3.frac (-969673838258993775611) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-969673838258993775611 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1200198755070298230725677 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082P04AtanDown ^ 2)) * q11EdgeS005G038082P04AtanH5)) = N3.frac (1200198755070298230725677) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1200198755070298230725677 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1200198755070298230725677 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082P04AtanDown ^ 2)) * q11EdgeS005G038082P04AtanH5)) = q11EdgeS005G038082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P04AtanDown ^ 2) 4 1 q11EdgeS005G038082P04AtanH5 q11EdgeS005G038082P04AtanH4 q11EdgeS005G038082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a4dbe6c9db59ee39 : q11EdgeS005G038082P04AtanH3 = N3.frac (13063902033298419745809786050958241020216569985965) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G038082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P04AtanH3_exact : hsum (-q11EdgeS005G038082P04AtanDown ^ 2) 3 3 = q11EdgeS005G038082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G038082P04AtanDown = N3.frac (103278324061) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103278324061 : Int) * (103278324061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10666412220848931531721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P04AtanDown ^ 2) = (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) := pow_two q11EdgeS005G038082P04AtanDown
  have hBridge8 : (q11EdgeS005G038082P04AtanDown ^ 2) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P04AtanDown ^ 2)) = N3.frac (-10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P04AtanH3 = N3.frac (13063902033298419745809786050958241020216569985965) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a4dbe6c9db59ee39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P04AtanH4 = N3.frac (1200198755070298230725677) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_43c455b1d795905d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-10666412220848931531721 : Int) * (1200198755070298230725677 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-12801814668529502574768206212615165240974700117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P04AtanDown ^ 2)) * q11EdgeS005G038082P04AtanH4) = N3.frac (-12801814668529502574768206212615165240974700117) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-12801814668529502574768206212615165240974700117 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13063902033298419745809786050958241020216569985965 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082P04AtanDown ^ 2)) * q11EdgeS005G038082P04AtanH4)) = N3.frac (13063902033298419745809786050958241020216569985965) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13063902033298419745809786050958241020216569985965 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13063902033298419745809786050958241020216569985965 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082P04AtanDown ^ 2)) * q11EdgeS005G038082P04AtanH4)) = q11EdgeS005G038082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P04AtanDown ^ 2) 3 2 q11EdgeS005G038082P04AtanH4 q11EdgeS005G038082P04AtanH3 q11EdgeS005G038082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_829b0d5a3bd28f7a : q11EdgeS005G038082P04AtanH2 = N3.frac (110614640259538475415513862999052738407774012660894581106773040366823567063) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G038082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P04AtanH2_exact : hsum (-q11EdgeS005G038082P04AtanDown ^ 2) 2 4 = q11EdgeS005G038082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G038082P04AtanDown = N3.frac (103278324061) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103278324061 : Int) * (103278324061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10666412220848931531721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P04AtanDown ^ 2) = (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) := pow_two q11EdgeS005G038082P04AtanDown
  have hBridge8 : (q11EdgeS005G038082P04AtanDown ^ 2) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P04AtanDown ^ 2)) = N3.frac (-10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P04AtanH2 = N3.frac (110614640259538475415513862999052738407774012660894581106773040366823567063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_829b0d5a3bd28f7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P04AtanH3 = N3.frac (13063902033298419745809786050958241020216569985965) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a4dbe6c9db59ee39
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-10666412220848931531721 : Int) * (13063902033298419745809786050958241020216569985965 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-139344964299947469646775909550225617871494568453882650977630062922295765 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P04AtanDown ^ 2)) * q11EdgeS005G038082P04AtanH3) = N3.frac (-139344964299947469646775909550225617871494568453882650977630062922295765) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-139344964299947469646775909550225617871494568453882650977630062922295765 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110614640259538475415513862999052738407774012660894581106773040366823567063 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082P04AtanDown ^ 2)) * q11EdgeS005G038082P04AtanH3)) = N3.frac (110614640259538475415513862999052738407774012660894581106773040366823567063) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110614640259538475415513862999052738407774012660894581106773040366823567063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110614640259538475415513862999052738407774012660894581106773040366823567063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082P04AtanDown ^ 2)) * q11EdgeS005G038082P04AtanH3)) = q11EdgeS005G038082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P04AtanDown ^ 2) 2 3 q11EdgeS005G038082P04AtanH3 q11EdgeS005G038082P04AtanH2 q11EdgeS005G038082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_20d0101c14b22a64 : q11EdgeS005G038082P04AtanH1 = N3.frac (223098777421026409229758775111015444770264735187815369049128072055100749524056369348052865573035057) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G038082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P04AtanH1_exact : hsum (-q11EdgeS005G038082P04AtanDown ^ 2) 1 5 = q11EdgeS005G038082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G038082P04AtanDown = N3.frac (103278324061) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103278324061 : Int) * (103278324061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10666412220848931531721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P04AtanDown ^ 2) = (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) := pow_two q11EdgeS005G038082P04AtanDown
  have hBridge8 : (q11EdgeS005G038082P04AtanDown ^ 2) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P04AtanDown ^ 2)) = N3.frac (-10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P04AtanH1 = N3.frac (223098777421026409229758775111015444770264735187815369049128072055100749524056369348052865573035057) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_20d0101c14b22a64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P04AtanH2 = N3.frac (110614640259538475415513862999052738407774012660894581106773040366823567063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_829b0d5a3bd28f7a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-10666412220848931531721 : Int) * (110614640259538475415513862999052738407774012660894581106773040366823567063 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-1179861350669149421718504036787527263019239659633171795311296766232321682910888404358153555305423 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P04AtanDown ^ 2)) * q11EdgeS005G038082P04AtanH2) = N3.frac (-1179861350669149421718504036787527263019239659633171795311296766232321682910888404358153555305423) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-1179861350669149421718504036787527263019239659633171795311296766232321682910888404358153555305423 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223098777421026409229758775111015444770264735187815369049128072055100749524056369348052865573035057 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082P04AtanDown ^ 2)) * q11EdgeS005G038082P04AtanH2)) = N3.frac (223098777421026409229758775111015444770264735187815369049128072055100749524056369348052865573035057) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223098777421026409229758775111015444770264735187815369049128072055100749524056369348052865573035057 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223098777421026409229758775111015444770264735187815369049128072055100749524056369348052865573035057 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082P04AtanDown ^ 2)) * q11EdgeS005G038082P04AtanH2)) = q11EdgeS005G038082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P04AtanDown ^ 2) 1 4 q11EdgeS005G038082P04AtanH2 q11EdgeS005G038082P04AtanH1 q11EdgeS005G038082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bf4dc3b3ccb0b882 : q11EdgeS005G038082P04AtanH0 = N3.frac (811029048071436113978422404994752961728380702763814519773530605314327812597741185930750949429321389834496502672081619870343) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G038082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P04AtanH0_exact : hsum (-q11EdgeS005G038082P04AtanDown ^ 2) 0 6 = q11EdgeS005G038082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G038082P04AtanDown = N3.frac (103278324061) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103278324061 : Int) * (103278324061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10666412220848931531721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P04AtanDown ^ 2) = (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) := pow_two q11EdgeS005G038082P04AtanDown
  have hBridge8 : (q11EdgeS005G038082P04AtanDown ^ 2) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P04AtanDown ^ 2)) = N3.frac (-10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P04AtanH0 = N3.frac (811029048071436113978422404994752961728380702763814519773530605314327812597741185930750949429321389834496502672081619870343) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf4dc3b3ccb0b882
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P04AtanH1 = N3.frac (223098777421026409229758775111015444770264735187815369049128072055100749524056369348052865573035057) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_20d0101c14b22a64
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-10666412220848931531721 : Int) * (223098777421026409229758775111015444770264735187815369049128072055100749524056369348052865573035057 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-2379663525940091763192134186195778685476621977390886768127091995976188337563790377587336853922027067812996499333840543097 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P04AtanDown ^ 2)) * q11EdgeS005G038082P04AtanH1) = N3.frac (-2379663525940091763192134186195778685476621977390886768127091995976188337563790377587336853922027067812996499333840543097) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-2379663525940091763192134186195778685476621977390886768127091995976188337563790377587336853922027067812996499333840543097 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (811029048071436113978422404994752961728380702763814519773530605314327812597741185930750949429321389834496502672081619870343 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082P04AtanDown ^ 2)) * q11EdgeS005G038082P04AtanH1)) = N3.frac (811029048071436113978422404994752961728380702763814519773530605314327812597741185930750949429321389834496502672081619870343) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (811029048071436113978422404994752961728380702763814519773530605314327812597741185930750949429321389834496502672081619870343 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (811029048071436113978422404994752961728380702763814519773530605314327812597741185930750949429321389834496502672081619870343 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082P04AtanDown ^ 2)) * q11EdgeS005G038082P04AtanH1)) = q11EdgeS005G038082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P04AtanDown ^ 2) 0 5 q11EdgeS005G038082P04AtanH1 q11EdgeS005G038082P04AtanH0 q11EdgeS005G038082P04AtanH1_exact hBridge33
theorem q11EdgeS005G038082P04AtanP0_exact : (q11EdgeS005G038082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G038082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G038082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bc472099981a8b5c : q11EdgeS005G038082P04AtanP1 = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G038082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P04AtanP1_exact : (q11EdgeS005G038082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G038082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G038082P04AtanP1 = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc472099981a8b5c
  have hBridge2 : q11EdgeS005G038082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P04AtanDown = N3.frac (103278324061) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103278324061 : Int) * (103278324061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10666412220848931531721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P04AtanDown ^ 2) = (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) := pow_two q11EdgeS005G038082P04AtanDown
  have hBridge10 : (q11EdgeS005G038082P04AtanDown ^ 2) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10666412220848931531721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10666412220848931531721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P04AtanP0 * (q11EdgeS005G038082P04AtanDown ^ 2)) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10666412220848931531721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10666412220848931531721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P04AtanP0 * (q11EdgeS005G038082P04AtanDown ^ 2)) = q11EdgeS005G038082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P04AtanDown ^ 2) 0 q11EdgeS005G038082P04AtanP0 q11EdgeS005G038082P04AtanP1 q11EdgeS005G038082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6a2d58e7484ddb68 : q11EdgeS005G038082P04AtanP2 = N3.frac (113772349665075435728505068806790163229221841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G038082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P04AtanP2_exact : (q11EdgeS005G038082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G038082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G038082P04AtanP2 = N3.frac (113772349665075435728505068806790163229221841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a2d58e7484ddb68
  have hBridge2 : q11EdgeS005G038082P04AtanP1 = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc472099981a8b5c
  have hBridge3 : q11EdgeS005G038082P04AtanDown = N3.frac (103278324061) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103278324061 : Int) * (103278324061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10666412220848931531721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P04AtanDown ^ 2) = (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) := pow_two q11EdgeS005G038082P04AtanDown
  have hBridge10 : (q11EdgeS005G038082P04AtanDown ^ 2) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10666412220848931531721 : Int) * (10666412220848931531721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (113772349665075435728505068806790163229221841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P04AtanP1 * (q11EdgeS005G038082P04AtanDown ^ 2)) = N3.frac (113772349665075435728505068806790163229221841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113772349665075435728505068806790163229221841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (113772349665075435728505068806790163229221841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P04AtanP1 * (q11EdgeS005G038082P04AtanDown ^ 2)) = q11EdgeS005G038082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P04AtanDown ^ 2) 1 q11EdgeS005G038082P04AtanP1 q11EdgeS005G038082P04AtanP2 q11EdgeS005G038082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_00a53bbeae6df52a : q11EdgeS005G038082P04AtanP3 = N3.frac (1213542780862258469945020759244698713607627377008915929107037518361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G038082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P04AtanP3_exact : (q11EdgeS005G038082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G038082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G038082P04AtanP3 = N3.frac (1213542780862258469945020759244698713607627377008915929107037518361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_00a53bbeae6df52a
  have hBridge2 : q11EdgeS005G038082P04AtanP2 = N3.frac (113772349665075435728505068806790163229221841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a2d58e7484ddb68
  have hBridge3 : q11EdgeS005G038082P04AtanDown = N3.frac (103278324061) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103278324061 : Int) * (103278324061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10666412220848931531721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P04AtanDown ^ 2) = (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) := pow_two q11EdgeS005G038082P04AtanDown
  have hBridge10 : (q11EdgeS005G038082P04AtanDown ^ 2) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113772349665075435728505068806790163229221841 : Int) * (10666412220848931531721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1213542780862258469945020759244698713607627377008915929107037518361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P04AtanP2 * (q11EdgeS005G038082P04AtanDown ^ 2)) = N3.frac (1213542780862258469945020759244698713607627377008915929107037518361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1213542780862258469945020759244698713607627377008915929107037518361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1213542780862258469945020759244698713607627377008915929107037518361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P04AtanP2 * (q11EdgeS005G038082P04AtanDown ^ 2)) = q11EdgeS005G038082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P04AtanDown ^ 2) 2 q11EdgeS005G038082P04AtanP2 q11EdgeS005G038082P04AtanP3 q11EdgeS005G038082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_70c63fdfff72ffc4 : q11EdgeS005G038082P04AtanP4 = N3.frac (12944147548312190612386431082571164644845421389326529330132751213014797979642818391429281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G038082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P04AtanP4_exact : (q11EdgeS005G038082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G038082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G038082P04AtanP4 = N3.frac (12944147548312190612386431082571164644845421389326529330132751213014797979642818391429281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_70c63fdfff72ffc4
  have hBridge2 : q11EdgeS005G038082P04AtanP3 = N3.frac (1213542780862258469945020759244698713607627377008915929107037518361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_00a53bbeae6df52a
  have hBridge3 : q11EdgeS005G038082P04AtanDown = N3.frac (103278324061) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103278324061 : Int) * (103278324061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10666412220848931531721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P04AtanDown ^ 2) = (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) := pow_two q11EdgeS005G038082P04AtanDown
  have hBridge10 : (q11EdgeS005G038082P04AtanDown ^ 2) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1213542780862258469945020759244698713607627377008915929107037518361 : Int) * (10666412220848931531721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12944147548312190612386431082571164644845421389326529330132751213014797979642818391429281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P04AtanP3 * (q11EdgeS005G038082P04AtanDown ^ 2)) = N3.frac (12944147548312190612386431082571164644845421389326529330132751213014797979642818391429281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12944147548312190612386431082571164644845421389326529330132751213014797979642818391429281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12944147548312190612386431082571164644845421389326529330132751213014797979642818391429281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P04AtanP3 * (q11EdgeS005G038082P04AtanDown ^ 2)) = q11EdgeS005G038082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P04AtanDown ^ 2) 3 q11EdgeS005G038082P04AtanP3 q11EdgeS005G038082P04AtanP4 q11EdgeS005G038082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ed93babb4b3a7524 : q11EdgeS005G038082P04AtanP5 = N3.frac (138067613597788885327939206686195029521494905747097374564431058185571292778425942524679580117727308857779722601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G038082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P04AtanP5_exact : (q11EdgeS005G038082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G038082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G038082P04AtanP5 = N3.frac (138067613597788885327939206686195029521494905747097374564431058185571292778425942524679580117727308857779722601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed93babb4b3a7524
  have hBridge2 : q11EdgeS005G038082P04AtanP4 = N3.frac (12944147548312190612386431082571164644845421389326529330132751213014797979642818391429281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_70c63fdfff72ffc4
  have hBridge3 : q11EdgeS005G038082P04AtanDown = N3.frac (103278324061) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103278324061 : Int) * (103278324061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10666412220848931531721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P04AtanDown ^ 2) = (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) := pow_two q11EdgeS005G038082P04AtanDown
  have hBridge10 : (q11EdgeS005G038082P04AtanDown ^ 2) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12944147548312190612386431082571164644845421389326529330132751213014797979642818391429281 : Int) * (10666412220848931531721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (138067613597788885327939206686195029521494905747097374564431058185571292778425942524679580117727308857779722601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P04AtanP4 * (q11EdgeS005G038082P04AtanDown ^ 2)) = N3.frac (138067613597788885327939206686195029521494905747097374564431058185571292778425942524679580117727308857779722601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138067613597788885327939206686195029521494905747097374564431058185571292778425942524679580117727308857779722601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (138067613597788885327939206686195029521494905747097374564431058185571292778425942524679580117727308857779722601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P04AtanP4 * (q11EdgeS005G038082P04AtanDown ^ 2)) = q11EdgeS005G038082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P04AtanDown ^ 2) 4 q11EdgeS005G038082P04AtanP4 q11EdgeS005G038082P04AtanP5 q11EdgeS005G038082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8db87139ad36010b : q11EdgeS005G038082P04AtanP6 = N3.frac (1472686080982903482134743547654973022319815166325607149613546516416828788403382138350095206203034951622409257033542775074881412126321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G038082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P04AtanP6_exact : (q11EdgeS005G038082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G038082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G038082P04AtanP6 = N3.frac (1472686080982903482134743547654973022319815166325607149613546516416828788403382138350095206203034951622409257033542775074881412126321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8db87139ad36010b
  have hBridge2 : q11EdgeS005G038082P04AtanP5 = N3.frac (138067613597788885327939206686195029521494905747097374564431058185571292778425942524679580117727308857779722601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed93babb4b3a7524
  have hBridge3 : q11EdgeS005G038082P04AtanDown = N3.frac (103278324061) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103278324061 : Int) * (103278324061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10666412220848931531721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P04AtanDown ^ 2) = (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanDown) := pow_two q11EdgeS005G038082P04AtanDown
  have hBridge10 : (q11EdgeS005G038082P04AtanDown ^ 2) = N3.frac (10666412220848931531721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (138067613597788885327939206686195029521494905747097374564431058185571292778425942524679580117727308857779722601 : Int) * (10666412220848931531721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1472686080982903482134743547654973022319815166325607149613546516416828788403382138350095206203034951622409257033542775074881412126321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P04AtanP5 * (q11EdgeS005G038082P04AtanDown ^ 2)) = N3.frac (1472686080982903482134743547654973022319815166325607149613546516416828788403382138350095206203034951622409257033542775074881412126321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1472686080982903482134743547654973022319815166325607149613546516416828788403382138350095206203034951622409257033542775074881412126321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1472686080982903482134743547654973022319815166325607149613546516416828788403382138350095206203034951622409257033542775074881412126321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P04AtanP5 * (q11EdgeS005G038082P04AtanDown ^ 2)) = q11EdgeS005G038082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P04AtanDown ^ 2) 5 q11EdgeS005G038082P04AtanP5 q11EdgeS005G038082P04AtanP6 q11EdgeS005G038082P04AtanP5_exact hBridge19
def q11EdgeS005G038082P04AtanSeries : QI := ⟨((1316402191395696258260869925229418966255742036177261881308296296135561915157553224640875705819391024748575657616261136780374339940676716179320601731341240823809 : Rat) / (4095 * 2 ^ 520)), ((1316402191408575639401110395545920623253699610832565326530248874160329593719083058698445133488325630609823814224650710307119710240224361606421605569113096130559 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G038082P04AtanShifted : QI := ⟨((1316402191395696258260869925229418966255742036177261881308296296135561915157553224640875705819391024748575657616261136780374339940676716179320601731341240823809 : Rat) / (4095 * 2 ^ 520)), ((1316402191408575639401110395545920623253699610832565326530248874160329593719083058698445133488325630609823814224650710307119710240224361606421605569113096130559 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G038082P04AtanPositive : QI := ⟨((396007493135500141932784238586981953131834678136403551330227686784860500890131627091796735301940205067750539673032050132516840649789588995960157198129545349235256250434437437 : Rat) / (78105926513671875 * 2 ^ 520)), ((396007493135745796634217779624772037473934531348491167455024524055787639556097768863513452564379324591654440981657485285206306006376387295964277837738290055346806135509630659 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS005G038082P04AtanValue : QI := ⟨((-1624132647469 : Rat) / 1099511627776), ((-1624132647467 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e4627e531c5899cb : q11EdgeS005G038082P04AtanSeries.lo = N3.frac (1316402191395696258260869925229418966255742036177261881308296296135561915157553224640875705819391024748575657616261136780374339940676716179320601731341240823809) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dabe0eda2317a163 : q11EdgeS005G038082P04AtanSeries.hi = N3.frac (1316402191408575639401110395545920623253699610832565326530248874160329593719083058698445133488325630609823814224650710307119710240224361606421605569113096130559) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P04AtanSeries_exact : atser q11EdgeS005G038082P04AtanRatio = q11EdgeS005G038082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G038082P04AtanRatio q11EdgeS005G038082P04AtanDown q11EdgeS005G038082P04AtanUp q11EdgeS005G038082P04AtanH0 q11EdgeS005G038082P04AtanP6 q11EdgeS005G038082P04AtanSeries
    q11EdgeS005G038082P04AtanDown_exact q11EdgeS005G038082P04AtanUp_exact q11EdgeS005G038082P04AtanH0_exact q11EdgeS005G038082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P04AtanDown = N3.frac (103278324061) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082P04AtanUp = N3.frac (51639162031) (549755813888) := by simp only [q11EdgeS005G038082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082P04AtanH0 = N3.frac (811029048071436113978422404994752961728380702763814519773530605314327812597741185930750949429321389834496502672081619870343) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf4dc3b3ccb0b882
  have hBridge7 : q11EdgeS005G038082P04AtanP6 = N3.frac (1472686080982903482134743547654973022319815166325607149613546516416828788403382138350095206203034951622409257033542775074881412126321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8db87139ad36010b
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (103278324061 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G038082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (103278324061 : Int) * (811029048071436113978422404994752961728380702763814519773530605314327812597741185930750949429321389834496502672081619870343 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (83761720849606126057122041104591081386023232880820154317667786185754636595854792437162550460244877514646040959738397954411101157222923 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanH0) = N3.frac (83761720849606126057122041104591081386023232880820154317667786185754636595854792437162550460244877514646040959738397954411101157222923) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (103278324061 : Int) * (1472686080982903482134743547654973022319815166325607149613546516416828788403382138350095206203034951622409257033542775074881412126321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (152096550311876395228597368181839100417358456729398669840366368037994900162678499272940268576439661095368640957476474271088836022727475305709581 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanP6) = N3.frac (152096550311876395228597368181839100417358456729398669840366368037994900162678499272940268576439661095368640957476474271088836022727475305709581) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (152096550311876395228597368181839100417358456729398669840366368037994900162678499272940268576439661095368640957476474271088836022727475305709581 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (152096550311876395228597368181839100417358456729398669840366368037994900162678499272940268576439661095368640957476474271088836022727475305709581 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanP6) / (13 : Rat)) = N3.frac (152096550311876395228597368181839100417358456729398669840366368037994900162678499272940268576439661095368640957476474271088836022727475305709581) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((83761720849606126057122041104591081386023232880820154317667786185754636595854792437162550460244877514646040959738397954411101157222923 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (152096550311876395228597368181839100417358456729398669840366368037994900162678499272940268576439661095368640957476474271088836022727475305709581 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1316402191395696258260869925229418966255742036177261881308296296135561915157553224640875705819391024748575657616261136780374339940676716179320601731341240823809 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanH0) - ((q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanP6) / (13 : Rat))) = N3.frac (1316402191395696258260869925229418966255742036177261881308296296135561915157553224640875705819391024748575657616261136780374339940676716179320601731341240823809) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((83761720849606126057122041104591081386023232880820154317667786185754636595854792437162550460244877514646040959738397954411101157222923 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (152096550311876395228597368181839100417358456729398669840366368037994900162678499272940268576439661095368640957476474271088836022727475305709581 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1316402191395792079087566407358412982597696594810524817136035817297561345969417161427978193273932977117778814602751219024177550119467502146014920040783837859839 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanH0) + ((q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanP6) / (13 : Rat))) = N3.frac (1316402191395792079087566407358412982597696594810524817136035817297561345969417161427978193273932977117778814602751219024177550119467502146014920040783837859839) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((51639162031 : Int) * 1099511627776 - (103278324061 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G038082P04AtanUp - q11EdgeS005G038082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((1316402191395792079087566407358412982597696594810524817136035817297561345969417161427978193273932977117778814602751219024177550119467502146014920040783837859839 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1316402191408575639401110395545920623253699610832565326530248874160329593719083058698445133488325630609823814224650710307119710240224361606421605569113096130559 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanH0) + ((q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G038082P04AtanUp - q11EdgeS005G038082P04AtanDown)) = N3.frac (1316402191408575639401110395545920623253699610832565326530248874160329593719083058698445133488325630609823814224650710307119710240224361606421605569113096130559) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G038082P04AtanSeries.lo = N3.frac (1316402191395696258260869925229418966255742036177261881308296296135561915157553224640875705819391024748575657616261136780374339940676716179320601731341240823809) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4627e531c5899cb
  have hBridge52 : q11EdgeS005G038082P04AtanSeries.hi = N3.frac (1316402191408575639401110395545920623253699610832565326530248874160329593719083058698445133488325630609823814224650710307119710240224361606421605569113096130559) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dabe0eda2317a163
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (1316402191395696258260869925229418966255742036177261881308296296135561915157553224640875705819391024748575657616261136780374339940676716179320601731341240823809 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1316402191395696258260869925229418966255742036177261881308296296135561915157553224640875705819391024748575657616261136780374339940676716179320601731341240823809 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanH0) - ((q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanP6) / (13 : Rat))) = q11EdgeS005G038082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (1316402191408575639401110395545920623253699610832565326530248874160329593719083058698445133488325630609823814224650710307119710240224361606421605569113096130559 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1316402191408575639401110395545920623253699610832565326530248874160329593719083058698445133488325630609823814224650710307119710240224361606421605569113096130559 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanH0) + ((q11EdgeS005G038082P04AtanDown * q11EdgeS005G038082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G038082P04AtanUp - q11EdgeS005G038082P04AtanDown)) = q11EdgeS005G038082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1f09779f8fce1e98 : q11EdgeS005G038082P04AtanShifted.lo = N3.frac (1316402191395696258260869925229418966255742036177261881308296296135561915157553224640875705819391024748575657616261136780374339940676716179320601731341240823809) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf1c7c6876c9e1d8 : q11EdgeS005G038082P04AtanShifted.hi = N3.frac (1316402191408575639401110395545920623253699610832565326530248874160329593719083058698445133488325630609823814224650710307119710240224361606421605569113096130559) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P04AtanShifted_exact : atanS q11EdgeS005G038082P04AtanReduced = q11EdgeS005G038082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G038082P04AtanReduced q11EdgeS005G038082P04AtanRatio q11EdgeS005G038082P04AtanIndex q11EdgeS005G038082P04AtanSeries q11EdgeS005G038082P04AtanShifted
    q11EdgeS005G038082P04AtanIndex_exact q11EdgeS005G038082P04AtanRatio_exact q11EdgeS005G038082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P04AtanSeries.lo = N3.frac (1316402191395696258260869925229418966255742036177261881308296296135561915157553224640875705819391024748575657616261136780374339940676716179320601731341240823809) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4627e531c5899cb
  have hBridge5 : q11EdgeS005G038082P04AtanSeries.hi = N3.frac (1316402191408575639401110395545920623253699610832565326530248874160329593719083058698445133488325630609823814224650710307119710240224361606421605569113096130559) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dabe0eda2317a163
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1316402191395696258260869925229418966255742036177261881308296296135561915157553224640875705819391024748575657616261136780374339940676716179320601731341240823809 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1316402191395696258260869925229418966255742036177261881308296296135561915157553224640875705819391024748575657616261136780374339940676716179320601731341240823809 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G038082P04AtanSeries.lo) = N3.frac (1316402191395696258260869925229418966255742036177261881308296296135561915157553224640875705819391024748575657616261136780374339940676716179320601731341240823809) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1316402191408575639401110395545920623253699610832565326530248874160329593719083058698445133488325630609823814224650710307119710240224361606421605569113096130559 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1316402191408575639401110395545920623253699610832565326530248874160329593719083058698445133488325630609823814224650710307119710240224361606421605569113096130559 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G038082P04AtanSeries.hi) = N3.frac (1316402191408575639401110395545920623253699610832565326530248874160329593719083058698445133488325630609823814224650710307119710240224361606421605569113096130559) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G038082P04AtanShifted.lo = N3.frac (1316402191395696258260869925229418966255742036177261881308296296135561915157553224640875705819391024748575657616261136780374339940676716179320601731341240823809) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f09779f8fce1e98
  have hBridge17 : q11EdgeS005G038082P04AtanShifted.hi = N3.frac (1316402191408575639401110395545920623253699610832565326530248874160329593719083058698445133488325630609823814224650710307119710240224361606421605569113096130559) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf1c7c6876c9e1d8
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (1316402191395696258260869925229418966255742036177261881308296296135561915157553224640875705819391024748575657616261136780374339940676716179320601731341240823809 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1316402191395696258260869925229418966255742036177261881308296296135561915157553224640875705819391024748575657616261136780374339940676716179320601731341240823809 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G038082P04AtanSeries.lo) = q11EdgeS005G038082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (1316402191408575639401110395545920623253699610832565326530248874160329593719083058698445133488325630609823814224650710307119710240224361606421605569113096130559 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1316402191408575639401110395545920623253699610832565326530248874160329593719083058698445133488325630609823814224650710307119710240224361606421605569113096130559 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G038082P04AtanSeries.hi) = q11EdgeS005G038082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G038082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_544b945bf690eb6a : q11EdgeS005G038082P04AtanPositive.lo = N3.frac (396007493135500141932784238586981953131834678136403551330227686784860500890131627091796735301940205067750539673032050132516840649789588995960157198129545349235256250434437437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8f199d99623a634 : q11EdgeS005G038082P04AtanPositive.hi = N3.frac (396007493135745796634217779624772037473934531348491167455024524055787639556097768863513452564379324591654440981657485285206306006376387295964277837738290055346806135509630659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P04AtanPositive_exact : atanP q11EdgeS005G038082P04AtanMagnitude = q11EdgeS005G038082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G038082P04AtanMagnitude q11EdgeS005G038082P04AtanReduced q11EdgeS005G038082P04AtanShifted q11EdgeS005G038082P04AtanPositive
    q11EdgeS005G038082P04AtanReduced_exact q11EdgeS005G038082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P04AtanMagnitude = N3.frac (827387021033840975721389) (77717363531425000000000) := by simp only [q11EdgeS005G038082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 77717363531425000000000 < (827387021033840975721389 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G038082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G038082P04AtanShifted.lo = N3.frac (1316402191395696258260869925229418966255742036177261881308296296135561915157553224640875705819391024748575657616261136780374339940676716179320601731341240823809) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f09779f8fce1e98
  have hBridge24 : q11EdgeS005G038082P04AtanShifted.hi = N3.frac (1316402191408575639401110395545920623253699610832565326530248874160329593719083058698445133488325630609823814224650710307119710240224361606421605569113096130559) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf1c7c6876c9e1d8
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1316402191408575639401110395545920623253699610832565326530248874160329593719083058698445133488325630609823814224650710307119710240224361606421605569113096130559 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (396007493135500141932784238586981953131834678136403551330227686784860500890131627091796735301940205067750539673032050132516840649789588995960157198129545349235256250434437437 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082P04AtanShifted.hi) = N3.frac (396007493135500141932784238586981953131834678136403551330227686784860500890131627091796735301940205067750539673032050132516840649789588995960157198129545349235256250434437437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1316402191395696258260869925229418966255742036177261881308296296135561915157553224640875705819391024748575657616261136780374339940676716179320601731341240823809 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (396007493135745796634217779624772037473934531348491167455024524055787639556097768863513452564379324591654440981657485285206306006376387295964277837738290055346806135509630659 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082P04AtanShifted.lo) = N3.frac (396007493135745796634217779624772037473934531348491167455024524055787639556097768863513452564379324591654440981657485285206306006376387295964277837738290055346806135509630659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G038082P04AtanPositive.lo = N3.frac (396007493135500141932784238586981953131834678136403551330227686784860500890131627091796735301940205067750539673032050132516840649789588995960157198129545349235256250434437437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_544b945bf690eb6a
  have hBridge46 : q11EdgeS005G038082P04AtanPositive.hi = N3.frac (396007493135745796634217779624772037473934531348491167455024524055787639556097768863513452564379324591654440981657485285206306006376387295964277837738290055346806135509630659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8f199d99623a634
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (396007493135500141932784238586981953131834678136403551330227686784860500890131627091796735301940205067750539673032050132516840649789588995960157198129545349235256250434437437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (396007493135500141932784238586981953131834678136403551330227686784860500890131627091796735301940205067750539673032050132516840649789588995960157198129545349235256250434437437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082P04AtanShifted.hi) = q11EdgeS005G038082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (396007493135745796634217779624772037473934531348491167455024524055787639556097768863513452564379324591654440981657485285206306006376387295964277837738290055346806135509630659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (396007493135745796634217779624772037473934531348491167455024524055787639556097768863513452564379324591654440981657485285206306006376387295964277837738290055346806135509630659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082P04AtanShifted.lo) = q11EdgeS005G038082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G038082P04AtanValue_exact : atanI q11EdgeS005G038082P04AtanArgument = q11EdgeS005G038082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G038082P04AtanArgument q11EdgeS005G038082P04AtanMagnitude q11EdgeS005G038082P04AtanPositive q11EdgeS005G038082P04AtanValue
    q11EdgeS005G038082P04AtanMagnitude_exact q11EdgeS005G038082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P04AtanArgument = N3.frac (-827387021033840975721389) (77717363531425000000000) := by simp only [q11EdgeS005G038082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-827387021033840975721389 : Int) * 1 < (0 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G038082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082P04AtanPositive.lo = N3.frac (396007493135500141932784238586981953131834678136403551330227686784860500890131627091796735301940205067750539673032050132516840649789588995960157198129545349235256250434437437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_544b945bf690eb6a
  have hBridge10 : q11EdgeS005G038082P04AtanPositive.hi = N3.frac (396007493135745796634217779624772037473934531348491167455024524055787639556097768863513452564379324591654440981657485285206306006376387295964277837738290055346806135509630659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8f199d99623a634
  have hBridge11 : (-q11EdgeS005G038082P04AtanPositive.hi) = N3.frac (-396007493135745796634217779624772037473934531348491167455024524055787639556097768863513452564379324591654440981657485285206306006376387295964277837738290055346806135509630659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (396007493135745796634217779624772037473934531348491167455024524055787639556097768863513452564379324591654440981657485285206306006376387295964277837738290055346806135509630659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt13 : (-1624132647469 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (-396007493135745796634217779624772037473934531348491167455024524055787639556097768863513452564379324591654440981657485285206306006376387295964277837738290055346806135509630659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9396297705876869010269063601111607800626363430209942483554477761912416237700715782601360493351537738019755818253426363730310779640074119677228433557327343101958798354415616 rfl
  have hInt14 : (-396007493135745796634217779624772037473934531348491167455024524055787639556097768863513452564379324591654440981657485285206306006376387295964277837738290055346806135509630659 : Int) * 1099511627776 < ((-1624132647469 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 258694393080817150143811172569068762765916620140717063775127085285160941687842130262338460068140012732637863611793743451924582531467939571390377976012567056898041201645584383 rfl
  have hBridge15 : (rdn (-q11EdgeS005G038082P04AtanPositive.hi)) = N3.frac (-1624132647469) 1099511627776 := root129_rdn_cert (-1624132647469 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G038082P04AtanPositive.lo) = N3.frac (-396007493135500141932784238586981953131834678136403551330227686784860500890131627091796735301940205067750539673032050132516840649789588995960157198129545349235256250434437437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (396007493135500141932784238586981953131834678136403551330227686784860500890131627091796735301940205067750539673032050132516840649789588995960157198129545349235256250434437437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((-1624132647467 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (-396007493135500141932784238586981953131834678136403551330227686784860500890131627091796735301940205067750539673032050132516840649789588995960157198129545349235256250434437437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11405807563202837000460792205470888387200344366078641278556670025340729434794264913256431759660657310970890198131415015986299738252332392298773604720382516353386477296549887 rfl
  have hInt19 : (-396007493135500141932784238586981953131834678136403551330227686784860500890131627091796735301940205067750539673032050132516840649789588995960157198129545349235256250434437437 : Int) * 1099511627776 ≤ (-1624132647467 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 256684883223491182153619443964709482179342639204848364980124893021732628490748581131683388801830893159686729231915754799668593572855681298768832804849511883646613522703450112 rfl
  have hBridge20 : (rup (-q11EdgeS005G038082P04AtanPositive.lo)) = N3.frac (-1624132647467) 1099511627776 := root129_rup_cert (-1624132647467 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G038082P04AtanValue.lo = N3.frac (-1624132647469) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G038082P04AtanValue.hi = N3.frac (-1624132647467) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1624132647469 : Int) * 1099511627776 = (-1624132647469 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G038082P04AtanPositive.hi)) = q11EdgeS005G038082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1624132647467 : Int) * 1099511627776 = (-1624132647467 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G038082P04AtanPositive.lo)) = q11EdgeS005G038082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G038082P04 : EV := ⟨⟨((476151453529 : Rat) / 549755813888), ((952302907061 : Rat) / 1099511627776)⟩, ⟨((-14376274235 : Rat) / 137438953472), ((-230020387757 : Rat) / 2199023255552)⟩, ⟨((-1624132647469 : Rat) / 1099511627776), ((-1624132647467 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G038082P04AtU_exact : edge q11EdgeS005G038082P04U q11EdgeS005G038082Y = q11EdgeS005G038082P04 := by
  refine q11Edge082_exact q11EdgeS005G038082P04U q11EdgeS005G038082Y q11EdgeS005G038082P04LogArgument q11EdgeS005G038082P04AtanArgument q11EdgeS005G038082P04LogValue q11EdgeS005G038082P04AtanValue q11EdgeS005G038082P04
    q11EdgeS005G038082P04LogArgument_exact q11EdgeS005G038082P04AtanArgument_exact q11EdgeS005G038082P04LogValue_exact q11EdgeS005G038082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P04U = N3.frac (-827387021033840975721389) (922664708991158604445000) := by simp only [q11EdgeS005G038082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (922664708991158604445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-827387021033840975721389 : Int) * 1 < (0 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G038082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (184532941798231720889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 184532941798231720889 ≤ (15543472706285000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G038082P04LogValue.lo = N3.frac (-14376274235) (68719476736) := by simp only [q11EdgeS005G038082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G038082P04LogValue.hi = N3.frac (-230020387757) (1099511627776) := by simp only [q11EdgeS005G038082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-14376274235 : Int) * (137438953472 : Int) = (-14376274235 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P04LogValue.lo) = N3.frac (-14376274235) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-230020387757 : Int) * (2199023255552 : Int) = (-230020387757 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P04LogValue.hi) = N3.frac (-230020387757) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G038082P04AtanValue.lo = N3.frac (-1624132647469) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G038082P04AtanValue.hi = N3.frac (-1624132647467) (1099511627776) := by simp only [q11EdgeS005G038082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-230020387757 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2429043643309 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P04LogValue.hi) - (1 : Rat)) = N3.frac (-2429043643309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-827387021033840975721389 : Int) * (-2429043643309 : Int) * (2028961152148676279931020918128640000 : Int) = (2009759183998621299448414151078036201 : Int) * 922664708991158604445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P04LogValue.hi) - (1 : Rat))) = N3.frac (2009759183998621299448414151078036201) (2028961152148676279931020918128640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15543472706285000000 : Int) * (-1624132647469 : Int) * (3170251800232306687392220184576 : Int) = (-394447835583137488838166640625 : Int) * 184532941798231720889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G038082Y * q11EdgeS005G038082P04AtanValue.lo) = N3.frac (-394447835583137488838166640625) (3170251800232306687392220184576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2009759183998621299448414151078036201 : Int) * 3170251800232306687392220184576 + (-394447835583137488838166640625 : Int) * 2028961152148676279931020918128640000) * (2028961152148676279931020918128640000 : Int) = (1757312569225413306591987501078036201 : Int) * 2028961152148676279931020918128640000 * 3170251800232306687392220184576 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P04AtanValue.lo)) = N3.frac (1757312569225413306591987501078036201) (2028961152148676279931020918128640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-14376274235 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-151815227707 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P04LogValue.lo) - (1 : Rat)) = N3.frac (-151815227707) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (9754620923791712884283754414080000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-827387021033840975721389 : Int) * (-151815227707 : Int) * (9754620923791712884283754414080000 : Int) = (9662303769236074329382286894255771 : Int) * 922664708991158604445000 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeS005G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P04LogValue.lo) - (1 : Rat))) = N3.frac (9662303769236074329382286894255771) (9754620923791712884283754414080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (15543472706285000000 : Int) * (-1624132647467 : Int) * (3170251800232306687392220184576 : Int) = (-394447835582651755316095234375 : Int) * 184532941798231720889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G038082Y * q11EdgeS005G038082P04AtanValue.hi) = N3.frac (-394447835582651755316095234375) (3170251800232306687392220184576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (9754620923791712884283754414080000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (126810072009292267495688807383040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((9662303769236074329382286894255771 : Int) * 3170251800232306687392220184576 + (-394447835582651755316095234375 : Int) * 9754620923791712884283754414080000) * (126810072009292267495688807383040000 : Int) = (109832035576762896069325920250325023 : Int) * 9754620923791712884283754414080000 * 3170251800232306687392220184576 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P04AtanValue.hi)) = N3.frac (109832035576762896069325920250325023) (126810072009292267495688807383040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2028961152148676279931020918128640000 : Nat) := by decide +kernel
  have hInt79 : (952302907058 : Int) * 2028961152148676279931020918128640000 ≤ (1757312569225413306591987501078036201 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1757312569225413306591987501078036201 : Int) * 1099511627776 < ((952302907058 : Int)+1) * 2028961152148676279931020918128640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P04AtanValue.lo))) = N3.frac (952302907058) 1099511627776 := root129_rdn_cert (952302907058 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (126810072009292267495688807383040000 : Nat) := by decide +kernel
  have hInt83 : ((952302907061 : Int)-1) * 126810072009292267495688807383040000 < (109832035576762896069325920250325023 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (109832035576762896069325920250325023 : Int) * 1099511627776 ≤ (952302907061 : Int) * 126810072009292267495688807383040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P04AtanValue.hi))) = N3.frac (952302907061) 1099511627776 := root129_rup_cert (952302907061 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G038082P04.g.lo = N3.frac (476151453529) (549755813888) := by simp only [q11EdgeS005G038082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (952302907058 : Int) * 549755813888 = (476151453529 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P04AtanValue.lo))) = q11EdgeS005G038082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G038082P04.g.hi = N3.frac (952302907061) (1099511627776) := by simp only [q11EdgeS005G038082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (952302907061 : Int) * 1099511627776 = (952302907061 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P04AtanValue.hi))) = q11EdgeS005G038082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G038082P04.l.lo = N3.frac (-14376274235) (137438953472) := by simp only [q11EdgeS005G038082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-14376274235 : Int) * 137438953472 = (-14376274235 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P04LogValue.lo) = q11EdgeS005G038082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G038082P04.l.hi = N3.frac (-230020387757) (2199023255552) := by simp only [q11EdgeS005G038082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-230020387757 : Int) * 2199023255552 = (-230020387757 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P04LogValue.hi) = q11EdgeS005G038082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G038082P04.a.lo = N3.frac (-1624132647469) (1099511627776) := by simp only [q11EdgeS005G038082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1624132647469 : Int) * 1099511627776 = (-1624132647469 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G038082P04AtanValue.lo = q11EdgeS005G038082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G038082P04.a.hi = N3.frac (-1624132647467) (1099511627776) := by simp only [q11EdgeS005G038082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1624132647467 : Int) * 1099511627776 = (-1624132647467 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G038082P04AtanValue.hi = q11EdgeS005G038082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G038082P04_exact : edge (q11EdgeS005G038082X - pinnedEdge 4) q11EdgeS005G038082Y = q11EdgeS005G038082P04 := by
  rw [q11EdgeS005G038082P04U_exact]
  exact q11EdgeS005G038082P04AtU_exact

end Li2Lean.P0.Q11Data
end
