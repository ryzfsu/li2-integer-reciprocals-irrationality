/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G002.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
import Li2Lean.P0.Q11CA.Contour.LiteralFacts
import Li2Lean.P0.Q11CA.Contour.LiteralGeneric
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
def q11EdgeS003G002082P05U : Rat := ((3805740546916856784517 : Rat) / 2522200012761552102500)
def q11EdgeS003G002082P05LogArgument : Rat := ((14774708827754154648064315215878852570923289 : Rat) / 6361492904374373588708212064822170506250000)
def q11EdgeS003G002082P05AtanArgument : Rat := ((3805740546916856784517 : Rat) / 539488384775000000000)
theorem q11EdgeS003G002082P05U_exact : q11EdgeS003G002082X - pinnedEdge 5 = q11EdgeS003G002082P05U := by
  have hBridge1 : q11EdgeS003G002082X = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2522200012761552102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025331116166429748409 : Int) * 32 - (28 : Int) * 5044400025523104205000) * (2522200012761552102500 : Int) = (3805740546916856784517 : Int) * 5044400025523104205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G002082X - pinnedEdge 5) = N3.frac (3805740546916856784517) (2522200012761552102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G002082P05U = N3.frac (3805740546916856784517) (2522200012761552102500) := rfl
  have hInt9 : (2522200012761552102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2522200012761552102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3805740546916856784517 : Int) * 2522200012761552102500 = (3805740546916856784517 : Int) * 2522200012761552102500 := rfl
  have hBridge12 : (q11EdgeS003G002082X - pinnedEdge 5) = q11EdgeS003G002082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G002082P05LogArgument_exact : q11EdgeS003G002082P05U ^ 2 + q11EdgeS003G002082Y ^ 2 = q11EdgeS003G002082P05LogArgument := by
  have hBridge1 : q11EdgeS003G002082P05U = N3.frac (3805740546916856784517) (2522200012761552102500) := rfl
  have hInt2 : (2522200012761552102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2522200012761552102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3805740546916856784517 : Int) * (3805740546916856784517 : Int) * (6361492904374373588708212064822170506250000 : Int) = (14483661110447016196263690215878852570923289 : Int) * 2522200012761552102500 * 2522200012761552102500 := rfl
  have hBridge6 : (q11EdgeS003G002082P05U * q11EdgeS003G002082P05U) = N3.frac (14483661110447016196263690215878852570923289) (6361492904374373588708212064822170506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P05U ^ 2) = (q11EdgeS003G002082P05U * q11EdgeS003G002082P05U) := pow_two q11EdgeS003G002082P05U
  have hBridge8 : (q11EdgeS003G002082P05U ^ 2) = N3.frac (14483661110447016196263690215878852570923289) (6361492904374373588708212064822170506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt10 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (215795353910000000 : Int) * (215795353910000000 : Int) * (1017838864699899774193313930371547281 : Int) = (46567634769142152288100000000000000 : Int) * 1008880005104620841 * 1008880005104620841 := rfl
  have hBridge14 : (q11EdgeS003G002082Y * q11EdgeS003G002082Y) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G002082Y ^ 2) = (q11EdgeS003G002082Y * q11EdgeS003G002082Y) := pow_two q11EdgeS003G002082Y
  have hBridge16 : (q11EdgeS003G002082Y ^ 2) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := hBridge15.trans hBridge14
  have hInt17 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14483661110447016196263690215878852570923289 : Int) * 1017838864699899774193313930371547281 + (46567634769142152288100000000000000 : Int) * 6361492904374373588708212064822170506250000) * (6361492904374373588708212064822170506250000 : Int) = (14774708827754154648064315215878852570923289 : Int) * 6361492904374373588708212064822170506250000 * 1017838864699899774193313930371547281 := rfl
  have hBridge21 : ((q11EdgeS003G002082P05U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = N3.frac (14774708827754154648064315215878852570923289) (6361492904374373588708212064822170506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G002082P05LogArgument = N3.frac (14774708827754154648064315215878852570923289) (6361492904374373588708212064822170506250000) := rfl
  have hInt23 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14774708827754154648064315215878852570923289 : Int) * 6361492904374373588708212064822170506250000 = (14774708827754154648064315215878852570923289 : Int) * 6361492904374373588708212064822170506250000 := rfl
  have hBridge26 : ((q11EdgeS003G002082P05U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = q11EdgeS003G002082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G002082P05AtanArgument_exact : q11EdgeS003G002082P05U / q11EdgeS003G002082Y = q11EdgeS003G002082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G002082P05U = N3.frac (3805740546916856784517) (2522200012761552102500) := rfl
  have hBridge2 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt3 : (2522200012761552102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (539488384775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215795353910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3805740546916856784517 : Int) * 1008880005104620841 * (539488384775000000000 : Int) = (3805740546916856784517 : Int) * 2522200012761552102500 * (215795353910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G002082P05U / q11EdgeS003G002082Y) = N3.frac (3805740546916856784517) (539488384775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G002082P05AtanArgument = N3.frac (3805740546916856784517) (539488384775000000000) := rfl
  have hInt10 : (539488384775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (539488384775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3805740546916856784517 : Int) * 539488384775000000000 = (3805740546916856784517 : Int) * 539488384775000000000 := rfl
  have hBridge13 : (q11EdgeS003G002082P05U / q11EdgeS003G002082Y) = q11EdgeS003G002082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G002082P05LogK : Int := 1
def q11EdgeS003G002082P05LogDown : Rat := ((638410055521 : Rat) / 549755813888)
def q11EdgeS003G002082P05LogUp : Rat := ((1276820111043 : Rat) / 1099511627776)
def q11EdgeS003G002082P05LogY : Rat := ((88654241633 : Rat) / 1188165869409)
theorem q11EdgeS003G002082P05LogK_exact : logRed q11EdgeS003G002082P05LogArgument = q11EdgeS003G002082P05LogK := by
  have hBridge1 : q11EdgeS003G002082P05LogArgument = N3.frac (14774708827754154648064315215878852570923289) (6361492904374373588708212064822170506250000) := rfl
  have hInt2 : (6361492904374373588708212064822170506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1374994864677247675630196205235557143096391 : Int) * 14774708827754154648064315215878852570923289 + (3193456169902223765924824145458125122265871 : Int) * 6361492904374373588708212064822170506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G002082P05LogArgument.num = (14774708827754154648064315215878852570923289 : Int) ∧ q11EdgeS003G002082P05LogArgument.den = (6361492904374373588708212064822170506250000 : Nat) := N3.canonical hInt2 (-1374994864677247675630196205235557143096391) (3193456169902223765924824145458125122265871) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14774708827754154648064315215878852570923289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14774708827754154648064315215878852570923289 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14774708827754154648064315215878852570923289 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6361492904374373588708212064822170506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6361492904374373588708212064822170506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6361492904374373588708212064822170506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12722985808748747177416424129644341012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14774708827754154648064315215878852570923289 : Int) * 1 * (12722985808748747177416424129644341012500000 : Int) = (14774708827754154648064315215878852570923289 : Int) * 6361492904374373588708212064822170506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G002082P05LogArgument / pow2z (1 : Int)) = N3.frac (14774708827754154648064315215878852570923289) (12722985808748747177416424129644341012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (12722985808748747177416424129644341012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12722985808748747177416424129644341012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14774708827754154648064315215878852570923289 : Int) * 3 ≤ (4 : Int) * 12722985808748747177416424129644341012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6567816751732524765472750870940806337230133 rfl
  have hBridge42 : (q11EdgeS003G002082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12722985808748747177416424129644341012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12722985808748747177416424129644341012499999 rfl
  have hInt45 : (2 : Int) * 12722985808748747177416424129644341012500000 ≤ (14774708827754154648064315215878852570923289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18878154865764969589360097388347875687769867 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G002082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G002082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G002082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14774708827754154648064315215878852570923289 : Int) - (Nat.log2 6361492904374373588708212064822170506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G002082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G002082P05LogDown_exact : rdn (q11EdgeS003G002082P05LogArgument / pow2z q11EdgeS003G002082P05LogK) = q11EdgeS003G002082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G002082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G002082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P05LogArgument = N3.frac (14774708827754154648064315215878852570923289) (6361492904374373588708212064822170506250000) := rfl
  have hInt10 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12722985808748747177416424129644341012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14774708827754154648064315215878852570923289 : Int) * 1 * (12722985808748747177416424129644341012500000 : Int) = (14774708827754154648064315215878852570923289 : Int) * 6361492904374373588708212064822170506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P05LogArgument / pow2z q11EdgeS003G002082P05LogK) = N3.frac (14774708827754154648064315215878852570923289) (12722985808748747177416424129644341012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12722985808748747177416424129644341012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1276820111042 : Int) * 12722985808748747177416424129644341012500000 ≤ (14774708827754154648064315215878852570923289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8041837292808898662666337123823265592675264 rfl
  have hInt18 : (14774708827754154648064315215878852570923289 : Int) * 1099511627776 < ((1276820111042 : Int)+1) * 12722985808748747177416424129644341012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4681148515939848514750087005821075419824735 rfl
  have hBridge19 : (rdn (q11EdgeS003G002082P05LogArgument / pow2z q11EdgeS003G002082P05LogK)) = N3.frac (1276820111042) 1099511627776 := root129_rdn_cert (1276820111042 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082P05LogDown = N3.frac (638410055521) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276820111042 : Int) * 549755813888 = (638410055521 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G002082P05LogArgument / pow2z q11EdgeS003G002082P05LogK)) = q11EdgeS003G002082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082P05LogUp_exact : rup (q11EdgeS003G002082P05LogArgument / pow2z q11EdgeS003G002082P05LogK) = q11EdgeS003G002082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G002082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G002082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P05LogArgument = N3.frac (14774708827754154648064315215878852570923289) (6361492904374373588708212064822170506250000) := rfl
  have hInt10 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12722985808748747177416424129644341012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14774708827754154648064315215878852570923289 : Int) * 1 * (12722985808748747177416424129644341012500000 : Int) = (14774708827754154648064315215878852570923289 : Int) * 6361492904374373588708212064822170506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P05LogArgument / pow2z q11EdgeS003G002082P05LogK) = N3.frac (14774708827754154648064315215878852570923289) (12722985808748747177416424129644341012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12722985808748747177416424129644341012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1276820111043 : Int)-1) * 12722985808748747177416424129644341012500000 < (14774708827754154648064315215878852570923289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8041837292808898662666337123823265592675263 rfl
  have hInt18 : (14774708827754154648064315215878852570923289 : Int) * 1099511627776 ≤ (1276820111043 : Int) * 12722985808748747177416424129644341012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4681148515939848514750087005821075419824736 rfl
  have hBridge19 : (rup (q11EdgeS003G002082P05LogArgument / pow2z q11EdgeS003G002082P05LogK)) = N3.frac (1276820111043) 1099511627776 := root129_rup_cert (1276820111043 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082P05LogUp = N3.frac (1276820111043) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276820111043 : Int) * 1099511627776 = (1276820111043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G002082P05LogArgument / pow2z q11EdgeS003G002082P05LogK)) = q11EdgeS003G002082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082P05LogY_exact : logCoordinate q11EdgeS003G002082P05LogDown = q11EdgeS003G002082P05LogY := by
  have hBridge1 : q11EdgeS003G002082P05LogDown = N3.frac (638410055521) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((638410055521 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (88654241633 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G002082P05LogDown - (1 : Rat)) = N3.frac (88654241633) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((638410055521 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1188165869409 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G002082P05LogDown + (1 : Rat)) = N3.frac (1188165869409) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88654241633 : Int) * 549755813888 * (1188165869409 : Int) = (88654241633 : Int) * 549755813888 * (1188165869409 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G002082P05LogDown - (1 : Rat)) / (q11EdgeS003G002082P05LogDown + (1 : Rat))) = N3.frac (88654241633) (1188165869409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G002082P05LogDown = ((q11EdgeS003G002082P05LogDown - (1 : Rat)) / (q11EdgeS003G002082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G002082P05LogDown = N3.frac (88654241633) (1188165869409) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G002082P05LogY = N3.frac (88654241633) (1188165869409) := rfl
  have hInt23 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88654241633 : Int) * 1188165869409 = (88654241633 : Int) * 1188165869409 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G002082P05LogDown = q11EdgeS003G002082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G002082P05LogH0 : Rat := ((720971512130668272251334510701424113801603976362788569565606023282725728416169914081089524159266440940746846796497382822404 : Rat) / 719631564243411143366322104766440879368977935696715861968178833415598596382258535958345877322037351860038702286753171634795)
def q11EdgeS003G002082P05LogH1 : Rat := ((170486058387689812108338283304817838166137389125794808769030648241068873156965705200731022174872281 : Rat) / 509748619312078680361838157561319381321034985727744501039904587005038816639137873181865301083825195)
def q11EdgeS003G002082P05LogH2 : Rat := ((72504172587795078952092507769980866874291039846306653258687527521804506144 : Rat) / 361078735010405861006429972624533439903020911137670670837240487915135663595)
def q11EdgeS003G002082P05LogH3 : Rat := ((7339470693473139418784396372340872188401649039165 : Rat) / 51153783624824246482924800327345044833703780181999)
def q11EdgeS003G002082P05LogH4 : Rat := ((577772430983281274691196 : Rat) / 5176373155170964420700697)
def q11EdgeS003G002082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082P05LogP1 : Rat := ((7859574559522350506689 : Rat) / 1411738133228444842009281)
def q11EdgeS003G002082P05LogP2 : Rat := ((61772912256690949987780097502140255033742721 : Rat) / 1993004556811334278555511701065391357157290136961)
def q11EdgeS003G002082P05LogP3 : Rat := ((485508809640294580066435471370958688801528762001854232106415560769 : Rat) / 2813600532548617098751402384087273557685877229644187045484990814923135041)
def q11EdgeS003G002082P05LogP4 : Rat := ((3815892688672838995473325882331282809697236482711705052479540170200056055806281220483841 : Rat) / 3972067163470742963858479149828462711592480408268138969142113664974328441343931479339210138315521)
def q11EdgeS003G002082P05LogP5 : Rat := ((29991293097760386322524376248124787532950201920328267401407469112596699660298660692160880250149678672086912449 : Rat) / 5607518682416190727529782634543695163914113784649733989362432468173495556225391189285812031080810533974327550286388350401)
def q11EdgeS003G002082P05LogP6 : Rat := ((235718804238335799364397602423788444858017440780862003652739516316277999920161299177947144738740293682129138243475920389780731871361 : Rat) / 7916347956757861746123465288270448428010122063138703381009779669535097283712267241423731699028878713269366718897931396955294316785205051922071681)
theorem q11EdgeS003G002082P05LogH6_exact : hsum (q11EdgeS003G002082P05LogY ^ 2) 6 0 = q11EdgeS003G002082P05LogH6 := by
  have hBridge1 : q11EdgeS003G002082P05LogY = N3.frac (88654241633) (1188165869409) := rfl
  have hInt2 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88654241633 : Int) * (88654241633 : Int) * (1411738133228444842009281 : Int) = (7859574559522350506689 : Int) * 1188165869409 * 1188165869409 := rfl
  have hBridge6 : (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) = N3.frac (7859574559522350506689) (1411738133228444842009281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P05LogY ^ 2) = (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) := pow_two q11EdgeS003G002082P05LogY
  have hBridge8 : (q11EdgeS003G002082P05LogY ^ 2) = N3.frac (7859574559522350506689) (1411738133228444842009281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G002082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G002082P05LogH5_exact : hsum (q11EdgeS003G002082P05LogY ^ 2) 5 1 = q11EdgeS003G002082P05LogH5 := by
  have hBridge1 : q11EdgeS003G002082P05LogY = N3.frac (88654241633) (1188165869409) := rfl
  have hInt2 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88654241633 : Int) * (88654241633 : Int) * (1411738133228444842009281 : Int) = (7859574559522350506689 : Int) * 1188165869409 * 1188165869409 := rfl
  have hBridge6 : (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) = N3.frac (7859574559522350506689) (1411738133228444842009281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P05LogY ^ 2) = (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) := pow_two q11EdgeS003G002082P05LogY
  have hBridge8 : (q11EdgeS003G002082P05LogY ^ 2) = N3.frac (7859574559522350506689) (1411738133228444842009281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7859574559522350506689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1411738133228444842009281 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G002082P05LogY ^ 2) * q11EdgeS003G002082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082P05LogY ^ 2) * q11EdgeS003G002082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082P05LogY ^ 2) * q11EdgeS003G002082P05LogH6)) = q11EdgeS003G002082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P05LogY ^ 2) 5 0 q11EdgeS003G002082P05LogH6 q11EdgeS003G002082P05LogH5 q11EdgeS003G002082P05LogH6_exact hBridge32
theorem q11EdgeS003G002082P05LogH4_exact : hsum (q11EdgeS003G002082P05LogY ^ 2) 4 2 = q11EdgeS003G002082P05LogH4 := by
  have hBridge1 : q11EdgeS003G002082P05LogY = N3.frac (88654241633) (1188165869409) := rfl
  have hInt2 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88654241633 : Int) * (88654241633 : Int) * (1411738133228444842009281 : Int) = (7859574559522350506689 : Int) * 1188165869409 * 1188165869409 := rfl
  have hBridge6 : (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) = N3.frac (7859574559522350506689) (1411738133228444842009281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P05LogY ^ 2) = (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) := pow_two q11EdgeS003G002082P05LogY
  have hBridge8 : (q11EdgeS003G002082P05LogY ^ 2) = N3.frac (7859574559522350506689) (1411738133228444842009281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P05LogH4 = N3.frac (577772430983281274691196) (5176373155170964420700697) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15529119465512893262102091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7859574559522350506689 : Int) * (1 : Int) * (15529119465512893262102091 : Int) = (7859574559522350506689 : Int) * 1411738133228444842009281 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G002082P05LogY ^ 2) * q11EdgeS003G002082P05LogH5) = N3.frac (7859574559522350506689) (15529119465512893262102091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15529119465512893262102091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5176373155170964420700697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15529119465512893262102091 + (7859574559522350506689 : Int) * 9) * (5176373155170964420700697 : Int) = (577772430983281274691196 : Int) * 9 * 15529119465512893262102091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082P05LogY ^ 2) * q11EdgeS003G002082P05LogH5)) = N3.frac (577772430983281274691196) (5176373155170964420700697) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5176373155170964420700697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5176373155170964420700697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (577772430983281274691196 : Int) * 5176373155170964420700697 = (577772430983281274691196 : Int) * 5176373155170964420700697 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082P05LogY ^ 2) * q11EdgeS003G002082P05LogH5)) = q11EdgeS003G002082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P05LogY ^ 2) 4 1 q11EdgeS003G002082P05LogH5 q11EdgeS003G002082P05LogH4 q11EdgeS003G002082P05LogH5_exact hBridge32
theorem q11EdgeS003G002082P05LogH3_exact : hsum (q11EdgeS003G002082P05LogY ^ 2) 3 3 = q11EdgeS003G002082P05LogH3 := by
  have hBridge1 : q11EdgeS003G002082P05LogY = N3.frac (88654241633) (1188165869409) := rfl
  have hInt2 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88654241633 : Int) * (88654241633 : Int) * (1411738133228444842009281 : Int) = (7859574559522350506689 : Int) * 1188165869409 * 1188165869409 := rfl
  have hBridge6 : (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) = N3.frac (7859574559522350506689) (1411738133228444842009281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P05LogY ^ 2) = (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) := pow_two q11EdgeS003G002082P05LogY
  have hBridge8 : (q11EdgeS003G002082P05LogY ^ 2) = N3.frac (7859574559522350506689) (1411738133228444842009281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P05LogH3 = N3.frac (7339470693473139418784396372340872188401649039165) (51153783624824246482924800327345044833703780181999) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P05LogH4 = N3.frac (577772430983281274691196) (5176373155170964420700697) := rfl
  have hInt19 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5176373155170964420700697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7307683374974892354703542903906434976243397168857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7859574559522350506689 : Int) * (577772430983281274691196 : Int) * (7307683374974892354703542903906434976243397168857 : Int) = (4541045499749580582979066919205316022607410044 : Int) * 1411738133228444842009281 * 5176373155170964420700697 := rfl
  have hBridge23 : ((q11EdgeS003G002082P05LogY ^ 2) * q11EdgeS003G002082P05LogH4) = N3.frac (4541045499749580582979066919205316022607410044) (7307683374974892354703542903906434976243397168857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7307683374974892354703542903906434976243397168857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51153783624824246482924800327345044833703780181999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7307683374974892354703542903906434976243397168857 + (4541045499749580582979066919205316022607410044 : Int) * 7) * (51153783624824246482924800327345044833703780181999 : Int) = (7339470693473139418784396372340872188401649039165 : Int) * 7 * 7307683374974892354703542903906434976243397168857 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082P05LogY ^ 2) * q11EdgeS003G002082P05LogH4)) = N3.frac (7339470693473139418784396372340872188401649039165) (51153783624824246482924800327345044833703780181999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51153783624824246482924800327345044833703780181999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51153783624824246482924800327345044833703780181999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7339470693473139418784396372340872188401649039165 : Int) * 51153783624824246482924800327345044833703780181999 = (7339470693473139418784396372340872188401649039165 : Int) * 51153783624824246482924800327345044833703780181999 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082P05LogY ^ 2) * q11EdgeS003G002082P05LogH4)) = q11EdgeS003G002082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P05LogY ^ 2) 3 2 q11EdgeS003G002082P05LogH4 q11EdgeS003G002082P05LogH3 q11EdgeS003G002082P05LogH4_exact hBridge32
theorem q11EdgeS003G002082P05LogH2_exact : hsum (q11EdgeS003G002082P05LogY ^ 2) 2 4 = q11EdgeS003G002082P05LogH2 := by
  have hBridge1 : q11EdgeS003G002082P05LogY = N3.frac (88654241633) (1188165869409) := rfl
  have hInt2 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88654241633 : Int) * (88654241633 : Int) * (1411738133228444842009281 : Int) = (7859574559522350506689 : Int) * 1188165869409 * 1188165869409 := rfl
  have hBridge6 : (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) = N3.frac (7859574559522350506689) (1411738133228444842009281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P05LogY ^ 2) = (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) := pow_two q11EdgeS003G002082P05LogY
  have hBridge8 : (q11EdgeS003G002082P05LogY ^ 2) = N3.frac (7859574559522350506689) (1411738133228444842009281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P05LogH2 = N3.frac (72504172587795078952092507769980866874291039846306653258687527521804506144) (361078735010405861006429972624533439903020911137670670837240487915135663595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P05LogH3 = N3.frac (7339470693473139418784396372340872188401649039165) (51153783624824246482924800327345044833703780181999) := rfl
  have hInt19 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51153783624824246482924800327345044833703780181999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72215747002081172201285994524906687980604182227534134167448097583027132719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7859574559522350506689 : Int) * (7339470693473139418784396372340872188401649039165 : Int) * (72215747002081172201285994524906687980604182227534134167448097583027132719 : Int) = (57685117142781350161302649014835778737371523754503818247885987755474685 : Int) * 1411738133228444842009281 * 51153783624824246482924800327345044833703780181999 := rfl
  have hBridge23 : ((q11EdgeS003G002082P05LogY ^ 2) * q11EdgeS003G002082P05LogH3) = N3.frac (57685117142781350161302649014835778737371523754503818247885987755474685) (72215747002081172201285994524906687980604182227534134167448097583027132719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72215747002081172201285994524906687980604182227534134167448097583027132719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (361078735010405861006429972624533439903020911137670670837240487915135663595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72215747002081172201285994524906687980604182227534134167448097583027132719 + (57685117142781350161302649014835778737371523754503818247885987755474685 : Int) * 5) * (361078735010405861006429972624533439903020911137670670837240487915135663595 : Int) = (72504172587795078952092507769980866874291039846306653258687527521804506144 : Int) * 5 * 72215747002081172201285994524906687980604182227534134167448097583027132719 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082P05LogY ^ 2) * q11EdgeS003G002082P05LogH3)) = N3.frac (72504172587795078952092507769980866874291039846306653258687527521804506144) (361078735010405861006429972624533439903020911137670670837240487915135663595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (361078735010405861006429972624533439903020911137670670837240487915135663595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (361078735010405861006429972624533439903020911137670670837240487915135663595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72504172587795078952092507769980866874291039846306653258687527521804506144 : Int) * 361078735010405861006429972624533439903020911137670670837240487915135663595 = (72504172587795078952092507769980866874291039846306653258687527521804506144 : Int) * 361078735010405861006429972624533439903020911137670670837240487915135663595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082P05LogY ^ 2) * q11EdgeS003G002082P05LogH3)) = q11EdgeS003G002082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P05LogY ^ 2) 2 3 q11EdgeS003G002082P05LogH3 q11EdgeS003G002082P05LogH2 q11EdgeS003G002082P05LogH3_exact hBridge32
theorem q11EdgeS003G002082P05LogH1_exact : hsum (q11EdgeS003G002082P05LogY ^ 2) 1 5 = q11EdgeS003G002082P05LogH1 := by
  have hBridge1 : q11EdgeS003G002082P05LogY = N3.frac (88654241633) (1188165869409) := rfl
  have hInt2 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88654241633 : Int) * (88654241633 : Int) * (1411738133228444842009281 : Int) = (7859574559522350506689 : Int) * 1188165869409 * 1188165869409 := rfl
  have hBridge6 : (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) = N3.frac (7859574559522350506689) (1411738133228444842009281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P05LogY ^ 2) = (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) := pow_two q11EdgeS003G002082P05LogY
  have hBridge8 : (q11EdgeS003G002082P05LogY ^ 2) = N3.frac (7859574559522350506689) (1411738133228444842009281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P05LogH1 = N3.frac (170486058387689812108338283304817838166137389125794808769030648241068873156965705200731022174872281) (509748619312078680361838157561319381321034985727744501039904587005038816639137873181865301083825195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P05LogH2 = N3.frac (72504172587795078952092507769980866874291039846306653258687527521804506144) (361078735010405861006429972624533439903020911137670670837240487915135663595) := rfl
  have hInt19 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (361078735010405861006429972624533439903020911137670670837240487915135663595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (509748619312078680361838157561319381321034985727744501039904587005038816639137873181865301083825195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7859574559522350506689 : Int) * (72504172587795078952092507769980866874291039846306653258687527521804506144 : Int) * (509748619312078680361838157561319381321034985727744501039904587005038816639137873181865301083825195 : Int) = (569851950330251987725564117711377725792393883213308422395785906055934277253080806775921813597216 : Int) * 1411738133228444842009281 * 361078735010405861006429972624533439903020911137670670837240487915135663595 := rfl
  have hBridge23 : ((q11EdgeS003G002082P05LogY ^ 2) * q11EdgeS003G002082P05LogH2) = N3.frac (569851950330251987725564117711377725792393883213308422395785906055934277253080806775921813597216) (509748619312078680361838157561319381321034985727744501039904587005038816639137873181865301083825195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (509748619312078680361838157561319381321034985727744501039904587005038816639137873181865301083825195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (509748619312078680361838157561319381321034985727744501039904587005038816639137873181865301083825195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 509748619312078680361838157561319381321034985727744501039904587005038816639137873181865301083825195 + (569851950330251987725564117711377725792393883213308422395785906055934277253080806775921813597216 : Int) * 3) * (509748619312078680361838157561319381321034985727744501039904587005038816639137873181865301083825195 : Int) = (170486058387689812108338283304817838166137389125794808769030648241068873156965705200731022174872281 : Int) * 3 * 509748619312078680361838157561319381321034985727744501039904587005038816639137873181865301083825195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082P05LogY ^ 2) * q11EdgeS003G002082P05LogH2)) = N3.frac (170486058387689812108338283304817838166137389125794808769030648241068873156965705200731022174872281) (509748619312078680361838157561319381321034985727744501039904587005038816639137873181865301083825195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (509748619312078680361838157561319381321034985727744501039904587005038816639137873181865301083825195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (509748619312078680361838157561319381321034985727744501039904587005038816639137873181865301083825195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170486058387689812108338283304817838166137389125794808769030648241068873156965705200731022174872281 : Int) * 509748619312078680361838157561319381321034985727744501039904587005038816639137873181865301083825195 = (170486058387689812108338283304817838166137389125794808769030648241068873156965705200731022174872281 : Int) * 509748619312078680361838157561319381321034985727744501039904587005038816639137873181865301083825195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082P05LogY ^ 2) * q11EdgeS003G002082P05LogH2)) = q11EdgeS003G002082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P05LogY ^ 2) 1 4 q11EdgeS003G002082P05LogH2 q11EdgeS003G002082P05LogH1 q11EdgeS003G002082P05LogH2_exact hBridge32
theorem q11EdgeS003G002082P05LogH0_exact : hsum (q11EdgeS003G002082P05LogY ^ 2) 0 6 = q11EdgeS003G002082P05LogH0 := by
  have hBridge1 : q11EdgeS003G002082P05LogY = N3.frac (88654241633) (1188165869409) := rfl
  have hInt2 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88654241633 : Int) * (88654241633 : Int) * (1411738133228444842009281 : Int) = (7859574559522350506689 : Int) * 1188165869409 * 1188165869409 := rfl
  have hBridge6 : (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) = N3.frac (7859574559522350506689) (1411738133228444842009281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P05LogY ^ 2) = (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) := pow_two q11EdgeS003G002082P05LogY
  have hBridge8 : (q11EdgeS003G002082P05LogY ^ 2) = N3.frac (7859574559522350506689) (1411738133228444842009281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P05LogH0 = N3.frac (720971512130668272251334510701424113801603976362788569565606023282725728416169914081089524159266440940746846796497382822404) (719631564243411143366322104766440879368977935696715861968178833415598596382258535958345877322037351860038702286753171634795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P05LogH1 = N3.frac (170486058387689812108338283304817838166137389125794808769030648241068873156965705200731022174872281) (509748619312078680361838157561319381321034985727744501039904587005038816639137873181865301083825195) := rfl
  have hInt19 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (509748619312078680361838157561319381321034985727744501039904587005038816639137873181865301083825195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (719631564243411143366322104766440879368977935696715861968178833415598596382258535958345877322037351860038702286753171634795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7859574559522350506689 : Int) * (170486058387689812108338283304817838166137389125794808769030648241068873156965705200731022174872281 : Int) * (719631564243411143366322104766440879368977935696715861968178833415598596382258535958345877322037351860038702286753171634795 : Int) = (1339947887257128885012405934983234432626040666072707597427189867127132033911378122743646837229089080708144509744211187609 : Int) * 1411738133228444842009281 * 509748619312078680361838157561319381321034985727744501039904587005038816639137873181865301083825195 := rfl
  have hBridge23 : ((q11EdgeS003G002082P05LogY ^ 2) * q11EdgeS003G002082P05LogH1) = N3.frac (1339947887257128885012405934983234432626040666072707597427189867127132033911378122743646837229089080708144509744211187609) (719631564243411143366322104766440879368977935696715861968178833415598596382258535958345877322037351860038702286753171634795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (719631564243411143366322104766440879368977935696715861968178833415598596382258535958345877322037351860038702286753171634795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (719631564243411143366322104766440879368977935696715861968178833415598596382258535958345877322037351860038702286753171634795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 719631564243411143366322104766440879368977935696715861968178833415598596382258535958345877322037351860038702286753171634795 + (1339947887257128885012405934983234432626040666072707597427189867127132033911378122743646837229089080708144509744211187609 : Int) * 1) * (719631564243411143366322104766440879368977935696715861968178833415598596382258535958345877322037351860038702286753171634795 : Int) = (720971512130668272251334510701424113801603976362788569565606023282725728416169914081089524159266440940746846796497382822404 : Int) * 1 * 719631564243411143366322104766440879368977935696715861968178833415598596382258535958345877322037351860038702286753171634795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082P05LogY ^ 2) * q11EdgeS003G002082P05LogH1)) = N3.frac (720971512130668272251334510701424113801603976362788569565606023282725728416169914081089524159266440940746846796497382822404) (719631564243411143366322104766440879368977935696715861968178833415598596382258535958345877322037351860038702286753171634795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (719631564243411143366322104766440879368977935696715861968178833415598596382258535958345877322037351860038702286753171634795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (719631564243411143366322104766440879368977935696715861968178833415598596382258535958345877322037351860038702286753171634795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (720971512130668272251334510701424113801603976362788569565606023282725728416169914081089524159266440940746846796497382822404 : Int) * 719631564243411143366322104766440879368977935696715861968178833415598596382258535958345877322037351860038702286753171634795 = (720971512130668272251334510701424113801603976362788569565606023282725728416169914081089524159266440940746846796497382822404 : Int) * 719631564243411143366322104766440879368977935696715861968178833415598596382258535958345877322037351860038702286753171634795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082P05LogY ^ 2) * q11EdgeS003G002082P05LogH1)) = q11EdgeS003G002082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P05LogY ^ 2) 0 5 q11EdgeS003G002082P05LogH1 q11EdgeS003G002082P05LogH0 q11EdgeS003G002082P05LogH1_exact hBridge32
theorem q11EdgeS003G002082P05LogP0_exact : (q11EdgeS003G002082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G002082P05LogP0 := by
  have hBridge1 : q11EdgeS003G002082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G002082P05LogP1_exact : (q11EdgeS003G002082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G002082P05LogP1 := by
  have hBridge1 : q11EdgeS003G002082P05LogP1 = N3.frac (7859574559522350506689) (1411738133228444842009281) := rfl
  have hBridge2 : q11EdgeS003G002082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082P05LogY = N3.frac (88654241633) (1188165869409) := rfl
  have hInt4 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88654241633 : Int) * (88654241633 : Int) * (1411738133228444842009281 : Int) = (7859574559522350506689 : Int) * 1188165869409 * 1188165869409 := rfl
  have hBridge8 : (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) = N3.frac (7859574559522350506689) (1411738133228444842009281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P05LogY ^ 2) = (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) := pow_two q11EdgeS003G002082P05LogY
  have hBridge10 : (q11EdgeS003G002082P05LogY ^ 2) = N3.frac (7859574559522350506689) (1411738133228444842009281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7859574559522350506689 : Int) * (1411738133228444842009281 : Int) = (7859574559522350506689 : Int) * 1 * 1411738133228444842009281 := rfl
  have hBridge15 : (q11EdgeS003G002082P05LogP0 * (q11EdgeS003G002082P05LogY ^ 2)) = N3.frac (7859574559522350506689) (1411738133228444842009281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7859574559522350506689 : Int) * 1411738133228444842009281 = (7859574559522350506689 : Int) * 1411738133228444842009281 := rfl
  have hBridge19 : (q11EdgeS003G002082P05LogP0 * (q11EdgeS003G002082P05LogY ^ 2)) = q11EdgeS003G002082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P05LogY ^ 2) 0 q11EdgeS003G002082P05LogP0 q11EdgeS003G002082P05LogP1 q11EdgeS003G002082P05LogP0_exact hBridge19
theorem q11EdgeS003G002082P05LogP2_exact : (q11EdgeS003G002082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G002082P05LogP2 := by
  have hBridge1 : q11EdgeS003G002082P05LogP2 = N3.frac (61772912256690949987780097502140255033742721) (1993004556811334278555511701065391357157290136961) := rfl
  have hBridge2 : q11EdgeS003G002082P05LogP1 = N3.frac (7859574559522350506689) (1411738133228444842009281) := rfl
  have hBridge3 : q11EdgeS003G002082P05LogY = N3.frac (88654241633) (1188165869409) := rfl
  have hInt4 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88654241633 : Int) * (88654241633 : Int) * (1411738133228444842009281 : Int) = (7859574559522350506689 : Int) * 1188165869409 * 1188165869409 := rfl
  have hBridge8 : (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) = N3.frac (7859574559522350506689) (1411738133228444842009281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P05LogY ^ 2) = (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) := pow_two q11EdgeS003G002082P05LogY
  have hBridge10 : (q11EdgeS003G002082P05LogY ^ 2) = N3.frac (7859574559522350506689) (1411738133228444842009281) := hBridge9.trans hBridge8
  have hInt11 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1993004556811334278555511701065391357157290136961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7859574559522350506689 : Int) * (7859574559522350506689 : Int) * (1993004556811334278555511701065391357157290136961 : Int) = (61772912256690949987780097502140255033742721 : Int) * 1411738133228444842009281 * 1411738133228444842009281 := rfl
  have hBridge15 : (q11EdgeS003G002082P05LogP1 * (q11EdgeS003G002082P05LogY ^ 2)) = N3.frac (61772912256690949987780097502140255033742721) (1993004556811334278555511701065391357157290136961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1993004556811334278555511701065391357157290136961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1993004556811334278555511701065391357157290136961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61772912256690949987780097502140255033742721 : Int) * 1993004556811334278555511701065391357157290136961 = (61772912256690949987780097502140255033742721 : Int) * 1993004556811334278555511701065391357157290136961 := rfl
  have hBridge19 : (q11EdgeS003G002082P05LogP1 * (q11EdgeS003G002082P05LogY ^ 2)) = q11EdgeS003G002082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P05LogY ^ 2) 1 q11EdgeS003G002082P05LogP1 q11EdgeS003G002082P05LogP2 q11EdgeS003G002082P05LogP1_exact hBridge19
theorem q11EdgeS003G002082P05LogP3_exact : (q11EdgeS003G002082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G002082P05LogP3 := by
  have hBridge1 : q11EdgeS003G002082P05LogP3 = N3.frac (485508809640294580066435471370958688801528762001854232106415560769) (2813600532548617098751402384087273557685877229644187045484990814923135041) := rfl
  have hBridge2 : q11EdgeS003G002082P05LogP2 = N3.frac (61772912256690949987780097502140255033742721) (1993004556811334278555511701065391357157290136961) := rfl
  have hBridge3 : q11EdgeS003G002082P05LogY = N3.frac (88654241633) (1188165869409) := rfl
  have hInt4 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88654241633 : Int) * (88654241633 : Int) * (1411738133228444842009281 : Int) = (7859574559522350506689 : Int) * 1188165869409 * 1188165869409 := rfl
  have hBridge8 : (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) = N3.frac (7859574559522350506689) (1411738133228444842009281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P05LogY ^ 2) = (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) := pow_two q11EdgeS003G002082P05LogY
  have hBridge10 : (q11EdgeS003G002082P05LogY ^ 2) = N3.frac (7859574559522350506689) (1411738133228444842009281) := hBridge9.trans hBridge8
  have hInt11 : (1993004556811334278555511701065391357157290136961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2813600532548617098751402384087273557685877229644187045484990814923135041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61772912256690949987780097502140255033742721 : Int) * (7859574559522350506689 : Int) * (2813600532548617098751402384087273557685877229644187045484990814923135041 : Int) = (485508809640294580066435471370958688801528762001854232106415560769 : Int) * 1993004556811334278555511701065391357157290136961 * 1411738133228444842009281 := rfl
  have hBridge15 : (q11EdgeS003G002082P05LogP2 * (q11EdgeS003G002082P05LogY ^ 2)) = N3.frac (485508809640294580066435471370958688801528762001854232106415560769) (2813600532548617098751402384087273557685877229644187045484990814923135041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2813600532548617098751402384087273557685877229644187045484990814923135041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2813600532548617098751402384087273557685877229644187045484990814923135041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (485508809640294580066435471370958688801528762001854232106415560769 : Int) * 2813600532548617098751402384087273557685877229644187045484990814923135041 = (485508809640294580066435471370958688801528762001854232106415560769 : Int) * 2813600532548617098751402384087273557685877229644187045484990814923135041 := rfl
  have hBridge19 : (q11EdgeS003G002082P05LogP2 * (q11EdgeS003G002082P05LogY ^ 2)) = q11EdgeS003G002082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P05LogY ^ 2) 2 q11EdgeS003G002082P05LogP2 q11EdgeS003G002082P05LogP3 q11EdgeS003G002082P05LogP2_exact hBridge19
theorem q11EdgeS003G002082P05LogP4_exact : (q11EdgeS003G002082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G002082P05LogP4 := by
  have hBridge1 : q11EdgeS003G002082P05LogP4 = N3.frac (3815892688672838995473325882331282809697236482711705052479540170200056055806281220483841) (3972067163470742963858479149828462711592480408268138969142113664974328441343931479339210138315521) := rfl
  have hBridge2 : q11EdgeS003G002082P05LogP3 = N3.frac (485508809640294580066435471370958688801528762001854232106415560769) (2813600532548617098751402384087273557685877229644187045484990814923135041) := rfl
  have hBridge3 : q11EdgeS003G002082P05LogY = N3.frac (88654241633) (1188165869409) := rfl
  have hInt4 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88654241633 : Int) * (88654241633 : Int) * (1411738133228444842009281 : Int) = (7859574559522350506689 : Int) * 1188165869409 * 1188165869409 := rfl
  have hBridge8 : (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) = N3.frac (7859574559522350506689) (1411738133228444842009281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P05LogY ^ 2) = (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) := pow_two q11EdgeS003G002082P05LogY
  have hBridge10 : (q11EdgeS003G002082P05LogY ^ 2) = N3.frac (7859574559522350506689) (1411738133228444842009281) := hBridge9.trans hBridge8
  have hInt11 : (2813600532548617098751402384087273557685877229644187045484990814923135041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3972067163470742963858479149828462711592480408268138969142113664974328441343931479339210138315521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (485508809640294580066435471370958688801528762001854232106415560769 : Int) * (7859574559522350506689 : Int) * (3972067163470742963858479149828462711592480408268138969142113664974328441343931479339210138315521 : Int) = (3815892688672838995473325882331282809697236482711705052479540170200056055806281220483841 : Int) * 2813600532548617098751402384087273557685877229644187045484990814923135041 * 1411738133228444842009281 := rfl
  have hBridge15 : (q11EdgeS003G002082P05LogP3 * (q11EdgeS003G002082P05LogY ^ 2)) = N3.frac (3815892688672838995473325882331282809697236482711705052479540170200056055806281220483841) (3972067163470742963858479149828462711592480408268138969142113664974328441343931479339210138315521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3972067163470742963858479149828462711592480408268138969142113664974328441343931479339210138315521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3972067163470742963858479149828462711592480408268138969142113664974328441343931479339210138315521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3815892688672838995473325882331282809697236482711705052479540170200056055806281220483841 : Int) * 3972067163470742963858479149828462711592480408268138969142113664974328441343931479339210138315521 = (3815892688672838995473325882331282809697236482711705052479540170200056055806281220483841 : Int) * 3972067163470742963858479149828462711592480408268138969142113664974328441343931479339210138315521 := rfl
  have hBridge19 : (q11EdgeS003G002082P05LogP3 * (q11EdgeS003G002082P05LogY ^ 2)) = q11EdgeS003G002082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P05LogY ^ 2) 3 q11EdgeS003G002082P05LogP3 q11EdgeS003G002082P05LogP4 q11EdgeS003G002082P05LogP3_exact hBridge19
theorem q11EdgeS003G002082P05LogP5_exact : (q11EdgeS003G002082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G002082P05LogP5 := by
  have hBridge1 : q11EdgeS003G002082P05LogP5 = N3.frac (29991293097760386322524376248124787532950201920328267401407469112596699660298660692160880250149678672086912449) (5607518682416190727529782634543695163914113784649733989362432468173495556225391189285812031080810533974327550286388350401) := rfl
  have hBridge2 : q11EdgeS003G002082P05LogP4 = N3.frac (3815892688672838995473325882331282809697236482711705052479540170200056055806281220483841) (3972067163470742963858479149828462711592480408268138969142113664974328441343931479339210138315521) := rfl
  have hBridge3 : q11EdgeS003G002082P05LogY = N3.frac (88654241633) (1188165869409) := rfl
  have hInt4 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88654241633 : Int) * (88654241633 : Int) * (1411738133228444842009281 : Int) = (7859574559522350506689 : Int) * 1188165869409 * 1188165869409 := rfl
  have hBridge8 : (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) = N3.frac (7859574559522350506689) (1411738133228444842009281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P05LogY ^ 2) = (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) := pow_two q11EdgeS003G002082P05LogY
  have hBridge10 : (q11EdgeS003G002082P05LogY ^ 2) = N3.frac (7859574559522350506689) (1411738133228444842009281) := hBridge9.trans hBridge8
  have hInt11 : (3972067163470742963858479149828462711592480408268138969142113664974328441343931479339210138315521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5607518682416190727529782634543695163914113784649733989362432468173495556225391189285812031080810533974327550286388350401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3815892688672838995473325882331282809697236482711705052479540170200056055806281220483841 : Int) * (7859574559522350506689 : Int) * (5607518682416190727529782634543695163914113784649733989362432468173495556225391189285812031080810533974327550286388350401 : Int) = (29991293097760386322524376248124787532950201920328267401407469112596699660298660692160880250149678672086912449 : Int) * 3972067163470742963858479149828462711592480408268138969142113664974328441343931479339210138315521 * 1411738133228444842009281 := rfl
  have hBridge15 : (q11EdgeS003G002082P05LogP4 * (q11EdgeS003G002082P05LogY ^ 2)) = N3.frac (29991293097760386322524376248124787532950201920328267401407469112596699660298660692160880250149678672086912449) (5607518682416190727529782634543695163914113784649733989362432468173495556225391189285812031080810533974327550286388350401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5607518682416190727529782634543695163914113784649733989362432468173495556225391189285812031080810533974327550286388350401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5607518682416190727529782634543695163914113784649733989362432468173495556225391189285812031080810533974327550286388350401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29991293097760386322524376248124787532950201920328267401407469112596699660298660692160880250149678672086912449 : Int) * 5607518682416190727529782634543695163914113784649733989362432468173495556225391189285812031080810533974327550286388350401 = (29991293097760386322524376248124787532950201920328267401407469112596699660298660692160880250149678672086912449 : Int) * 5607518682416190727529782634543695163914113784649733989362432468173495556225391189285812031080810533974327550286388350401 := rfl
  have hBridge19 : (q11EdgeS003G002082P05LogP4 * (q11EdgeS003G002082P05LogY ^ 2)) = q11EdgeS003G002082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P05LogY ^ 2) 4 q11EdgeS003G002082P05LogP4 q11EdgeS003G002082P05LogP5 q11EdgeS003G002082P05LogP4_exact hBridge19
theorem q11EdgeS003G002082P05LogP6_exact : (q11EdgeS003G002082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G002082P05LogP6 := by
  have hBridge1 : q11EdgeS003G002082P05LogP6 = N3.frac (235718804238335799364397602423788444858017440780862003652739516316277999920161299177947144738740293682129138243475920389780731871361) (7916347956757861746123465288270448428010122063138703381009779669535097283712267241423731699028878713269366718897931396955294316785205051922071681) := rfl
  have hBridge2 : q11EdgeS003G002082P05LogP5 = N3.frac (29991293097760386322524376248124787532950201920328267401407469112596699660298660692160880250149678672086912449) (5607518682416190727529782634543695163914113784649733989362432468173495556225391189285812031080810533974327550286388350401) := rfl
  have hBridge3 : q11EdgeS003G002082P05LogY = N3.frac (88654241633) (1188165869409) := rfl
  have hInt4 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88654241633 : Int) * (88654241633 : Int) * (1411738133228444842009281 : Int) = (7859574559522350506689 : Int) * 1188165869409 * 1188165869409 := rfl
  have hBridge8 : (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) = N3.frac (7859574559522350506689) (1411738133228444842009281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P05LogY ^ 2) = (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) := pow_two q11EdgeS003G002082P05LogY
  have hBridge10 : (q11EdgeS003G002082P05LogY ^ 2) = N3.frac (7859574559522350506689) (1411738133228444842009281) := hBridge9.trans hBridge8
  have hInt11 : (5607518682416190727529782634543695163914113784649733989362432468173495556225391189285812031080810533974327550286388350401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7916347956757861746123465288270448428010122063138703381009779669535097283712267241423731699028878713269366718897931396955294316785205051922071681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29991293097760386322524376248124787532950201920328267401407469112596699660298660692160880250149678672086912449 : Int) * (7859574559522350506689 : Int) * (7916347956757861746123465288270448428010122063138703381009779669535097283712267241423731699028878713269366718897931396955294316785205051922071681 : Int) = (235718804238335799364397602423788444858017440780862003652739516316277999920161299177947144738740293682129138243475920389780731871361 : Int) * 5607518682416190727529782634543695163914113784649733989362432468173495556225391189285812031080810533974327550286388350401 * 1411738133228444842009281 := rfl
  have hBridge15 : (q11EdgeS003G002082P05LogP5 * (q11EdgeS003G002082P05LogY ^ 2)) = N3.frac (235718804238335799364397602423788444858017440780862003652739516316277999920161299177947144738740293682129138243475920389780731871361) (7916347956757861746123465288270448428010122063138703381009779669535097283712267241423731699028878713269366718897931396955294316785205051922071681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7916347956757861746123465288270448428010122063138703381009779669535097283712267241423731699028878713269366718897931396955294316785205051922071681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7916347956757861746123465288270448428010122063138703381009779669535097283712267241423731699028878713269366718897931396955294316785205051922071681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (235718804238335799364397602423788444858017440780862003652739516316277999920161299177947144738740293682129138243475920389780731871361 : Int) * 7916347956757861746123465288270448428010122063138703381009779669535097283712267241423731699028878713269366718897931396955294316785205051922071681 = (235718804238335799364397602423788444858017440780862003652739516316277999920161299177947144738740293682129138243475920389780731871361 : Int) * 7916347956757861746123465288270448428010122063138703381009779669535097283712267241423731699028878713269366718897931396955294316785205051922071681 := rfl
  have hBridge19 : (q11EdgeS003G002082P05LogP5 * (q11EdgeS003G002082P05LogY ^ 2)) = q11EdgeS003G002082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P05LogY ^ 2) 5 q11EdgeS003G002082P05LogP5 q11EdgeS003G002082P05LogP6 q11EdgeS003G002082P05LogP5_exact hBridge19
def q11EdgeS003G002082P05LogPositive : QI := ⟨((926507621393 : Rat) / 1099511627776), ((926507621395 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082P05LogPositive_exact : logPos q11EdgeS003G002082P05LogArgument q11EdgeS003G002082P05LogK = q11EdgeS003G002082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G002082P05LogArgument q11EdgeS003G002082P05LogK q11EdgeS003G002082P05LogDown q11EdgeS003G002082P05LogUp q11EdgeS003G002082P05LogY q11EdgeS003G002082P05LogH0 q11EdgeS003G002082P05LogP6 q11EdgeS003G002082P05LogPositive
    q11EdgeS003G002082P05LogDown_exact q11EdgeS003G002082P05LogUp_exact q11EdgeS003G002082P05LogY_exact q11EdgeS003G002082P05LogH0_exact q11EdgeS003G002082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P05LogDown = N3.frac (638410055521) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G002082P05LogUp = N3.frac (1276820111043) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082P05LogY = N3.frac (88654241633) (1188165869409) := rfl
  have hBridge7 : q11EdgeS003G002082P05LogH0 = N3.frac (720971512130668272251334510701424113801603976362788569565606023282725728416169914081089524159266440940746846796497382822404) (719631564243411143366322104766440879368977935696715861968178833415598596382258535958345877322037351860038702286753171634795) := rfl
  have hBridge8 : q11EdgeS003G002082P05LogP6 = N3.frac (235718804238335799364397602423788444858017440780862003652739516316277999920161299177947144738740293682129138243475920389780731871361) (7916347956757861746123465288270448428010122063138703381009779669535097283712267241423731699028878713269366718897931396955294316785205051922071681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (638410055521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638410055520 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G002082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1188165869409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188165869408 rfl
  have hInt15 : (0 : Int) * 1188165869409 ≤ (88654241633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88654241633 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G002082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (719631564243411143366322104766440879368977935696715861968178833415598596382258535958345877322037351860038702286753171634795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (855041663183431238457684846580553010322040160270826498281462041497636087292686295479959518337869366847954927986928198599244399010486155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88654241633 : Int) * (720971512130668272251334510701424113801603976362788569565606023282725728416169914081089524159266440940746846796497382822404 : Int) * (855041663183431238457684846580553010322040160270826498281462041497636087292686295479959518337869366847954927986928198599244399010486155 : Int) = (63917182646941655677936438618435877702180289143440278315959666234186990601873061947329759830720598231188894791379510954789507741945732 : Int) * 1188165869409 * 719631564243411143366322104766440879368977935696715861968178833415598596382258535958345877322037351860038702286753171634795 := rfl
  have hBridge21 : (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogH0) = N3.frac (63917182646941655677936438618435877702180289143440278315959666234186990601873061947329759830720598231188894791379510954789507741945732) (855041663183431238457684846580553010322040160270826498281462041497636087292686295479959518337869366847954927986928198599244399010486155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (855041663183431238457684846580553010322040160270826498281462041497636087292686295479959518337869366847954927986928198599244399010486155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (855041663183431238457684846580553010322040160270826498281462041497636087292686295479959518337869366847954927986928198599244399010486155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (63917182646941655677936438618435877702180289143440278315959666234186990601873061947329759830720598231188894791379510954789507741945732 : Int) * (855041663183431238457684846580553010322040160270826498281462041497636087292686295479959518337869366847954927986928198599244399010486155 : Int) = (127834365293883311355872877236871755404360578286880556631919332468373981203746123894659519661441196462377789582759021909579015483891464 : Int) * 1 * 855041663183431238457684846580553010322040160270826498281462041497636087292686295479959518337869366847954927986928198599244399010486155 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogH0)) = N3.frac (127834365293883311355872877236871755404360578286880556631919332468373981203746123894659519661441196462377789582759021909579015483891464) (855041663183431238457684846580553010322040160270826498281462041497636087292686295479959518337869366847954927986928198599244399010486155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7916347956757861746123465288270448428010122063138703381009779669535097283712267241423731699028878713269366718897931396955294316785205051922071681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9405934452585365538478609969693690166388944029001410294054452641384701574941380341904778273141800397350110332366210368595025167408569822425327285371783106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88654241633 : Int) * (235718804238335799364397602423788444858017440780862003652739516316277999920161299177947144738740293682129138243475920389780731871361 : Int) * (9405934452585365538478609969693690166388944029001410294054452641384701574941380341904778273141800397350110332366210368595025167408569822425327285371783106529 : Int) = (20897471828387246478645512862764407257715974572314808273858497701910855856123934525656930434570706652128859915747175432052692547211222366572513 : Int) * 1188165869409 * 7916347956757861746123465288270448428010122063138703381009779669535097283712267241423731699028878713269366718897931396955294316785205051922071681 := rfl
  have hBridge31 : (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogP6) = N3.frac (20897471828387246478645512862764407257715974572314808273858497701910855856123934525656930434570706652128859915747175432052692547211222366572513) (9405934452585365538478609969693690166388944029001410294054452641384701574941380341904778273141800397350110332366210368595025167408569822425327285371783106529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1188165869409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88654241633 : Int) * (88654241633 : Int) * (1411738133228444842009281 : Int) = (7859574559522350506689 : Int) * 1188165869409 * 1188165869409 := rfl
  have hBridge36 : (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) = N3.frac (7859574559522350506689) (1411738133228444842009281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G002082P05LogY ^ 2) = (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogY) := pow_two q11EdgeS003G002082P05LogY
  have hBridge38 : (q11EdgeS003G002082P05LogY ^ 2) = N3.frac (7859574559522350506689) (1411738133228444842009281) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1411738133228444842009281 - (7859574559522350506689 : Int) * 1) * (1411738133228444842009281 : Int) = (1403878558668922491502592 : Int) * 1 * 1411738133228444842009281 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G002082P05LogY ^ 2)) = N3.frac (1403878558668922491502592) (1411738133228444842009281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9405934452585365538478609969693690166388944029001410294054452641384701574941380341904778273141800397350110332366210368595025167408569822425327285371783106529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1411738133228444842009281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9353568761390912230233581766038763192000046364056191495972028932775445844015890126715308304476610044621856158152799001090653267410701985360895570735769059328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1403878558668922491502592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (20897471828387246478645512862764407257715974572314808273858497701910855856123934525656930434570706652128859915747175432052692547211222366572513 : Int) * 1411738133228444842009281 * (9353568761390912230233581766038763192000046364056191495972028932775445844015890126715308304476610044621856158152799001090653267410701985360895570735769059328 : Int) = (20897471828387246478645512862764407257715974572314808273858497701910855856123934525656930434570706652128859915747175432052692547211222366572513 : Int) * 9405934452585365538478609969693690166388944029001410294054452641384701574941380341904778273141800397350110332366210368595025167408569822425327285371783106529 * (1403878558668922491502592 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogP6) / ((1 : Rat) - (q11EdgeS003G002082P05LogY ^ 2))) = N3.frac (20897471828387246478645512862764407257715974572314808273858497701910855856123934525656930434570706652128859915747175432052692547211222366572513) (9353568761390912230233581766038763192000046364056191495972028932775445844015890126715308304476610044621856158152799001090653267410701985360895570735769059328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9353568761390912230233581766038763192000046364056191495972028932775445844015890126715308304476610044621856158152799001090653267410701985360895570735769059328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4676784380695456115116790883019381596000023182028095747986014466387722922007945063357654152238305022310928079076399500545326633705350992680447785367884529664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (20897471828387246478645512862764407257715974572314808273858497701910855856123934525656930434570706652128859915747175432052692547211222366572513 : Int) * (4676784380695456115116790883019381596000023182028095747986014466387722922007945063357654152238305022310928079076399500545326633705350992680447785367884529664 : Int) = (20897471828387246478645512862764407257715974572314808273858497701910855856123934525656930434570706652128859915747175432052692547211222366572513 : Int) * 1 * 9353568761390912230233581766038763192000046364056191495972028932775445844015890126715308304476610044621856158152799001090653267410701985360895570735769059328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogP6) / ((1 : Rat) - (q11EdgeS003G002082P05LogY ^ 2)))) = N3.frac (20897471828387246478645512862764407257715974572314808273858497701910855856123934525656930434570706652128859915747175432052692547211222366572513) (4676784380695456115116790883019381596000023182028095747986014466387722922007945063357654152238305022310928079076399500545326633705350992680447785367884529664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G002082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G002082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G002082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G002082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1276820111043 : Int) * 549755813888 - (638410055521 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G002082P05LogUp - q11EdgeS003G002082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1276820111042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (638410055521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1276820111042 : Int) = (1 : Int) * 1099511627776 * (638410055521 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G002082P05LogUp - q11EdgeS003G002082P05LogDown) / q11EdgeS003G002082P05LogDown) = N3.frac (1) (1276820111042) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (855041663183431238457684846580553010322040160270826498281462041497636087292686295479959518337869366847954927986928198599244399010486155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4676784380695456115116790883019381596000023182028095747986014466387722922007945063357654152238305022310928079076399500545326633705350992680447785367884529664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36746162991178583761631928366580855397143039287363609448461542235903537244348139783524425481872396603871577764171710361427566407684900656774946885033378447360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((127834365293883311355872877236871755404360578286880556631919332468373981203746123894659519661441196462377789582759021909579015483891464 : Int) * 4676784380695456115116790883019381596000023182028095747986014466387722922007945063357654152238305022310928079076399500545326633705350992680447785367884529664 - (20897471828387246478645512862764407257715974572314808273858497701910855856123934525656930434570706652128859915747175432052692547211222366572513 : Int) * 855041663183431238457684846580553010322040160270826498281462041497636087292686295479959518337869366847954927986928198599244399010486155) * (36746162991178583761631928366580855397143039287363609448461542235903537244348139783524425481872396603871577764171710361427566407684900656774946885033378447360 : Int) = (5493793607054940851453534327060107116366244045360120774833624533508665643689047720265191742095262322505475462324927659256863667755556775187750392107838236623 : Int) * 855041663183431238457684846580553010322040160270826498281462041497636087292686295479959518337869366847954927986928198599244399010486155 * 4676784380695456115116790883019381596000023182028095747986014466387722922007945063357654152238305022310928079076399500545326633705350992680447785367884529664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogP6) / ((1 : Rat) - (q11EdgeS003G002082P05LogY ^ 2))))) = N3.frac (5493793607054940851453534327060107116366244045360120774833624533508665643689047720265191742095262322505475462324927659256863667755556775187750392107838236623) (36746162991178583761631928366580855397143039287363609448461542235903537244348139783524425481872396603871577764171710361427566407684900656774946885033378447360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G002082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (36746162991178583761631928366580855397143039287363609448461542235903537244348139783524425481872396603871577764171710361427566407684900656774946885033378447360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3504387187116487861788933598192296542848876885162697739454416488256791805682004907944147632777442608248861099641009365217930451172342363049978912833536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5493793607054940851453534327060107116366244045360120774833624533508665643689047720265191742095262322505475462324927659256863667755556775187750392107838236623 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 36746162991178583761631928366580855397143039287363609448461542235903537244348139783524425481872396603871577764171710361427566407684900656774946885033378447360) * (3504387187116487861788933598192296542848876885162697739454416488256791805682004907944147632777442608248861099641009365217930451172342363049978912833536000000000000000000000 : Int) = (2952985084608705775089788818190429227731248689816208825133009085043033620695300285178400077011986443857654105432268555006815673117898899840916594029928480544769083583817887 : Int) * 36746162991178583761631928366580855397143039287363609448461542235903537244348139783524425481872396603871577764171710361427566407684900656774946885033378447360 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogP6) / ((1 : Rat) - (q11EdgeS003G002082P05LogY ^ 2))))) + ((q11EdgeS003G002082P05LogK : Rat) * L2.lo)) = N3.frac (2952985084608705775089788818190429227731248689816208825133009085043033620695300285178400077011986443857654105432268555006815673117898899840916594029928480544769083583817887) (3504387187116487861788933598192296542848876885162697739454416488256791805682004907944147632777442608248861099641009365217930451172342363049978912833536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (855041663183431238457684846580553010322040160270826498281462041497636087292686295479959518337869366847954927986928198599244399010486155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4676784380695456115116790883019381596000023182028095747986014466387722922007945063357654152238305022310928079076399500545326633705350992680447785367884529664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (257223140938250086331423498566065987780001275011545266139230795651324760710436978484670978373106776227101044349201972529992964853794304597424628195233649131520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((127834365293883311355872877236871755404360578286880556631919332468373981203746123894659519661441196462377789582759021909579015483891464 : Int) * 4676784380695456115116790883019381596000023182028095747986014466387722922007945063357654152238305022310928079076399500545326633705350992680447785367884529664 + (20897471828387246478645512862764407257715974572314808273858497701910855856123934525656930434570706652128859915747175432052692547211222366572513 : Int) * 855041663183431238457684846580553010322040160270826498281462041497636087292686295479959518337869366847954927986928198599244399010486155) * (257223140938250086331423498566065987780001275011545266139230795651324760710436978484670978373106776227101044349201972529992964853794304597424628195233649131520 : Int) = (38456555249386884682075862886533400820978612402319194181038326363470783940570544236000515827464658519886131014006227789388777863586423222494445979215190632791 : Int) * 855041663183431238457684846580553010322040160270826498281462041497636087292686295479959518337869366847954927986928198599244399010486155 * 4676784380695456115116790883019381596000023182028095747986014466387722922007945063357654152238305022310928079076399500545326633705350992680447785367884529664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogP6) / ((1 : Rat) - (q11EdgeS003G002082P05LogY ^ 2))))) = N3.frac (38456555249386884682075862886533400820978612402319194181038326363470783940570544236000515827464658519886131014006227789388777863586423222494445979215190632791) (257223140938250086331423498566065987780001275011545266139230795651324760710436978484670978373106776227101044349201972529992964853794304597424628195233649131520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (257223140938250086331423498566065987780001275011545266139230795651324760710436978484670978373106776227101044349201972529992964853794304597424628195233649131520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1276820111042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (257223140938250086331423498566065987780001275011545266139230795651324760710436978484670978373106776227101044349201972529992964853794304597424628195233649131520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((38456555249386884682075862886533400820978612402319194181038326363470783940570544236000515827464658519886131014006227789388777863586423222494445979215190632791 : Int) * 1276820111042 + (1 : Int) * 257223140938250086331423498566065987780001275011545266139230795651324760710436978484670978373106776227101044349201972529992964853794304597424628195233649131520) * (257223140938250086331423498566065987780001275011545266139230795651324760710436978484670978373106776227101044349201972529992964853794304597424628195233649131520 : Int) = (38456555249588340735840815631762595823270082259723217746735887870927282025396020360685214642682422291570614371753365235067546781263256925117232509781725227351 : Int) * 257223140938250086331423498566065987780001275011545266139230795651324760710436978484670978373106776227101044349201972529992964853794304597424628195233649131520 * 1276820111042 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogP6) / ((1 : Rat) - (q11EdgeS003G002082P05LogY ^ 2))))) + ((q11EdgeS003G002082P05LogUp - q11EdgeS003G002082P05LogDown) / q11EdgeS003G002082P05LogDown)) = N3.frac (38456555249588340735840815631762595823270082259723217746735887870927282025396020360685214642682422291570614371753365235067546781263256925117232509781725227351) (257223140938250086331423498566065987780001275011545266139230795651324760710436978484670978373106776227101044349201972529992964853794304597424628195233649131520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G002082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (257223140938250086331423498566065987780001275011545266139230795651324760710436978484670978373106776227101044349201972529992964853794304597424628195233649131520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (24530710309815415032522535187346075799942138196138884176180915417797542639774034355609033429442098257742027697487065556525513158206396541349852389834752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((38456555249588340735840815631762595823270082259723217746735887870927282025396020360685214642682422291570614371753365235067546781263256925117232509781725227351 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 257223140938250086331423498566065987780001275011545266139230795651324760710436978484670978373106776227101044349201972529992964853794304597424628195233649131520) * (24530710309815415032522535187346075799942138196138884176180915417797542639774034355609033429442098257742027697487065556525513158206396541349852389834752000000000000000000000 : Int) = (20670895592280371995292837760055486902986938979421511388994925195354847842741544775263406748717353041394310274304793230050513719481729359369678480623959724873280495582028711 : Int) * 257223140938250086331423498566065987780001275011545266139230795651324760710436978484670978373106776227101044349201972529992964853794304597424628195233649131520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogP6) / ((1 : Rat) - (q11EdgeS003G002082P05LogY ^ 2))))) + ((q11EdgeS003G002082P05LogUp - q11EdgeS003G002082P05LogDown) / q11EdgeS003G002082P05LogDown)) + ((q11EdgeS003G002082P05LogK : Rat) * L2.hi)) = N3.frac (20670895592280371995292837760055486902986938979421511388994925195354847842741544775263406748717353041394310274304793230050513719481729359369678480623959724873280495582028711) (24530710309815415032522535187346075799942138196138884176180915417797542639774034355609033429442098257742027697487065556525513158206396541349852389834752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3504387187116487861788933598192296542848876885162697739454416488256791805682004907944147632777442608248861099641009365217930451172342363049978912833536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (926507621393 : Int) * 3504387187116487861788933598192296542848876885162697739454416488256791805682004907944147632777442608248861099641009365217930451172342363049978912833536000000000000000000000 ≤ (2952985084608705775089788818190429227731248689816208825133009085043033620695300285178400077011986443857654105432268555006815673117898899840916594029928480544769083583817887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 963987551404054173476684395901819667297183198201888721102018440136748066935522291352980034952683870964769866221726134459893427400976441488906183205754333283404668114829312 rfl
  have hInt114 : (2952985084608705775089788818190429227731248689816208825133009085043033620695300285178400077011986443857654105432268555006815673117898899840916594029928480544769083583817887 : Int) * 1099511627776 < ((926507621393 : Int)+1) * 3504387187116487861788933598192296542848876885162697739454416488256791805682004907944147632777442608248861099641009365217930451172342363049978912833536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2540399635712433688312249202290476875551693686960809018352398048120043738746482616591167597824758737284091233419283230758037023771365921561072729627781666716595331885170687 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogP6) / ((1 : Rat) - (q11EdgeS003G002082P05LogY ^ 2))))) + ((q11EdgeS003G002082P05LogK : Rat) * L2.lo))) = N3.frac (926507621393) 1099511627776 := root129_rdn_cert (926507621393 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (24530710309815415032522535187346075799942138196138884176180915417797542639774034355609033429442098257742027697487065556525513158206396541349852389834752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((926507621395 : Int)-1) * 24530710309815415032522535187346075799942138196138884176180915417797542639774034355609033429442098257742027697487065556525513158206396541349852389834752000000000000000000000 < (20670895592280371995292837760055486902986938979421511388994925195354847842741544775263406748717353041394310274304793230050513719481729359369678480623959724873280495582028711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3582439341867827222205259879002010796258741197287759386860580070225613852093348517571657452524771100456571274547127127319220170044759869805933002201465026428364563977076735 rfl
  have hInt118 : (20670895592280371995292837760055486902986938979421511388994925195354847842741544775263406748717353041394310274304793230050513719481729359369678480623959724873280495582028711 : Int) * 1099511627776 ≤ (926507621395 : Int) * 24530710309815415032522535187346075799942138196138884176180915417797542639774034355609033429442098257742027697487065556525513158206396541349852389834752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20948270967947587810317275308344065003683396998851124789320335347571928787680685838037375976917327157285456422939938429206292988161636671543919387633286973571635436022923264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogP6) / ((1 : Rat) - (q11EdgeS003G002082P05LogY ^ 2))))) + ((q11EdgeS003G002082P05LogUp - q11EdgeS003G002082P05LogDown) / q11EdgeS003G002082P05LogDown)) + ((q11EdgeS003G002082P05LogK : Rat) * L2.hi))) = N3.frac (926507621395) 1099511627776 := root129_rup_cert (926507621395 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G002082P05LogPositive.lo = N3.frac (926507621393) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G002082P05LogPositive.hi = N3.frac (926507621395) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (926507621393 : Int) * 1099511627776 = (926507621393 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogP6) / ((1 : Rat) - (q11EdgeS003G002082P05LogY ^ 2))))) + ((q11EdgeS003G002082P05LogK : Rat) * L2.lo))) = q11EdgeS003G002082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (926507621395 : Int) * 1099511627776 = (926507621395 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P05LogY * q11EdgeS003G002082P05LogP6) / ((1 : Rat) - (q11EdgeS003G002082P05LogY ^ 2))))) + ((q11EdgeS003G002082P05LogUp - q11EdgeS003G002082P05LogDown) / q11EdgeS003G002082P05LogDown)) + ((q11EdgeS003G002082P05LogK : Rat) * L2.hi))) = q11EdgeS003G002082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G002082P05LogValue : QI := ⟨((926507621393 : Rat) / 1099511627776), ((926507621395 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082P05LogValue_exact : logI q11EdgeS003G002082P05LogArgument = q11EdgeS003G002082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G002082P05LogArgument q11EdgeS003G002082P05LogK q11EdgeS003G002082P05LogPositive q11EdgeS003G002082P05LogValue q11EdgeS003G002082P05LogK_exact q11EdgeS003G002082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P05LogArgument = N3.frac (14774708827754154648064315215878852570923289) (6361492904374373588708212064822170506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6361492904374373588708212064822170506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6361492904374373588708212064822170506249999 rfl
  have hInt7 : (0 : Int) * 6361492904374373588708212064822170506250000 < (14774708827754154648064315215878852570923289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14774708827754154648064315215878852570923288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G002082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082P05LogPositive.lo = N3.frac (926507621393) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G002082P05LogPositive.hi = N3.frac (926507621395) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G002082P05LogValue.lo = N3.frac (926507621393) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G002082P05LogValue.hi = N3.frac (926507621395) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (926507621393 : Int) * 1099511627776 = (926507621393 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G002082P05LogPositive.lo = q11EdgeS003G002082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (926507621395 : Int) * 1099511627776 = (926507621395 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G002082P05LogPositive.hi = q11EdgeS003G002082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G002082P05AtanMagnitude : Rat := ((3805740546916856784517 : Rat) / 539488384775000000000)
def q11EdgeS003G002082P05AtanReduced : Rat := ((539488384775000000000 : Rat) / 3805740546916856784517)
def q11EdgeS003G002082P05AtanRatio : Rat := ((-1647787007816856784517 : Rat) / 15762450572442427138068)
def q11EdgeS003G002082P05AtanDown : Rat := ((-57470790055 : Rat) / 549755813888)
def q11EdgeS003G002082P05AtanUp : Rat := ((-114941580109 : Rat) / 1099511627776)
def q11EdgeS003G002082P05AtanIndex : Nat := 1
theorem q11EdgeS003G002082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G002082P05AtanArgument = q11EdgeS003G002082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G002082P05AtanArgument = N3.frac (3805740546916856784517) (539488384775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (539488384775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539488384774999999999 rfl
  have hInt5 : (0 : Int) * 539488384775000000000 ≤ (3805740546916856784517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3805740546916856784517 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G002082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G002082P05AtanMagnitude = N3.frac (3805740546916856784517) (539488384775000000000) := rfl
  have hInt8 : (539488384775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (539488384775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3805740546916856784517 : Int) * 539488384775000000000 = (3805740546916856784517 : Int) * 539488384775000000000 := rfl
  have hBridge11 : q11EdgeS003G002082P05AtanArgument = q11EdgeS003G002082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G002082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G002082P05AtanMagnitude = q11EdgeS003G002082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G002082P05AtanMagnitude = N3.frac (3805740546916856784517) (539488384775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (539488384775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539488384774999999999 rfl
  have hInt5 : (1 : Int) * 539488384775000000000 < (3805740546916856784517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3266252162141856784516 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G002082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (539488384775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3805740546916856784517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3805740546916856784517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 539488384775000000000 * (3805740546916856784517 : Int) = (539488384775000000000 : Int) * 1 * (3805740546916856784517 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G002082P05AtanMagnitude) = N3.frac (539488384775000000000) (3805740546916856784517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G002082P05AtanReduced = N3.frac (539488384775000000000) (3805740546916856784517) := rfl
  have hInt14 : (3805740546916856784517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3805740546916856784517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (539488384775000000000 : Int) * 3805740546916856784517 = (539488384775000000000 : Int) * 3805740546916856784517 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G002082P05AtanMagnitude) = q11EdgeS003G002082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G002082P05AtanIndex_exact : atIdx q11EdgeS003G002082P05AtanReduced = q11EdgeS003G002082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G002082P05AtanReduced = N3.frac (539488384775000000000) (3805740546916856784517) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3805740546916856784517 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3805740546916856784516 rfl
  have hInt12 : (1 : Int) * 3805740546916856784517 ≤ (539488384775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 510166531283143215483 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G002082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3805740546916856784517 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3805740546916856784516 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (539488384775000000000 : Int) * 8 < (3 : Int) * 3805740546916856784517 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7101314562550570353550 rfl
  have hBridge25 : q11EdgeS003G002082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G002082P05AtanIndex]
theorem q11EdgeS003G002082P05AtanRatio_exact : (q11EdgeS003G002082P05AtanReduced - (q11EdgeS003G002082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G002082P05AtanReduced * ((q11EdgeS003G002082P05AtanIndex : Rat) / 4)) = q11EdgeS003G002082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G002082P05AtanReduced = N3.frac (539488384775000000000) (3805740546916856784517) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G002082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G002082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G002082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G002082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3805740546916856784517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15222962187667427138068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((539488384775000000000 : Int) * 4 - (1 : Int) * 3805740546916856784517) * (15222962187667427138068 : Int) = (-1647787007816856784517 : Int) * 3805740546916856784517 * 4 := rfl
  have hBridge16 : (q11EdgeS003G002082P05AtanReduced - ((q11EdgeS003G002082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1647787007816856784517) (15222962187667427138068) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3805740546916856784517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3805740546916856784517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (539488384775000000000 : Int) * (1 : Int) * (3805740546916856784517 : Int) = (134872096193750000000 : Int) * 3805740546916856784517 * 4 := rfl
  have hBridge22 : (q11EdgeS003G002082P05AtanReduced * ((q11EdgeS003G002082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (134872096193750000000) (3805740546916856784517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3805740546916856784517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3805740546916856784517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3805740546916856784517 + (134872096193750000000 : Int) * 1) * (3805740546916856784517 : Int) = (3940612643110606784517 : Int) * 1 * 3805740546916856784517 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G002082P05AtanReduced * ((q11EdgeS003G002082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3940612643110606784517) (3805740546916856784517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15222962187667427138068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3805740546916856784517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15762450572442427138068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3940612643110606784517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1647787007816856784517 : Int) * 3805740546916856784517 * (15762450572442427138068 : Int) = (-1647787007816856784517 : Int) * 15222962187667427138068 * (3940612643110606784517 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082P05AtanReduced - ((q11EdgeS003G002082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082P05AtanReduced * ((q11EdgeS003G002082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1647787007816856784517) (15762450572442427138068) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G002082P05AtanRatio = N3.frac (-1647787007816856784517) (15762450572442427138068) := rfl
  have hInt35 : (15762450572442427138068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15762450572442427138068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1647787007816856784517 : Int) * 15762450572442427138068 = (-1647787007816856784517 : Int) * 15762450572442427138068 := rfl
  have hBridge38 : ((q11EdgeS003G002082P05AtanReduced - ((q11EdgeS003G002082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082P05AtanReduced * ((q11EdgeS003G002082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G002082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G002082P05AtanDown_exact : rdn q11EdgeS003G002082P05AtanRatio = q11EdgeS003G002082P05AtanDown := by
  have hBridge1 : q11EdgeS003G002082P05AtanRatio = N3.frac (-1647787007816856784517) (15762450572442427138068) := rfl
  have hInt2 : 0 < (15762450572442427138068 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-114941580110 : Int) * 15762450572442427138068 ≤ (-1647787007816856784517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9449958016925108683288 rfl
  have hInt4 : (-1647787007816856784517 : Int) * 1099511627776 < ((-114941580110 : Int)+1) * 15762450572442427138068 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6312492555517318454779 rfl
  have hBridge5 : (rdn q11EdgeS003G002082P05AtanRatio) = N3.frac (-114941580110) 1099511627776 := root129_rdn_cert (-114941580110 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082P05AtanDown = N3.frac (-57470790055) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-114941580110 : Int) * 549755813888 = (-57470790055 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G002082P05AtanRatio) = q11EdgeS003G002082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G002082P05AtanUp_exact : rup q11EdgeS003G002082P05AtanRatio = q11EdgeS003G002082P05AtanUp := by
  have hBridge1 : q11EdgeS003G002082P05AtanRatio = N3.frac (-1647787007816856784517) (15762450572442427138068) := rfl
  have hInt2 : 0 < (15762450572442427138068 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-114941580109 : Int)-1) * 15762450572442427138068 < (-1647787007816856784517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9449958016925108683287 rfl
  have hInt4 : (-1647787007816856784517 : Int) * 1099511627776 ≤ (-114941580109 : Int) * 15762450572442427138068 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6312492555517318454780 rfl
  have hBridge5 : (rup q11EdgeS003G002082P05AtanRatio) = N3.frac (-114941580109) 1099511627776 := root129_rup_cert (-114941580109 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082P05AtanUp = N3.frac (-114941580109) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-114941580109 : Int) * 1099511627776 = (-114941580109 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G002082P05AtanRatio) = q11EdgeS003G002082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G002082P05AtanH0 : Rat := ((248747603145450811678148143289232435990890366532978861290650933830569157279347175588455984396233173854092005046805969351 : Rat) / (99 * 2 ^ 390))
def q11EdgeS003G002082P05AtanH1 : Rat := ((273550632100145825118293343704897310766274115283249945346378913148193854109347019337204821639113 : Rat) / (99 * 2 ^ 312))
def q11EdgeS003G002082P05AtanH2 : Rat := ((2711936851965842075653899107699336865538760787921873681817285127610369091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS003G002082P05AtanH3 : Rat := ((8966864345843669327147172928251988081284717887839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G002082P05AtanH4 : Rat := ((3294819978554317248314759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G002082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082P05AtanP1 : Rat := ((3302891709545886903025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G002082P05AtanP2 : Rat := ((10909093644986951333403911550344225754150625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G002082P05AtanP3 : Rat := ((36031554958687122316957909887729534847046807419292854720618140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G002082P05AtanP4 : Rat := ((119008324155094687773321945691704517348627184586580255269002537124258066524415187890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G002082P05AtanP5 : Rat := ((393071607218811759863668664697087170578539210911872995820385355092086403971490195693509943795011763681640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G002082P05AtanP6 : Rat := ((1298272952740890552817146588063538295740355958337806314929352078409192045842343600480587341790881685131858922949692097832275390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G002082P05AtanH6_exact : hsum (-q11EdgeS003G002082P05AtanDown ^ 2) 6 0 = q11EdgeS003G002082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G002082P05AtanDown = N3.frac (-57470790055) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57470790055 : Int) * (-57470790055 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3302891709545886903025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P05AtanDown ^ 2) = (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) := pow_two q11EdgeS003G002082P05AtanDown
  have hBridge8 : (q11EdgeS003G002082P05AtanDown ^ 2) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P05AtanDown ^ 2)) = N3.frac (-3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G002082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G002082P05AtanH5_exact : hsum (-q11EdgeS003G002082P05AtanDown ^ 2) 5 1 = q11EdgeS003G002082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G002082P05AtanDown = N3.frac (-57470790055) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57470790055 : Int) * (-57470790055 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3302891709545886903025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P05AtanDown ^ 2) = (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) := pow_two q11EdgeS003G002082P05AtanDown
  have hBridge8 : (q11EdgeS003G002082P05AtanDown ^ 2) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P05AtanDown ^ 2)) = N3.frac (-3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3302891709545886903025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P05AtanDown ^ 2)) * q11EdgeS003G002082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082P05AtanDown ^ 2)) * q11EdgeS003G002082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082P05AtanDown ^ 2)) * q11EdgeS003G002082P05AtanH6)) = q11EdgeS003G002082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P05AtanDown ^ 2) 5 0 q11EdgeS003G002082P05AtanH6 q11EdgeS003G002082P05AtanH5 q11EdgeS003G002082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a6d4c93cf3fc4354 : q11EdgeS003G002082P05AtanH4 = N3.frac (3294819978554317248314759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G002082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P05AtanH4_exact : hsum (-q11EdgeS003G002082P05AtanDown ^ 2) 4 2 = q11EdgeS003G002082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G002082P05AtanDown = N3.frac (-57470790055) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57470790055 : Int) * (-57470790055 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3302891709545886903025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P05AtanDown ^ 2) = (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) := pow_two q11EdgeS003G002082P05AtanDown
  have hBridge8 : (q11EdgeS003G002082P05AtanDown ^ 2) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P05AtanDown ^ 2)) = N3.frac (-3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P05AtanH4 = N3.frac (3294819978554317248314759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a6d4c93cf3fc4354
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3302891709545886903025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3302891709545886903025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P05AtanDown ^ 2)) * q11EdgeS003G002082P05AtanH5) = N3.frac (-3302891709545886903025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3302891709545886903025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3294819978554317248314759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082P05AtanDown ^ 2)) * q11EdgeS003G002082P05AtanH5)) = N3.frac (3294819978554317248314759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3294819978554317248314759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3294819978554317248314759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082P05AtanDown ^ 2)) * q11EdgeS003G002082P05AtanH5)) = q11EdgeS003G002082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P05AtanDown ^ 2) 4 1 q11EdgeS003G002082P05AtanH5 q11EdgeS003G002082P05AtanH4 q11EdgeS003G002082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_24bd38a089c80601 : q11EdgeS003G002082P05AtanH3 = N3.frac (8966864345843669327147172928251988081284717887839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G002082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P05AtanH3_exact : hsum (-q11EdgeS003G002082P05AtanDown ^ 2) 3 3 = q11EdgeS003G002082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G002082P05AtanDown = N3.frac (-57470790055) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57470790055 : Int) * (-57470790055 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3302891709545886903025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P05AtanDown ^ 2) = (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) := pow_two q11EdgeS003G002082P05AtanDown
  have hBridge8 : (q11EdgeS003G002082P05AtanDown ^ 2) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P05AtanDown ^ 2)) = N3.frac (-3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P05AtanH3 = N3.frac (8966864345843669327147172928251988081284717887839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_24bd38a089c80601
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P05AtanH4 = N3.frac (3294819978554317248314759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a6d4c93cf3fc4354
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3302891709545886903025 : Int) * (3294819978554317248314759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10882433591613211319732424882859014690909245975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P05AtanDown ^ 2)) * q11EdgeS003G002082P05AtanH4) = N3.frac (-10882433591613211319732424882859014690909245975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10882433591613211319732424882859014690909245975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8966864345843669327147172928251988081284717887839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082P05AtanDown ^ 2)) * q11EdgeS003G002082P05AtanH4)) = N3.frac (8966864345843669327147172928251988081284717887839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8966864345843669327147172928251988081284717887839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8966864345843669327147172928251988081284717887839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082P05AtanDown ^ 2)) * q11EdgeS003G002082P05AtanH4)) = q11EdgeS003G002082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P05AtanDown ^ 2) 3 2 q11EdgeS003G002082P05AtanH4 q11EdgeS003G002082P05AtanH3 q11EdgeS003G002082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3233bcdd216e1344 : q11EdgeS003G002082P05AtanH2 = N3.frac (2711936851965842075653899107699336865538760787921873681817285127610369091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G002082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P05AtanH2_exact : hsum (-q11EdgeS003G002082P05AtanDown ^ 2) 2 4 = q11EdgeS003G002082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G002082P05AtanDown = N3.frac (-57470790055) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57470790055 : Int) * (-57470790055 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3302891709545886903025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P05AtanDown ^ 2) = (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) := pow_two q11EdgeS003G002082P05AtanDown
  have hBridge8 : (q11EdgeS003G002082P05AtanDown ^ 2) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P05AtanDown ^ 2)) = N3.frac (-3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P05AtanH2 = N3.frac (2711936851965842075653899107699336865538760787921873681817285127610369091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3233bcdd216e1344
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P05AtanH3 = N3.frac (8966864345843669327147172928251988081284717887839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_24bd38a089c80601
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3302891709545886903025 : Int) * (8966864345843669327147172928251988081284717887839 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-4230940272644236834052842752473042726375673011519878805414893002830425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P05AtanDown ^ 2)) * q11EdgeS003G002082P05AtanH3) = N3.frac (-4230940272644236834052842752473042726375673011519878805414893002830425) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-4230940272644236834052842752473042726375673011519878805414893002830425 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2711936851965842075653899107699336865538760787921873681817285127610369091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082P05AtanDown ^ 2)) * q11EdgeS003G002082P05AtanH3)) = N3.frac (2711936851965842075653899107699336865538760787921873681817285127610369091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2711936851965842075653899107699336865538760787921873681817285127610369091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2711936851965842075653899107699336865538760787921873681817285127610369091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082P05AtanDown ^ 2)) * q11EdgeS003G002082P05AtanH3)) = q11EdgeS003G002082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P05AtanDown ^ 2) 2 3 q11EdgeS003G002082P05AtanH3 q11EdgeS003G002082P05AtanH2 q11EdgeS003G002082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1197d0890cb11cd7 : q11EdgeS003G002082P05AtanH1 = N3.frac (273550632100145825118293343704897310766274115283249945346378913148193854109347019337204821639113) (((99 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G002082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P05AtanH1_exact : hsum (-q11EdgeS003G002082P05AtanDown ^ 2) 1 5 = q11EdgeS003G002082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G002082P05AtanDown = N3.frac (-57470790055) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57470790055 : Int) * (-57470790055 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3302891709545886903025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P05AtanDown ^ 2) = (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) := pow_two q11EdgeS003G002082P05AtanDown
  have hBridge8 : (q11EdgeS003G002082P05AtanDown ^ 2) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P05AtanDown ^ 2)) = N3.frac (-3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P05AtanH1 = N3.frac (273550632100145825118293343704897310766274115283249945346378913148193854109347019337204821639113) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1197d0890cb11cd7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P05AtanH2 = N3.frac (2711936851965842075653899107699336865538760787921873681817285127610369091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3233bcdd216e1344
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3302891709545886903025 : Int) * (2711936851965842075653899107699336865538760787921873681817285127610369091 : Int) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (-1791446749033990190439923106021516506730764551787325779606919110139157417063676564192634880055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P05AtanDown ^ 2)) * q11EdgeS003G002082P05AtanH2) = N3.frac (-1791446749033990190439923106021516506730764551787325779606919110139157417063676564192634880055) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 312 : Nat) : Int) + (-1791446749033990190439923106021516506730764551787325779606919110139157417063676564192634880055 : Int) * 3) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (273550632100145825118293343704897310766274115283249945346378913148193854109347019337204821639113 : Int) * 3 * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082P05AtanDown ^ 2)) * q11EdgeS003G002082P05AtanH2)) = N3.frac (273550632100145825118293343704897310766274115283249945346378913148193854109347019337204821639113) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (273550632100145825118293343704897310766274115283249945346378913148193854109347019337204821639113 : Int) * ((99 * 2 ^ 312 : Nat) : Int) = (273550632100145825118293343704897310766274115283249945346378913148193854109347019337204821639113 : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082P05AtanDown ^ 2)) * q11EdgeS003G002082P05AtanH2)) = q11EdgeS003G002082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P05AtanDown ^ 2) 1 4 q11EdgeS003G002082P05AtanH2 q11EdgeS003G002082P05AtanH1 q11EdgeS003G002082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e5156c7207485acd : q11EdgeS003G002082P05AtanH0 = N3.frac (248747603145450811678148143289232435990890366532978861290650933830569157279347175588455984396233173854092005046805969351) (((99 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G002082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P05AtanH0_exact : hsum (-q11EdgeS003G002082P05AtanDown ^ 2) 0 6 = q11EdgeS003G002082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G002082P05AtanDown = N3.frac (-57470790055) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57470790055 : Int) * (-57470790055 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3302891709545886903025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P05AtanDown ^ 2) = (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) := pow_two q11EdgeS003G002082P05AtanDown
  have hBridge8 : (q11EdgeS003G002082P05AtanDown ^ 2) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P05AtanDown ^ 2)) = N3.frac (-3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P05AtanH0 = N3.frac (248747603145450811678148143289232435990890366532978861290650933830569157279347175588455984396233173854092005046805969351) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e5156c7207485acd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P05AtanH1 = N3.frac (273550632100145825118293343704897310766274115283249945346378913148193854109347019337204821639113) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1197d0890cb11cd7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3302891709545886903025 : Int) * (273550632100145825118293343704897310766274115283249945346378913148193854109347019337204821639113 : Int) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (-903508114904608610851854785277501078094861484690208797469453178731735864859150845464806594717651646058789899778016825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P05AtanDown ^ 2)) * q11EdgeS003G002082P05AtanH1) = N3.frac (-903508114904608610851854785277501078094861484690208797469453178731735864859150845464806594717651646058789899778016825) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 390 : Nat) : Int) + (-903508114904608610851854785277501078094861484690208797469453178731735864859150845464806594717651646058789899778016825 : Int) * 1) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (248747603145450811678148143289232435990890366532978861290650933830569157279347175588455984396233173854092005046805969351 : Int) * 1 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082P05AtanDown ^ 2)) * q11EdgeS003G002082P05AtanH1)) = N3.frac (248747603145450811678148143289232435990890366532978861290650933830569157279347175588455984396233173854092005046805969351) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (248747603145450811678148143289232435990890366532978861290650933830569157279347175588455984396233173854092005046805969351 : Int) * ((99 * 2 ^ 390 : Nat) : Int) = (248747603145450811678148143289232435990890366532978861290650933830569157279347175588455984396233173854092005046805969351 : Int) * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082P05AtanDown ^ 2)) * q11EdgeS003G002082P05AtanH1)) = q11EdgeS003G002082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P05AtanDown ^ 2) 0 5 q11EdgeS003G002082P05AtanH1 q11EdgeS003G002082P05AtanH0 q11EdgeS003G002082P05AtanH1_exact hBridge33
theorem q11EdgeS003G002082P05AtanP0_exact : (q11EdgeS003G002082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G002082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G002082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7dd2ef38ec11f648 : q11EdgeS003G002082P05AtanP1 = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G002082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P05AtanP1_exact : (q11EdgeS003G002082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G002082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G002082P05AtanP1 = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7dd2ef38ec11f648
  have hBridge2 : q11EdgeS003G002082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082P05AtanDown = N3.frac (-57470790055) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57470790055 : Int) * (-57470790055 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3302891709545886903025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P05AtanDown ^ 2) = (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) := pow_two q11EdgeS003G002082P05AtanDown
  have hBridge10 : (q11EdgeS003G002082P05AtanDown ^ 2) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3302891709545886903025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3302891709545886903025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P05AtanP0 * (q11EdgeS003G002082P05AtanDown ^ 2)) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3302891709545886903025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3302891709545886903025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P05AtanP0 * (q11EdgeS003G002082P05AtanDown ^ 2)) = q11EdgeS003G002082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P05AtanDown ^ 2) 0 q11EdgeS003G002082P05AtanP0 q11EdgeS003G002082P05AtanP1 q11EdgeS003G002082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_defe87a47ba5885f : q11EdgeS003G002082P05AtanP2 = N3.frac (10909093644986951333403911550344225754150625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G002082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P05AtanP2_exact : (q11EdgeS003G002082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G002082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G002082P05AtanP2 = N3.frac (10909093644986951333403911550344225754150625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_defe87a47ba5885f
  have hBridge2 : q11EdgeS003G002082P05AtanP1 = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7dd2ef38ec11f648
  have hBridge3 : q11EdgeS003G002082P05AtanDown = N3.frac (-57470790055) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57470790055 : Int) * (-57470790055 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3302891709545886903025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P05AtanDown ^ 2) = (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) := pow_two q11EdgeS003G002082P05AtanDown
  have hBridge10 : (q11EdgeS003G002082P05AtanDown ^ 2) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3302891709545886903025 : Int) * (3302891709545886903025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10909093644986951333403911550344225754150625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P05AtanP1 * (q11EdgeS003G002082P05AtanDown ^ 2)) = N3.frac (10909093644986951333403911550344225754150625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10909093644986951333403911550344225754150625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10909093644986951333403911550344225754150625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P05AtanP1 * (q11EdgeS003G002082P05AtanDown ^ 2)) = q11EdgeS003G002082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P05AtanDown ^ 2) 1 q11EdgeS003G002082P05AtanP1 q11EdgeS003G002082P05AtanP2 q11EdgeS003G002082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_483f86c28354b695 : q11EdgeS003G002082P05AtanP3 = N3.frac (36031554958687122316957909887729534847046807419292854720618140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G002082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P05AtanP3_exact : (q11EdgeS003G002082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G002082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G002082P05AtanP3 = N3.frac (36031554958687122316957909887729534847046807419292854720618140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_483f86c28354b695
  have hBridge2 : q11EdgeS003G002082P05AtanP2 = N3.frac (10909093644986951333403911550344225754150625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_defe87a47ba5885f
  have hBridge3 : q11EdgeS003G002082P05AtanDown = N3.frac (-57470790055) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57470790055 : Int) * (-57470790055 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3302891709545886903025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P05AtanDown ^ 2) = (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) := pow_two q11EdgeS003G002082P05AtanDown
  have hBridge10 : (q11EdgeS003G002082P05AtanDown ^ 2) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10909093644986951333403911550344225754150625 : Int) * (3302891709545886903025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (36031554958687122316957909887729534847046807419292854720618140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P05AtanP2 * (q11EdgeS003G002082P05AtanDown ^ 2)) = N3.frac (36031554958687122316957909887729534847046807419292854720618140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36031554958687122316957909887729534847046807419292854720618140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (36031554958687122316957909887729534847046807419292854720618140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P05AtanP2 * (q11EdgeS003G002082P05AtanDown ^ 2)) = q11EdgeS003G002082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P05AtanDown ^ 2) 2 q11EdgeS003G002082P05AtanP2 q11EdgeS003G002082P05AtanP3 q11EdgeS003G002082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_96b92b884a7814f3 : q11EdgeS003G002082P05AtanP4 = N3.frac (119008324155094687773321945691704517348627184586580255269002537124258066524415187890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G002082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P05AtanP4_exact : (q11EdgeS003G002082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G002082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G002082P05AtanP4 = N3.frac (119008324155094687773321945691704517348627184586580255269002537124258066524415187890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_96b92b884a7814f3
  have hBridge2 : q11EdgeS003G002082P05AtanP3 = N3.frac (36031554958687122316957909887729534847046807419292854720618140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_483f86c28354b695
  have hBridge3 : q11EdgeS003G002082P05AtanDown = N3.frac (-57470790055) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57470790055 : Int) * (-57470790055 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3302891709545886903025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P05AtanDown ^ 2) = (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) := pow_two q11EdgeS003G002082P05AtanDown
  have hBridge10 : (q11EdgeS003G002082P05AtanDown ^ 2) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36031554958687122316957909887729534847046807419292854720618140625 : Int) * (3302891709545886903025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (119008324155094687773321945691704517348627184586580255269002537124258066524415187890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P05AtanP3 * (q11EdgeS003G002082P05AtanDown ^ 2)) = N3.frac (119008324155094687773321945691704517348627184586580255269002537124258066524415187890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119008324155094687773321945691704517348627184586580255269002537124258066524415187890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (119008324155094687773321945691704517348627184586580255269002537124258066524415187890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P05AtanP3 * (q11EdgeS003G002082P05AtanDown ^ 2)) = q11EdgeS003G002082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P05AtanDown ^ 2) 3 q11EdgeS003G002082P05AtanP3 q11EdgeS003G002082P05AtanP4 q11EdgeS003G002082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_93a40885379c8586 : q11EdgeS003G002082P05AtanP5 = N3.frac (393071607218811759863668664697087170578539210911872995820385355092086403971490195693509943795011763681640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G002082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P05AtanP5_exact : (q11EdgeS003G002082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G002082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G002082P05AtanP5 = N3.frac (393071607218811759863668664697087170578539210911872995820385355092086403971490195693509943795011763681640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_93a40885379c8586
  have hBridge2 : q11EdgeS003G002082P05AtanP4 = N3.frac (119008324155094687773321945691704517348627184586580255269002537124258066524415187890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_96b92b884a7814f3
  have hBridge3 : q11EdgeS003G002082P05AtanDown = N3.frac (-57470790055) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57470790055 : Int) * (-57470790055 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3302891709545886903025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P05AtanDown ^ 2) = (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) := pow_two q11EdgeS003G002082P05AtanDown
  have hBridge10 : (q11EdgeS003G002082P05AtanDown ^ 2) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119008324155094687773321945691704517348627184586580255269002537124258066524415187890625 : Int) * (3302891709545886903025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (393071607218811759863668664697087170578539210911872995820385355092086403971490195693509943795011763681640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P05AtanP4 * (q11EdgeS003G002082P05AtanDown ^ 2)) = N3.frac (393071607218811759863668664697087170578539210911872995820385355092086403971490195693509943795011763681640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (393071607218811759863668664697087170578539210911872995820385355092086403971490195693509943795011763681640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (393071607218811759863668664697087170578539210911872995820385355092086403971490195693509943795011763681640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P05AtanP4 * (q11EdgeS003G002082P05AtanDown ^ 2)) = q11EdgeS003G002082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P05AtanDown ^ 2) 4 q11EdgeS003G002082P05AtanP4 q11EdgeS003G002082P05AtanP5 q11EdgeS003G002082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1ec0b38fa481ba1e : q11EdgeS003G002082P05AtanP6 = N3.frac (1298272952740890552817146588063538295740355958337806314929352078409192045842343600480587341790881685131858922949692097832275390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G002082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P05AtanP6_exact : (q11EdgeS003G002082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G002082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G002082P05AtanP6 = N3.frac (1298272952740890552817146588063538295740355958337806314929352078409192045842343600480587341790881685131858922949692097832275390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1ec0b38fa481ba1e
  have hBridge2 : q11EdgeS003G002082P05AtanP5 = N3.frac (393071607218811759863668664697087170578539210911872995820385355092086403971490195693509943795011763681640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_93a40885379c8586
  have hBridge3 : q11EdgeS003G002082P05AtanDown = N3.frac (-57470790055) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57470790055 : Int) * (-57470790055 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3302891709545886903025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P05AtanDown ^ 2) = (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanDown) := pow_two q11EdgeS003G002082P05AtanDown
  have hBridge10 : (q11EdgeS003G002082P05AtanDown ^ 2) = N3.frac (3302891709545886903025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (393071607218811759863668664697087170578539210911872995820385355092086403971490195693509943795011763681640625 : Int) * (3302891709545886903025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1298272952740890552817146588063538295740355958337806314929352078409192045842343600480587341790881685131858922949692097832275390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P05AtanP5 * (q11EdgeS003G002082P05AtanDown ^ 2)) = N3.frac (1298272952740890552817146588063538295740355958337806314929352078409192045842343600480587341790881685131858922949692097832275390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1298272952740890552817146588063538295740355958337806314929352078409192045842343600480587341790881685131858922949692097832275390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1298272952740890552817146588063538295740355958337806314929352078409192045842343600480587341790881685131858922949692097832275390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P05AtanP5 * (q11EdgeS003G002082P05AtanDown ^ 2)) = q11EdgeS003G002082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P05AtanDown ^ 2) 5 q11EdgeS003G002082P05AtanP5 q11EdgeS003G002082P05AtanP6 q11EdgeS003G002082P05AtanP5_exact hBridge19
def q11EdgeS003G002082P05AtanSeries : QI := ⟨((-56168016326013443385856369212656502559199628754304907713562910380329479193201581145421334780327632681351128218552004694729542951129087200785429619304188085 : Rat) / (1287 * 2 ^ 507)), ((-56168016325508229336206301742245713675047698298860339433701149531817491399645105028412282931581767217192096725122624268843089228903879114184654789813319499 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS003G002082P05AtanShifted : QI := ⟨((36208901541540002137899610314123463041455695132543974681275992684882064804629479206471565031620084533069969098590992974626979516111982969917977150011743119067112884790471 : Rat) / (613689422607421875 * 2 ^ 507)), ((36208901541780906970133305354242417956668763184472376164688202356239166452901571592068041225484385451222555204551925096071333888049774583647608410616389104775381172755257 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G002082P05AtanPositive : QI := ⟨((367693389516751754336593965639504067411101758821873999356513358865032756576268030329817525663813315293174013329171796555892763758778700852441673327291935116476797254493383 : Rat) / (613689422607421875 * 2 ^ 507)), ((367693389516992659170113321602585160566887023876920418451285071195464999943309957917666114954593148484316946300618397210739581254029532569744565882200339189605608088542009 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G002082P05AtanValue : QI := ⟨((786138767247 : Rat) / 549755813888), ((49133672953 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_1aad8ce0cfdcfc0a : q11EdgeS003G002082P05AtanSeries.lo = N3.frac (-56168016326013443385856369212656502559199628754304907713562910380329479193201581145421334780327632681351128218552004694729542951129087200785429619304188085) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G002082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82b6d35827593c08 : q11EdgeS003G002082P05AtanSeries.hi = N3.frac (-56168016325508229336206301742245713675047698298860339433701149531817491399645105028412282931581767217192096725122624268843089228903879114184654789813319499) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G002082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P05AtanSeries_exact : atser q11EdgeS003G002082P05AtanRatio = q11EdgeS003G002082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G002082P05AtanRatio q11EdgeS003G002082P05AtanDown q11EdgeS003G002082P05AtanUp q11EdgeS003G002082P05AtanH0 q11EdgeS003G002082P05AtanP6 q11EdgeS003G002082P05AtanSeries
    q11EdgeS003G002082P05AtanDown_exact q11EdgeS003G002082P05AtanUp_exact q11EdgeS003G002082P05AtanH0_exact q11EdgeS003G002082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P05AtanDown = N3.frac (-57470790055) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G002082P05AtanUp = N3.frac (-114941580109) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082P05AtanH0 = N3.frac (248747603145450811678148143289232435990890366532978861290650933830569157279347175588455984396233173854092005046805969351) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e5156c7207485acd
  have hBridge7 : q11EdgeS003G002082P05AtanP6 = N3.frac (1298272952740890552817146588063538295740355958337806314929352078409192045842343600480587341790881685131858922949692097832275390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1ec0b38fa481ba1e
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-57470790055 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57470790054 rfl
  have hBridge11 : q11EdgeS003G002082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-57470790055 : Int) * (248747603145450811678148143289232435990890366532978861290650933830569157279347175588455984396233173854092005046805969351 : Int) * (((99 * 2 ^ 429 : Nat) : Int) : Int) = (-14295721277056661226284194174163534470928686147538826370987966152466336979159636515701374960844272667394836824698986312892085604305 : Int) * 549755813888 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanH0) = N3.frac (-14295721277056661226284194174163534470928686147538826370987966152466336979159636515701374960844272667394836824698986312892085604305) (((99 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G002082P05AtanDown) = N3.frac (57470790055) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-57470790055) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (57470790055 : Int) * (1298272952740890552817146588063538295740355958337806314929352078409192045842343600480587341790881685131858922949692097832275390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (74612772301056657774687120366759178394946498072600393494558005455432574448781264692392632223154289039557679152720175881411219577552490234375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G002082P05AtanDown) * q11EdgeS003G002082P05AtanP6) = N3.frac (74612772301056657774687120366759178394946498072600393494558005455432574448781264692392632223154289039557679152720175881411219577552490234375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (74612772301056657774687120366759178394946498072600393494558005455432574448781264692392632223154289039557679152720175881411219577552490234375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (74612772301056657774687120366759178394946498072600393494558005455432574448781264692392632223154289039557679152720175881411219577552490234375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G002082P05AtanDown) * q11EdgeS003G002082P05AtanP6) / (13 : Rat)) = N3.frac (74612772301056657774687120366759178394946498072600393494558005455432574448781264692392632223154289039557679152720175881411219577552490234375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-14295721277056661226284194174163534470928686147538826370987966152466336979159636515701374960844272667394836824698986312892085604305 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (74612772301056657774687120366759178394946498072600393494558005455432574448781264692392632223154289039557679152720175881411219577552490234375 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-56168016326013443385856369212656502559199628754304907713562910380329479193201581145421334780327632681351128218552004694729542951129087200785429619304188085 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanH0) - (((-q11EdgeS003G002082P05AtanDown) * q11EdgeS003G002082P05AtanP6) / (13 : Rat))) = N3.frac (-56168016326013443385856369212656502559199628754304907713562910380329479193201581145421334780327632681351128218552004694729542951129087200785429619304188085) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-14295721277056661226284194174163534470928686147538826370987966152466336979159636515701374960844272667394836824698986312892085604305 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (74612772301056657774687120366759178394946498072600393494558005455432574448781264692392632223154289039557679152720175881411219577552490234375 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-56168016325998670056940759994417114509367010436982708306944535502417556708121405495680476089918538940170943669322172274257304356304567779309074226237781835 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanH0) + (((-q11EdgeS003G002082P05AtanDown) * q11EdgeS003G002082P05AtanP6) / (13 : Rat))) = N3.frac (-56168016325998670056940759994417114509367010436982708306944535502417556708121405495680476089918538940170943669322172274257304356304567779309074226237781835) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-114941580109 : Int) * 549755813888 - (-57470790055 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G002082P05AtanUp - q11EdgeS003G002082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-56168016325998670056940759994417114509367010436982708306944535502417556708121405495680476089918538940170943669322172274257304356304567779309074226237781835 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 507 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-56168016325508229336206301742245713675047698298860339433701149531817491399645105028412282931581767217192096725122624268843089228903879114184654789813319499 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanH0) + (((-q11EdgeS003G002082P05AtanDown) * q11EdgeS003G002082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G002082P05AtanUp - q11EdgeS003G002082P05AtanDown)) = N3.frac (-56168016325508229336206301742245713675047698298860339433701149531817491399645105028412282931581767217192096725122624268843089228903879114184654789813319499) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G002082P05AtanSeries.lo = N3.frac (-56168016326013443385856369212656502559199628754304907713562910380329479193201581145421334780327632681351128218552004694729542951129087200785429619304188085) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1aad8ce0cfdcfc0a
  have hBridge53 : q11EdgeS003G002082P05AtanSeries.hi = N3.frac (-56168016325508229336206301742245713675047698298860339433701149531817491399645105028412282931581767217192096725122624268843089228903879114184654789813319499) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82b6d35827593c08
  have hInt54 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-56168016326013443385856369212656502559199628754304907713562910380329479193201581145421334780327632681351128218552004694729542951129087200785429619304188085 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (-56168016326013443385856369212656502559199628754304907713562910380329479193201581145421334780327632681351128218552004694729542951129087200785429619304188085 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanH0) - (((-q11EdgeS003G002082P05AtanDown) * q11EdgeS003G002082P05AtanP6) / (13 : Rat))) = q11EdgeS003G002082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-56168016325508229336206301742245713675047698298860339433701149531817491399645105028412282931581767217192096725122624268843089228903879114184654789813319499 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (-56168016325508229336206301742245713675047698298860339433701149531817491399645105028412282931581767217192096725122624268843089228903879114184654789813319499 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G002082P05AtanDown * q11EdgeS003G002082P05AtanH0) + (((-q11EdgeS003G002082P05AtanDown) * q11EdgeS003G002082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G002082P05AtanUp - q11EdgeS003G002082P05AtanDown)) = q11EdgeS003G002082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0066e4311c2bd975 : q11EdgeS003G002082P05AtanShifted.lo = N3.frac (36208901541540002137899610314123463041455695132543974681275992684882064804629479206471565031620084533069969098590992974626979516111982969917977150011743119067112884790471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G002082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_735b6a86f21fbd44 : q11EdgeS003G002082P05AtanShifted.hi = N3.frac (36208901541780906970133305354242417956668763184472376164688202356239166452901571592068041225484385451222555204551925096071333888049774583647608410616389104775381172755257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G002082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P05AtanShifted_exact : atanS q11EdgeS003G002082P05AtanReduced = q11EdgeS003G002082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G002082P05AtanReduced q11EdgeS003G002082P05AtanRatio q11EdgeS003G002082P05AtanIndex q11EdgeS003G002082P05AtanSeries q11EdgeS003G002082P05AtanShifted
    q11EdgeS003G002082P05AtanIndex_exact q11EdgeS003G002082P05AtanRatio_exact q11EdgeS003G002082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G002082P05AtanSeries.lo = N3.frac (-56168016326013443385856369212656502559199628754304907713562910380329479193201581145421334780327632681351128218552004694729542951129087200785429619304188085) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1aad8ce0cfdcfc0a
  have hBridge9 : q11EdgeS003G002082P05AtanSeries.hi = N3.frac (-56168016325508229336206301742245713675047698298860339433701149531817491399645105028412282931581767217192096725122624268843089228903879114184654789813319499) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82b6d35827593c08
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (-56168016326013443385856369212656502559199628754304907713562910380329479193201581145421334780327632681351128218552004694729542951129087200785429619304188085 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (36208901541540002137899610314123463041455695132543974681275992684882064804629479206471565031620084533069969098590992974626979516111982969917977150011743119067112884790471 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G002082P05AtanSeries.lo) = N3.frac (36208901541540002137899610314123463041455695132543974681275992684882064804629479206471565031620084533069969098590992974626979516111982969917977150011743119067112884790471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (-56168016325508229336206301742245713675047698298860339433701149531817491399645105028412282931581767217192096725122624268843089228903879114184654789813319499 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (36208901541780906970133305354242417956668763184472376164688202356239166452901571592068041225484385451222555204551925096071333888049774583647608410616389104775381172755257 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G002082P05AtanSeries.hi) = N3.frac (36208901541780906970133305354242417956668763184472376164688202356239166452901571592068041225484385451222555204551925096071333888049774583647608410616389104775381172755257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G002082P05AtanShifted.lo = N3.frac (36208901541540002137899610314123463041455695132543974681275992684882064804629479206471565031620084533069969098590992974626979516111982969917977150011743119067112884790471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0066e4311c2bd975
  have hBridge21 : q11EdgeS003G002082P05AtanShifted.hi = N3.frac (36208901541780906970133305354242417956668763184472376164688202356239166452901571592068041225484385451222555204551925096071333888049774583647608410616389104775381172755257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_735b6a86f21fbd44
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (36208901541540002137899610314123463041455695132543974681275992684882064804629479206471565031620084533069969098590992974626979516111982969917977150011743119067112884790471 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (36208901541540002137899610314123463041455695132543974681275992684882064804629479206471565031620084533069969098590992974626979516111982969917977150011743119067112884790471 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G002082P05AtanSeries.lo) = q11EdgeS003G002082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (36208901541780906970133305354242417956668763184472376164688202356239166452901571592068041225484385451222555204551925096071333888049774583647608410616389104775381172755257 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (36208901541780906970133305354242417956668763184472376164688202356239166452901571592068041225484385451222555204551925096071333888049774583647608410616389104775381172755257 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G002082P05AtanSeries.hi) = q11EdgeS003G002082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G002082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8d3d90092a257c7a : q11EdgeS003G002082P05AtanPositive.lo = N3.frac (367693389516751754336593965639504067411101758821873999356513358865032756576268030329817525663813315293174013329171796555892763758778700852441673327291935116476797254493383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G002082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_434ab687b5d4e0c4 : q11EdgeS003G002082P05AtanPositive.hi = N3.frac (367693389516992659170113321602585160566887023876920418451285071195464999943309957917666114954593148484316946300618397210739581254029532569744565882200339189605608088542009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G002082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P05AtanPositive_exact : atanP q11EdgeS003G002082P05AtanMagnitude = q11EdgeS003G002082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G002082P05AtanMagnitude q11EdgeS003G002082P05AtanReduced q11EdgeS003G002082P05AtanShifted q11EdgeS003G002082P05AtanPositive
    q11EdgeS003G002082P05AtanReduced_exact q11EdgeS003G002082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P05AtanMagnitude = N3.frac (3805740546916856784517) (539488384775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (539488384775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539488384774999999999 rfl
  have hInt7 : (1 : Int) * 539488384775000000000 < (3805740546916856784517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3266252162141856784516 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G002082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt16 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := rfl
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS003G002082P05AtanShifted.lo = N3.frac (36208901541540002137899610314123463041455695132543974681275992684882064804629479206471565031620084533069969098590992974626979516111982969917977150011743119067112884790471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0066e4311c2bd975
  have hBridge24 : q11EdgeS003G002082P05AtanShifted.hi = N3.frac (36208901541780906970133305354242417956668763184472376164688202356239166452901571592068041225484385451222555204551925096071333888049774583647608410616389104775381172755257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_735b6a86f21fbd44
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (36208901541780906970133305354242417956668763184472376164688202356239166452901571592068041225484385451222555204551925096071333888049774583647608410616389104775381172755257 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (367693389516751754336593965639504067411101758821873999356513358865032756576268030329817525663813315293174013329171796555892763758778700852441673327291935116476797254493383 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082P05AtanShifted.hi) = N3.frac (367693389516751754336593965639504067411101758821873999356513358865032756576268030329817525663813315293174013329171796555892763758778700852441673327291935116476797254493383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (36208901541540002137899610314123463041455695132543974681275992684882064804629479206471565031620084533069969098590992974626979516111982969917977150011743119067112884790471 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (367693389516992659170113321602585160566887023876920418451285071195464999943309957917666114954593148484316946300618397210739581254029532569744565882200339189605608088542009 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082P05AtanShifted.lo) = N3.frac (367693389516992659170113321602585160566887023876920418451285071195464999943309957917666114954593148484316946300618397210739581254029532569744565882200339189605608088542009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G002082P05AtanPositive.lo = N3.frac (367693389516751754336593965639504067411101758821873999356513358865032756576268030329817525663813315293174013329171796555892763758778700852441673327291935116476797254493383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d3d90092a257c7a
  have hBridge46 : q11EdgeS003G002082P05AtanPositive.hi = N3.frac (367693389516992659170113321602585160566887023876920418451285071195464999943309957917666114954593148484316946300618397210739581254029532569744565882200339189605608088542009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_434ab687b5d4e0c4
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (367693389516751754336593965639504067411101758821873999356513358865032756576268030329817525663813315293174013329171796555892763758778700852441673327291935116476797254493383 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (367693389516751754336593965639504067411101758821873999356513358865032756576268030329817525663813315293174013329171796555892763758778700852441673327291935116476797254493383 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082P05AtanShifted.hi) = q11EdgeS003G002082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (367693389516992659170113321602585160566887023876920418451285071195464999943309957917666114954593148484316946300618397210739581254029532569744565882200339189605608088542009 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (367693389516992659170113321602585160566887023876920418451285071195464999943309957917666114954593148484316946300618397210739581254029532569744565882200339189605608088542009 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082P05AtanShifted.lo) = q11EdgeS003G002082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G002082P05AtanValue_exact : atanI q11EdgeS003G002082P05AtanArgument = q11EdgeS003G002082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G002082P05AtanArgument q11EdgeS003G002082P05AtanMagnitude q11EdgeS003G002082P05AtanPositive q11EdgeS003G002082P05AtanValue
    q11EdgeS003G002082P05AtanMagnitude_exact q11EdgeS003G002082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P05AtanArgument = N3.frac (3805740546916856784517) (539488384775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (539488384775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539488384774999999999 rfl
  have hInt7 : (0 : Int) * 539488384775000000000 ≤ (3805740546916856784517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3805740546916856784517 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G002082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082P05AtanPositive.lo = N3.frac (367693389516751754336593965639504067411101758821873999356513358865032756576268030329817525663813315293174013329171796555892763758778700852441673327291935116476797254493383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d3d90092a257c7a
  have hBridge10 : q11EdgeS003G002082P05AtanPositive.hi = N3.frac (367693389516992659170113321602585160566887023876920418451285071195464999943309957917666114954593148484316946300618397210739581254029532569744565882200339189605608088542009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_434ab687b5d4e0c4
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1572277534494 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (367693389516751754336593965639504067411101758821873999356513358865032756576268030329817525663813315293174013329171796555892763758778700852441673327291935116476797254493383 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 298591282309390419657869115343358075077893035576862452962826732839049016942126138436119512553147304125535937229783163771182389992927282131542678987507423147272551006208 rfl
  have hInt13 : (367693389516751754336593965639504067411101758821873999356513358865032756576268030329817525663813315293174013329171796555892763758778700852441673327291935116476797254493383 : Int) * 1099511627776 < ((1572277534494 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 256833593310118257694781531508260164196822638779451481301004213717583570366164328459633253584580559376367088725378237550881076470758690201976966537780492576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS003G002082P05AtanPositive.lo) = N3.frac (1572277534494) 1099511627776 := root129_rdn_cert (1572277534494 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1572277534496 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (367693389516992659170113321602585160566887023876920418451285071195464999943309957917666114954593148484316946300618397210739581254029532569744565882200339189605608088542009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8044072331855104075683364498689367992875863352882354251362072454065261789959320470982526842738217937745326747073610585556054438794167278593854490426848891136250147241983 rfl
  have hInt17 : (367693389516992659170113321602585160566887023876920418451285071195464999943309957917666114954593148484316946300618397210739581254029532569744565882200339189605608088542009 : Int) * 1099511627776 ≤ (1572277534496 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 249088112260572544038756036124914154279024668462145989502604967996357357593147134127086846254395488742747297915534410129096204421957450205514654726341151108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS003G002082P05AtanPositive.hi) = N3.frac (1572277534496) 1099511627776 := root129_rup_cert (1572277534496 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G002082P05AtanValue.lo = N3.frac (786138767247) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G002082P05AtanValue.hi = N3.frac (49133672953) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1572277534494 : Int) * 549755813888 = (786138767247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G002082P05AtanPositive.lo) = q11EdgeS003G002082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1572277534496 : Int) * 34359738368 = (49133672953 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G002082P05AtanPositive.hi) = q11EdgeS003G002082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G002082P05 : EV := ⟨⟨((-311871916837 : Rat) / 549755813888), ((-623743833671 : Rat) / 1099511627776)⟩, ⟨((926507621393 : Rat) / 2199023255552), ((926507621395 : Rat) / 2199023255552)⟩, ⟨((786138767247 : Rat) / 549755813888), ((49133672953 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G002082P05AtU_exact : edge q11EdgeS003G002082P05U q11EdgeS003G002082Y = q11EdgeS003G002082P05 := by
  refine q11Edge082_exact q11EdgeS003G002082P05U q11EdgeS003G002082Y q11EdgeS003G002082P05LogArgument q11EdgeS003G002082P05AtanArgument q11EdgeS003G002082P05LogValue q11EdgeS003G002082P05AtanValue q11EdgeS003G002082P05
    q11EdgeS003G002082P05LogArgument_exact q11EdgeS003G002082P05AtanArgument_exact q11EdgeS003G002082P05LogValue_exact q11EdgeS003G002082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P05U = N3.frac (3805740546916856784517) (2522200012761552102500) := rfl
  have hBridge5 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt13 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (2522200012761552102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2522200012761552102499 rfl
  have hInt18 : (0 : Int) * 2522200012761552102500 ≤ (3805740546916856784517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3805740546916856784517 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G002082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008880005104620841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008880005104620840 rfl
  have hInt22 : (0 : Int) * 1008880005104620841 ≤ (215795353910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215795353910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G002082P05LogValue.lo = N3.frac (926507621393) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G002082P05LogValue.hi = N3.frac (926507621395) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (926507621393 : Int) * (2199023255552 : Int) = (926507621393 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P05LogValue.lo) = N3.frac (926507621393) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (926507621395 : Int) * (2199023255552 : Int) = (926507621395 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P05LogValue.hi) = N3.frac (926507621395) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G002082P05AtanValue.lo = N3.frac (786138767247) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G002082P05AtanValue.hi = N3.frac (49133672953) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((926507621393 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1272515634159 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1272515634159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2522200012761552102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3805740546916856784517 : Int) * (-1272515634159 : Int) * (5546376483216204250336020398080000 : Int) = (-4842864345504523503396631867516203 : Int) * 2522200012761552102500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4842864345504523503396631867516203) (5546376483216204250336020398080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4333106627512659570575015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (215795353910000000 : Int) * (786138767247 : Int) * (4333106627512659570575015936 : Int) = (1325352292972167823326328125 : Int) * 1008880005104620841 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G002082Y * q11EdgeS003G002082P05AtanValue.lo) = N3.frac (1325352292972167823326328125) (4333106627512659570575015936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4333106627512659570575015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4842864345504523503396631867516203 : Int) * 4333106627512659570575015936 + (1325352292972167823326328125 : Int) * 5546376483216204250336020398080000) * (5546376483216204250336020398080000 : Int) = (-3146413410500148689538931867516203 : Int) * 5546376483216204250336020398080000 * 4333106627512659570575015936 := rfl
  have hBridge57 : ((q11EdgeS003G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P05AtanValue.lo)) = N3.frac (-3146413410500148689538931867516203) (5546376483216204250336020398080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((926507621395 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1272515634157 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1272515634157) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2522200012761552102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3805740546916856784517 : Int) * (-1272515634157 : Int) * (5546376483216204250336020398080000 : Int) = (-4842864345496912022302798153947169 : Int) * 2522200012761552102500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4842864345496912022302798153947169) (5546376483216204250336020398080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (270819164219541223160938496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (215795353910000000 : Int) * (49133672953 : Int) * (270819164219541223160938496 : Int) = (82834518310865857783046875 : Int) * 1008880005104620841 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G002082Y * q11EdgeS003G002082P05AtanValue.hi) = N3.frac (82834518310865857783046875) (270819164219541223160938496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (270819164219541223160938496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4842864345496912022302798153947169 : Int) * 270819164219541223160938496 + (82834518310865857783046875 : Int) * 5546376483216204250336020398080000) * (5546376483216204250336020398080000 : Int) = (-3146413410490379254905998153947169 : Int) * 5546376483216204250336020398080000 * 270819164219541223160938496 := rfl
  have hBridge77 : ((q11EdgeS003G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P05AtanValue.hi)) = N3.frac (-3146413410490379254905998153947169) (5546376483216204250336020398080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5546376483216204250336020398080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-623743833674 : Int) * 5546376483216204250336020398080000 ≤ (-3146413410500148689538931867516203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5338980578218325213982850361065472 rfl
  have hInt80 : (-3146413410500148689538931867516203 : Int) * 1099511627776 < ((-623743833674 : Int)+1) * 5546376483216204250336020398080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207395904997879036353170037014527 rfl
  have hBridge81 : (rdn ((q11EdgeS003G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P05AtanValue.lo))) = N3.frac (-623743833674) 1099511627776 := root129_rdn_cert (-623743833674 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5546376483216204250336020398080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-623743833671 : Int)-1) * 5546376483216204250336020398080000 < (-3146413410490379254905998153947169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4987834587494093177907921452793855 rfl
  have hInt84 : (-3146413410490379254905998153947169 : Int) * 1099511627776 ≤ (-623743833671 : Int) * 5546376483216204250336020398080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 558541895722111072428098945286144 rfl
  have hBridge85 : (rup ((q11EdgeS003G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P05AtanValue.hi))) = N3.frac (-623743833671) 1099511627776 := root129_rup_cert (-623743833671 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G002082P05.g.lo = N3.frac (-311871916837) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-623743833674 : Int) * 549755813888 = (-311871916837 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P05AtanValue.lo))) = q11EdgeS003G002082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G002082P05.g.hi = N3.frac (-623743833671) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-623743833671 : Int) * 1099511627776 = (-623743833671 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P05AtanValue.hi))) = q11EdgeS003G002082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G002082P05.l.lo = N3.frac (926507621393) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (926507621393 : Int) * 2199023255552 = (926507621393 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P05LogValue.lo) = q11EdgeS003G002082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G002082P05.l.hi = N3.frac (926507621395) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (926507621395 : Int) * 2199023255552 = (926507621395 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P05LogValue.hi) = q11EdgeS003G002082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G002082P05.a.lo = N3.frac (786138767247) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (786138767247 : Int) * 549755813888 = (786138767247 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G002082P05AtanValue.lo = q11EdgeS003G002082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G002082P05.a.hi = N3.frac (49133672953) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (49133672953 : Int) * 34359738368 = (49133672953 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G002082P05AtanValue.hi = q11EdgeS003G002082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G002082P05_exact : edge (q11EdgeS003G002082X - pinnedEdge 5) q11EdgeS003G002082Y = q11EdgeS003G002082P05 := by
  rw [q11EdgeS003G002082P05U_exact]
  exact q11EdgeS003G002082P05AtU_exact

end Li2Lean.P0.Q11Data
end
