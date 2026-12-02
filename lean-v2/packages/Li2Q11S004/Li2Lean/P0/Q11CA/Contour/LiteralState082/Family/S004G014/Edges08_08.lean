/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G014.Coordinates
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
def q11EdgeS004G014082P08U : Rat := ((4936793260756937990791 : Rat) / 5603632866192731045000)
def q11EdgeS004G014082P08LogArgument : Rat := ((40199483267461624708345356859222716000805681 : Rat) / 31400701299075361992158195195706792025000000)
def q11EdgeS004G014082P08AtanArgument : Rat := ((4936793260756937990791 : Rat) / 3978386050650000000000)
theorem q11EdgeS004G014082P08U_exact : q11EdgeS004G014082X - pinnedEdge 8 = q11EdgeS004G014082P08U := by
  have hBridge1 : q11EdgeS004G014082X = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11941334343497851797041 : Int) * 32 - (40 : Int) * 5603632866192731045000) * (5603632866192731045000 : Int) = (4936793260756937990791 : Int) * 5603632866192731045000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G014082X - pinnedEdge 8) = N3.frac (4936793260756937990791) (5603632866192731045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G014082P08U = N3.frac (4936793260756937990791) (5603632866192731045000) := rfl
  have hInt9 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4936793260756937990791 : Int) * 5603632866192731045000 = (4936793260756937990791 : Int) * 5603632866192731045000 := rfl
  have hBridge12 : (q11EdgeS004G014082X - pinnedEdge 8) = q11EdgeS004G014082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G014082P08LogArgument_exact : q11EdgeS004G014082P08U ^ 2 + q11EdgeS004G014082Y ^ 2 = q11EdgeS004G014082P08LogArgument := by
  have hBridge1 : q11EdgeS004G014082P08U = N3.frac (4936793260756937990791) (5603632866192731045000) := rfl
  have hInt2 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4936793260756937990791 : Int) * (4936793260756937990791 : Int) * (31400701299075361992158195195706792025000000 : Int) = (24371927699455120342922856859222716000805681 : Int) * 5603632866192731045000 * 5603632866192731045000 := rfl
  have hBridge6 : (q11EdgeS004G014082P08U * q11EdgeS004G014082P08U) = N3.frac (24371927699455120342922856859222716000805681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P08U ^ 2) = (q11EdgeS004G014082P08U * q11EdgeS004G014082P08U) := pow_two q11EdgeS004G014082P08U
  have hBridge8 : (q11EdgeS004G014082P08U ^ 2) = N3.frac (24371927699455120342922856859222716000805681) (31400701299075361992158195195706792025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt10 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (795677210130000000 : Int) * (795677210130000000 : Int) * (1256028051963014479686327807828271681 : Int) = (633102222720260174616900000000000000 : Int) * 1120726573238546209 * 1120726573238546209 := rfl
  have hBridge14 : (q11EdgeS004G014082Y * q11EdgeS004G014082Y) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G014082Y ^ 2) = (q11EdgeS004G014082Y * q11EdgeS004G014082Y) := pow_two q11EdgeS004G014082Y
  have hBridge16 : (q11EdgeS004G014082Y ^ 2) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := hBridge15.trans hBridge14
  have hInt17 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((24371927699455120342922856859222716000805681 : Int) * 1256028051963014479686327807828271681 + (633102222720260174616900000000000000 : Int) * 31400701299075361992158195195706792025000000) * (31400701299075361992158195195706792025000000 : Int) = (40199483267461624708345356859222716000805681 : Int) * 31400701299075361992158195195706792025000000 * 1256028051963014479686327807828271681 := rfl
  have hBridge21 : ((q11EdgeS004G014082P08U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = N3.frac (40199483267461624708345356859222716000805681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G014082P08LogArgument = N3.frac (40199483267461624708345356859222716000805681) (31400701299075361992158195195706792025000000) := rfl
  have hInt23 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40199483267461624708345356859222716000805681 : Int) * 31400701299075361992158195195706792025000000 = (40199483267461624708345356859222716000805681 : Int) * 31400701299075361992158195195706792025000000 := rfl
  have hBridge26 : ((q11EdgeS004G014082P08U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = q11EdgeS004G014082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G014082P08AtanArgument_exact : q11EdgeS004G014082P08U / q11EdgeS004G014082Y = q11EdgeS004G014082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G014082P08U = N3.frac (4936793260756937990791) (5603632866192731045000) := rfl
  have hBridge2 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (795677210130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4936793260756937990791 : Int) * 1120726573238546209 * (3978386050650000000000 : Int) = (4936793260756937990791 : Int) * 5603632866192731045000 * (795677210130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G014082P08U / q11EdgeS004G014082Y) = N3.frac (4936793260756937990791) (3978386050650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G014082P08AtanArgument = N3.frac (4936793260756937990791) (3978386050650000000000) := rfl
  have hInt10 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4936793260756937990791 : Int) * 3978386050650000000000 = (4936793260756937990791 : Int) * 3978386050650000000000 := rfl
  have hBridge13 : (q11EdgeS004G014082P08U / q11EdgeS004G014082Y) = q11EdgeS004G014082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G014082P08LogK : Int := 0
def q11EdgeS004G014082P08LogDown : Rat := ((703802740935 : Rat) / 549755813888)
def q11EdgeS004G014082P08LogUp : Rat := ((1407605481871 : Rat) / 1099511627776)
def q11EdgeS004G014082P08LogY : Rat := ((154046927047 : Rat) / 1253558554823)
theorem q11EdgeS004G014082P08LogK_exact : logRed q11EdgeS004G014082P08LogArgument = q11EdgeS004G014082P08LogK := by
  have hBridge1 : q11EdgeS004G014082P08LogArgument = N3.frac (40199483267461624708345356859222716000805681) (31400701299075361992158195195706792025000000) := rfl
  have hInt2 : (31400701299075361992158195195706792025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13235584575463252153121092751588592965015279 : Int) * 40199483267461624708345356859222716000805681 + (16944324128584846054973368852584530534160099 : Int) * 31400701299075361992158195195706792025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G014082P08LogArgument.num = (40199483267461624708345356859222716000805681 : Int) ∧ q11EdgeS004G014082P08LogArgument.den = (31400701299075361992158195195706792025000000 : Nat) := N3.canonical hInt2 (-13235584575463252153121092751588592965015279) (16944324128584846054973368852584530534160099) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 40199483267461624708345356859222716000805681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40199483267461624708345356859222716000805681 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40199483267461624708345356859222716000805681 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31400701299075361992158195195706792025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31400701299075361992158195195706792025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31400701299075361992158195195706792025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40199483267461624708345356859222716000805681 : Int) * 1 * (31400701299075361992158195195706792025000000 : Int) = (40199483267461624708345356859222716000805681 : Int) * 31400701299075361992158195195706792025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G014082P08LogArgument / pow2z (0 : Int)) = N3.frac (40199483267461624708345356859222716000805681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (31400701299075361992158195195706792025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31400701299075361992158195195706792024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (40199483267461624708345356859222716000805681 : Int) * 3 ≤ (4 : Int) * 31400701299075361992158195195706792025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5004355393916573843596710205159020097582957 rfl
  have hBridge42 : (q11EdgeS004G014082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (31400701299075361992158195195706792025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31400701299075361992158195195706792024999999 rfl
  have hInt45 : (2 : Int) * 31400701299075361992158195195706792025000000 ≤ (40199483267461624708345356859222716000805681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57797047204234150140719680186254563952417043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G014082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G014082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G014082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40199483267461624708345356859222716000805681 : Int) - (Nat.log2 31400701299075361992158195195706792025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G014082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G014082P08LogDown_exact : rdn (q11EdgeS004G014082P08LogArgument / pow2z q11EdgeS004G014082P08LogK) = q11EdgeS004G014082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G014082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G014082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P08LogArgument = N3.frac (40199483267461624708345356859222716000805681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40199483267461624708345356859222716000805681 : Int) * 1 * (31400701299075361992158195195706792025000000 : Int) = (40199483267461624708345356859222716000805681 : Int) * 31400701299075361992158195195706792025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P08LogArgument / pow2z q11EdgeS004G014082P08LogK) = N3.frac (40199483267461624708345356859222716000805681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (31400701299075361992158195195706792025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1407605481870 : Int) * 31400701299075361992158195195706792025000000 ≤ (40199483267461624708345356859222716000805681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19896256269905062133197404579617157028195456 rfl
  have hInt18 : (40199483267461624708345356859222716000805681 : Int) * 1099511627776 < ((1407605481870 : Int)+1) * 31400701299075361992158195195706792025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11504445029170299858960790616089634996804543 rfl
  have hBridge19 : (rdn (q11EdgeS004G014082P08LogArgument / pow2z q11EdgeS004G014082P08LogK)) = N3.frac (1407605481870) 1099511627776 := root129_rdn_cert (1407605481870 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082P08LogDown = N3.frac (703802740935) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1407605481870 : Int) * 549755813888 = (703802740935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G014082P08LogArgument / pow2z q11EdgeS004G014082P08LogK)) = q11EdgeS004G014082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082P08LogUp_exact : rup (q11EdgeS004G014082P08LogArgument / pow2z q11EdgeS004G014082P08LogK) = q11EdgeS004G014082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G014082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G014082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P08LogArgument = N3.frac (40199483267461624708345356859222716000805681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40199483267461624708345356859222716000805681 : Int) * 1 * (31400701299075361992158195195706792025000000 : Int) = (40199483267461624708345356859222716000805681 : Int) * 31400701299075361992158195195706792025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P08LogArgument / pow2z q11EdgeS004G014082P08LogK) = N3.frac (40199483267461624708345356859222716000805681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (31400701299075361992158195195706792025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1407605481871 : Int)-1) * 31400701299075361992158195195706792025000000 < (40199483267461624708345356859222716000805681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19896256269905062133197404579617157028195455 rfl
  have hInt18 : (40199483267461624708345356859222716000805681 : Int) * 1099511627776 ≤ (1407605481871 : Int) * 31400701299075361992158195195706792025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11504445029170299858960790616089634996804544 rfl
  have hBridge19 : (rup (q11EdgeS004G014082P08LogArgument / pow2z q11EdgeS004G014082P08LogK)) = N3.frac (1407605481871) 1099511627776 := root129_rup_cert (1407605481871 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082P08LogUp = N3.frac (1407605481871) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1407605481871 : Int) * 1099511627776 = (1407605481871 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G014082P08LogArgument / pow2z q11EdgeS004G014082P08LogK)) = q11EdgeS004G014082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082P08LogY_exact : logCoordinate q11EdgeS004G014082P08LogDown = q11EdgeS004G014082P08LogY := by
  have hBridge1 : q11EdgeS004G014082P08LogDown = N3.frac (703802740935) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((703802740935 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (154046927047 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G014082P08LogDown - (1 : Rat)) = N3.frac (154046927047) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((703802740935 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1253558554823 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G014082P08LogDown + (1 : Rat)) = N3.frac (1253558554823) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (154046927047 : Int) * 549755813888 * (1253558554823 : Int) = (154046927047 : Int) * 549755813888 * (1253558554823 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G014082P08LogDown - (1 : Rat)) / (q11EdgeS004G014082P08LogDown + (1 : Rat))) = N3.frac (154046927047) (1253558554823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G014082P08LogDown = ((q11EdgeS004G014082P08LogDown - (1 : Rat)) / (q11EdgeS004G014082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G014082P08LogDown = N3.frac (154046927047) (1253558554823) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G014082P08LogY = N3.frac (154046927047) (1253558554823) := rfl
  have hInt23 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154046927047 : Int) * 1253558554823 = (154046927047 : Int) * 1253558554823 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G014082P08LogDown = q11EdgeS004G014082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G014082P08LogH0 : Rat := ((33369529164178306169217137970263021016103567012723967882610224546974065312094452055767397512026274434481924833382900360268972 : Rat) / 33200871929423962583347412128986877217695129337700148491484515017992220591595948736116190141496673900653885615174354675953785)
def q11EdgeS004G014082P08LogH1 : Rat := ((7107205889960214619591184612479664843547017537873892794472872920823330099652295054336378223511991843 : Rat) / 21128090054978418394443439047957868973307536564882376980813581077836714801630334768957896160533230665)
def q11EdgeS004G014082P08LogH2 : Rat := ((2718414079116215774965724333527627479020170613121257738466647276250276142432 : Rat) / 13445315241123637305362659974039438236722517526933415345459385379481342511385)
def q11EdgeS004G014082P08LogH3 : Rat := ((247370140904100867449258297407488130262740723977359 : Rat) / 1711243197684072253466467923695204938031379764645013)
def q11EdgeS004G014082P08LogH4 : Rat := ((17499073655662824923436500 : Rat) / 155569495986622901359571571)
def q11EdgeS004G014082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082P08LogP1 : Rat := ((23730455732623740140209 : Rat) / 1571409050369928296561329)
def q11EdgeS004G014082P08LogP2 : Rat := ((563134529278014931395391347218483942978563681 : Rat) / 2469326403584519846271959485851666577245858246241)
def q11EdgeS004G014082P08LogP3 : Rat := ((13363439018543840860561749602833831455936100233663333963468375149329 : Rat) / 3880321858910140636468300136807918683036801595074578743278321898840214289)
def q11EdgeS004G014082P08LogP4 : Rat := ((317120498065171455969914340251896988032814659311716860576708227251196880003407881772269761 : Rat) / 6097572887439658988295364804605445591142146194771248767911567410631086522837037451358700190630081)
def q11EdgeS004G014082P08LogP5 : Rat := ((7525413941243143670810357332345926244211279995851171159525591419117348899202732124133126249147171288134310920049 : Rat) / 9581781220612976214530277670703283468310282637142899997542428576621131483866074671317803792639732727461438849978168737649)
def q11EdgeS004G014082P08LogP6 : Rat := ((178581502402339972675522926963327797671919640443057677420708723729822656063413267250608565273576815565317237044483620002162963049150241 : Rat) / 15056897728735849375912309868071236891474347353719415460602951971295126138758733224389263915954814458163793689761197668422539929988361095439775521)
theorem q11EdgeS004G014082P08LogH6_exact : hsum (q11EdgeS004G014082P08LogY ^ 2) 6 0 = q11EdgeS004G014082P08LogH6 := by
  have hBridge1 : q11EdgeS004G014082P08LogY = N3.frac (154046927047) (1253558554823) := rfl
  have hInt2 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154046927047 : Int) * (154046927047 : Int) * (1571409050369928296561329 : Int) = (23730455732623740140209 : Int) * 1253558554823 * 1253558554823 := rfl
  have hBridge6 : (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) = N3.frac (23730455732623740140209) (1571409050369928296561329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P08LogY ^ 2) = (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) := pow_two q11EdgeS004G014082P08LogY
  have hBridge8 : (q11EdgeS004G014082P08LogY ^ 2) = N3.frac (23730455732623740140209) (1571409050369928296561329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G014082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G014082P08LogH5_exact : hsum (q11EdgeS004G014082P08LogY ^ 2) 5 1 = q11EdgeS004G014082P08LogH5 := by
  have hBridge1 : q11EdgeS004G014082P08LogY = N3.frac (154046927047) (1253558554823) := rfl
  have hInt2 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154046927047 : Int) * (154046927047 : Int) * (1571409050369928296561329 : Int) = (23730455732623740140209 : Int) * 1253558554823 * 1253558554823 := rfl
  have hBridge6 : (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) = N3.frac (23730455732623740140209) (1571409050369928296561329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P08LogY ^ 2) = (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) := pow_two q11EdgeS004G014082P08LogY
  have hBridge8 : (q11EdgeS004G014082P08LogY ^ 2) = N3.frac (23730455732623740140209) (1571409050369928296561329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23730455732623740140209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1571409050369928296561329 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G014082P08LogY ^ 2) * q11EdgeS004G014082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082P08LogY ^ 2) * q11EdgeS004G014082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082P08LogY ^ 2) * q11EdgeS004G014082P08LogH6)) = q11EdgeS004G014082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P08LogY ^ 2) 5 0 q11EdgeS004G014082P08LogH6 q11EdgeS004G014082P08LogH5 q11EdgeS004G014082P08LogH6_exact hBridge32
theorem q11EdgeS004G014082P08LogH4_exact : hsum (q11EdgeS004G014082P08LogY ^ 2) 4 2 = q11EdgeS004G014082P08LogH4 := by
  have hBridge1 : q11EdgeS004G014082P08LogY = N3.frac (154046927047) (1253558554823) := rfl
  have hInt2 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154046927047 : Int) * (154046927047 : Int) * (1571409050369928296561329 : Int) = (23730455732623740140209 : Int) * 1253558554823 * 1253558554823 := rfl
  have hBridge6 : (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) = N3.frac (23730455732623740140209) (1571409050369928296561329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P08LogY ^ 2) = (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) := pow_two q11EdgeS004G014082P08LogY
  have hBridge8 : (q11EdgeS004G014082P08LogY ^ 2) = N3.frac (23730455732623740140209) (1571409050369928296561329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P08LogH4 = N3.frac (17499073655662824923436500) (155569495986622901359571571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17285499554069211262174619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23730455732623740140209 : Int) * (1 : Int) * (17285499554069211262174619 : Int) = (23730455732623740140209 : Int) * 1571409050369928296561329 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G014082P08LogY ^ 2) * q11EdgeS004G014082P08LogH5) = N3.frac (23730455732623740140209) (17285499554069211262174619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17285499554069211262174619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (155569495986622901359571571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17285499554069211262174619 + (23730455732623740140209 : Int) * 9) * (155569495986622901359571571 : Int) = (17499073655662824923436500 : Int) * 9 * 17285499554069211262174619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082P08LogY ^ 2) * q11EdgeS004G014082P08LogH5)) = N3.frac (17499073655662824923436500) (155569495986622901359571571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (155569495986622901359571571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155569495986622901359571571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17499073655662824923436500 : Int) * 155569495986622901359571571 = (17499073655662824923436500 : Int) * 155569495986622901359571571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082P08LogY ^ 2) * q11EdgeS004G014082P08LogH5)) = q11EdgeS004G014082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P08LogY ^ 2) 4 1 q11EdgeS004G014082P08LogH5 q11EdgeS004G014082P08LogH4 q11EdgeS004G014082P08LogH5_exact hBridge32
theorem q11EdgeS004G014082P08LogH3_exact : hsum (q11EdgeS004G014082P08LogY ^ 2) 3 3 = q11EdgeS004G014082P08LogH3 := by
  have hBridge1 : q11EdgeS004G014082P08LogY = N3.frac (154046927047) (1253558554823) := rfl
  have hInt2 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154046927047 : Int) * (154046927047 : Int) * (1571409050369928296561329 : Int) = (23730455732623740140209 : Int) * 1253558554823 * 1253558554823 := rfl
  have hBridge6 : (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) = N3.frac (23730455732623740140209) (1571409050369928296561329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P08LogY ^ 2) = (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) := pow_two q11EdgeS004G014082P08LogY
  have hBridge8 : (q11EdgeS004G014082P08LogY ^ 2) = N3.frac (23730455732623740140209) (1571409050369928296561329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P08LogH3 = N3.frac (247370140904100867449258297407488130262740723977359) (1711243197684072253466467923695204938031379764645013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P08LogH4 = N3.frac (17499073655662824923436500) (155569495986622901359571571) := rfl
  have hInt19 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (155569495986622901359571571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (244463313954867464780923989099314991147339966377859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23730455732623740140209 : Int) * (17499073655662824923436500 : Int) * (244463313954867464780923989099314991147339966377859 : Int) = (415260992747628952619186901167591302200108228500 : Int) * 1571409050369928296561329 * 155569495986622901359571571 := rfl
  have hBridge23 : ((q11EdgeS004G014082P08LogY ^ 2) * q11EdgeS004G014082P08LogH4) = N3.frac (415260992747628952619186901167591302200108228500) (244463313954867464780923989099314991147339966377859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (244463313954867464780923989099314991147339966377859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1711243197684072253466467923695204938031379764645013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 244463313954867464780923989099314991147339966377859 + (415260992747628952619186901167591302200108228500 : Int) * 7) * (1711243197684072253466467923695204938031379764645013 : Int) = (247370140904100867449258297407488130262740723977359 : Int) * 7 * 244463313954867464780923989099314991147339966377859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082P08LogY ^ 2) * q11EdgeS004G014082P08LogH4)) = N3.frac (247370140904100867449258297407488130262740723977359) (1711243197684072253466467923695204938031379764645013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1711243197684072253466467923695204938031379764645013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1711243197684072253466467923695204938031379764645013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (247370140904100867449258297407488130262740723977359 : Int) * 1711243197684072253466467923695204938031379764645013 = (247370140904100867449258297407488130262740723977359 : Int) * 1711243197684072253466467923695204938031379764645013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082P08LogY ^ 2) * q11EdgeS004G014082P08LogH4)) = q11EdgeS004G014082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P08LogY ^ 2) 3 2 q11EdgeS004G014082P08LogH4 q11EdgeS004G014082P08LogH3 q11EdgeS004G014082P08LogH4_exact hBridge32
theorem q11EdgeS004G014082P08LogH2_exact : hsum (q11EdgeS004G014082P08LogY ^ 2) 2 4 = q11EdgeS004G014082P08LogH2 := by
  have hBridge1 : q11EdgeS004G014082P08LogY = N3.frac (154046927047) (1253558554823) := rfl
  have hInt2 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154046927047 : Int) * (154046927047 : Int) * (1571409050369928296561329 : Int) = (23730455732623740140209 : Int) * 1253558554823 * 1253558554823 := rfl
  have hBridge6 : (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) = N3.frac (23730455732623740140209) (1571409050369928296561329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P08LogY ^ 2) = (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) := pow_two q11EdgeS004G014082P08LogY
  have hBridge8 : (q11EdgeS004G014082P08LogY ^ 2) = N3.frac (23730455732623740140209) (1571409050369928296561329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P08LogH2 = N3.frac (2718414079116215774965724333527627479020170613121257738466647276250276142432) (13445315241123637305362659974039438236722517526933415345459385379481342511385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P08LogH3 = N3.frac (247370140904100867449258297407488130262740723977359) (1711243197684072253466467923695204938031379764645013) := rfl
  have hInt19 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1711243197684072253466467923695204938031379764645013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2689063048224727461072531994807887647344503505386683069091877075896268502277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23730455732623740140209 : Int) * (247370140904100867449258297407488130262740723977359 : Int) * (2689063048224727461072531994807887647344503505386683069091877075896268502277 : Int) = (5870206178297662778638467743947966335133421546914933874954040070801528031 : Int) * 1571409050369928296561329 * 1711243197684072253466467923695204938031379764645013 := rfl
  have hBridge23 : ((q11EdgeS004G014082P08LogY ^ 2) * q11EdgeS004G014082P08LogH3) = N3.frac (5870206178297662778638467743947966335133421546914933874954040070801528031) (2689063048224727461072531994807887647344503505386683069091877075896268502277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2689063048224727461072531994807887647344503505386683069091877075896268502277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13445315241123637305362659974039438236722517526933415345459385379481342511385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2689063048224727461072531994807887647344503505386683069091877075896268502277 + (5870206178297662778638467743947966335133421546914933874954040070801528031 : Int) * 5) * (13445315241123637305362659974039438236722517526933415345459385379481342511385 : Int) = (2718414079116215774965724333527627479020170613121257738466647276250276142432 : Int) * 5 * 2689063048224727461072531994807887647344503505386683069091877075896268502277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082P08LogY ^ 2) * q11EdgeS004G014082P08LogH3)) = N3.frac (2718414079116215774965724333527627479020170613121257738466647276250276142432) (13445315241123637305362659974039438236722517526933415345459385379481342511385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13445315241123637305362659974039438236722517526933415345459385379481342511385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13445315241123637305362659974039438236722517526933415345459385379481342511385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2718414079116215774965724333527627479020170613121257738466647276250276142432 : Int) * 13445315241123637305362659974039438236722517526933415345459385379481342511385 = (2718414079116215774965724333527627479020170613121257738466647276250276142432 : Int) * 13445315241123637305362659974039438236722517526933415345459385379481342511385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082P08LogY ^ 2) * q11EdgeS004G014082P08LogH3)) = q11EdgeS004G014082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P08LogY ^ 2) 2 3 q11EdgeS004G014082P08LogH3 q11EdgeS004G014082P08LogH2 q11EdgeS004G014082P08LogH3_exact hBridge32
theorem q11EdgeS004G014082P08LogH1_exact : hsum (q11EdgeS004G014082P08LogY ^ 2) 1 5 = q11EdgeS004G014082P08LogH1 := by
  have hBridge1 : q11EdgeS004G014082P08LogY = N3.frac (154046927047) (1253558554823) := rfl
  have hInt2 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154046927047 : Int) * (154046927047 : Int) * (1571409050369928296561329 : Int) = (23730455732623740140209 : Int) * 1253558554823 * 1253558554823 := rfl
  have hBridge6 : (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) = N3.frac (23730455732623740140209) (1571409050369928296561329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P08LogY ^ 2) = (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) := pow_two q11EdgeS004G014082P08LogY
  have hBridge8 : (q11EdgeS004G014082P08LogY ^ 2) = N3.frac (23730455732623740140209) (1571409050369928296561329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P08LogH1 = N3.frac (7107205889960214619591184612479664843547017537873892794472872920823330099652295054336378223511991843) (21128090054978418394443439047957868973307536564882376980813581077836714801630334768957896160533230665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P08LogH2 = N3.frac (2718414079116215774965724333527627479020170613121257738466647276250276142432) (13445315241123637305362659974039438236722517526933415345459385379481342511385) := rfl
  have hInt19 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13445315241123637305362659974039438236722517526933415345459385379481342511385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21128090054978418394443439047957868973307536564882376980813581077836714801630334768957896160533230665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23730455732623740140209 : Int) * (2718414079116215774965724333527627479020170613121257738466647276250276142432 : Int) * (21128090054978418394443439047957868973307536564882376980813581077836714801630334768957896160533230665 : Int) = (64509204967408488110038263160375185777838682913100467535012561544425165775516798017079503334248288 : Int) * 1571409050369928296561329 * 13445315241123637305362659974039438236722517526933415345459385379481342511385 := rfl
  have hBridge23 : ((q11EdgeS004G014082P08LogY ^ 2) * q11EdgeS004G014082P08LogH2) = N3.frac (64509204967408488110038263160375185777838682913100467535012561544425165775516798017079503334248288) (21128090054978418394443439047957868973307536564882376980813581077836714801630334768957896160533230665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21128090054978418394443439047957868973307536564882376980813581077836714801630334768957896160533230665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21128090054978418394443439047957868973307536564882376980813581077836714801630334768957896160533230665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21128090054978418394443439047957868973307536564882376980813581077836714801630334768957896160533230665 + (64509204967408488110038263160375185777838682913100467535012561544425165775516798017079503334248288 : Int) * 3) * (21128090054978418394443439047957868973307536564882376980813581077836714801630334768957896160533230665 : Int) = (7107205889960214619591184612479664843547017537873892794472872920823330099652295054336378223511991843 : Int) * 3 * 21128090054978418394443439047957868973307536564882376980813581077836714801630334768957896160533230665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082P08LogY ^ 2) * q11EdgeS004G014082P08LogH2)) = N3.frac (7107205889960214619591184612479664843547017537873892794472872920823330099652295054336378223511991843) (21128090054978418394443439047957868973307536564882376980813581077836714801630334768957896160533230665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21128090054978418394443439047957868973307536564882376980813581077836714801630334768957896160533230665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21128090054978418394443439047957868973307536564882376980813581077836714801630334768957896160533230665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7107205889960214619591184612479664843547017537873892794472872920823330099652295054336378223511991843 : Int) * 21128090054978418394443439047957868973307536564882376980813581077836714801630334768957896160533230665 = (7107205889960214619591184612479664843547017537873892794472872920823330099652295054336378223511991843 : Int) * 21128090054978418394443439047957868973307536564882376980813581077836714801630334768957896160533230665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082P08LogY ^ 2) * q11EdgeS004G014082P08LogH2)) = q11EdgeS004G014082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P08LogY ^ 2) 1 4 q11EdgeS004G014082P08LogH2 q11EdgeS004G014082P08LogH1 q11EdgeS004G014082P08LogH2_exact hBridge32
theorem q11EdgeS004G014082P08LogH0_exact : hsum (q11EdgeS004G014082P08LogY ^ 2) 0 6 = q11EdgeS004G014082P08LogH0 := by
  have hBridge1 : q11EdgeS004G014082P08LogY = N3.frac (154046927047) (1253558554823) := rfl
  have hInt2 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (154046927047 : Int) * (154046927047 : Int) * (1571409050369928296561329 : Int) = (23730455732623740140209 : Int) * 1253558554823 * 1253558554823 := rfl
  have hBridge6 : (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) = N3.frac (23730455732623740140209) (1571409050369928296561329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P08LogY ^ 2) = (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) := pow_two q11EdgeS004G014082P08LogY
  have hBridge8 : (q11EdgeS004G014082P08LogY ^ 2) = N3.frac (23730455732623740140209) (1571409050369928296561329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P08LogH0 = N3.frac (33369529164178306169217137970263021016103567012723967882610224546974065312094452055767397512026274434481924833382900360268972) (33200871929423962583347412128986877217695129337700148491484515017992220591595948736116190141496673900653885615174354675953785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P08LogH1 = N3.frac (7107205889960214619591184612479664843547017537873892794472872920823330099652295054336378223511991843) (21128090054978418394443439047957868973307536564882376980813581077836714801630334768957896160533230665) := rfl
  have hInt19 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21128090054978418394443439047957868973307536564882376980813581077836714801630334768957896160533230665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33200871929423962583347412128986877217695129337700148491484515017992220591595948736116190141496673900653885615174354675953785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23730455732623740140209 : Int) * (7107205889960214619591184612479664843547017537873892794472872920823330099652295054336378223511991843 : Int) * (33200871929423962583347412128986877217695129337700148491484515017992220591595948736116190141496673900653885615174354675953785 : Int) = (168657234754343585869725841276143798408437675023819391125709528981844720498503319651207370529600533828039218208545684315187 : Int) * 1571409050369928296561329 * 21128090054978418394443439047957868973307536564882376980813581077836714801630334768957896160533230665 := rfl
  have hBridge23 : ((q11EdgeS004G014082P08LogY ^ 2) * q11EdgeS004G014082P08LogH1) = N3.frac (168657234754343585869725841276143798408437675023819391125709528981844720498503319651207370529600533828039218208545684315187) (33200871929423962583347412128986877217695129337700148491484515017992220591595948736116190141496673900653885615174354675953785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33200871929423962583347412128986877217695129337700148491484515017992220591595948736116190141496673900653885615174354675953785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33200871929423962583347412128986877217695129337700148491484515017992220591595948736116190141496673900653885615174354675953785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33200871929423962583347412128986877217695129337700148491484515017992220591595948736116190141496673900653885615174354675953785 + (168657234754343585869725841276143798408437675023819391125709528981844720498503319651207370529600533828039218208545684315187 : Int) * 1) * (33200871929423962583347412128986877217695129337700148491484515017992220591595948736116190141496673900653885615174354675953785 : Int) = (33369529164178306169217137970263021016103567012723967882610224546974065312094452055767397512026274434481924833382900360268972 : Int) * 1 * 33200871929423962583347412128986877217695129337700148491484515017992220591595948736116190141496673900653885615174354675953785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082P08LogY ^ 2) * q11EdgeS004G014082P08LogH1)) = N3.frac (33369529164178306169217137970263021016103567012723967882610224546974065312094452055767397512026274434481924833382900360268972) (33200871929423962583347412128986877217695129337700148491484515017992220591595948736116190141496673900653885615174354675953785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33200871929423962583347412128986877217695129337700148491484515017992220591595948736116190141496673900653885615174354675953785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33200871929423962583347412128986877217695129337700148491484515017992220591595948736116190141496673900653885615174354675953785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33369529164178306169217137970263021016103567012723967882610224546974065312094452055767397512026274434481924833382900360268972 : Int) * 33200871929423962583347412128986877217695129337700148491484515017992220591595948736116190141496673900653885615174354675953785 = (33369529164178306169217137970263021016103567012723967882610224546974065312094452055767397512026274434481924833382900360268972 : Int) * 33200871929423962583347412128986877217695129337700148491484515017992220591595948736116190141496673900653885615174354675953785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082P08LogY ^ 2) * q11EdgeS004G014082P08LogH1)) = q11EdgeS004G014082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P08LogY ^ 2) 0 5 q11EdgeS004G014082P08LogH1 q11EdgeS004G014082P08LogH0 q11EdgeS004G014082P08LogH1_exact hBridge32
theorem q11EdgeS004G014082P08LogP0_exact : (q11EdgeS004G014082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G014082P08LogP0 := by
  have hBridge1 : q11EdgeS004G014082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G014082P08LogP1_exact : (q11EdgeS004G014082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G014082P08LogP1 := by
  have hBridge1 : q11EdgeS004G014082P08LogP1 = N3.frac (23730455732623740140209) (1571409050369928296561329) := rfl
  have hBridge2 : q11EdgeS004G014082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082P08LogY = N3.frac (154046927047) (1253558554823) := rfl
  have hInt4 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (154046927047 : Int) * (154046927047 : Int) * (1571409050369928296561329 : Int) = (23730455732623740140209 : Int) * 1253558554823 * 1253558554823 := rfl
  have hBridge8 : (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) = N3.frac (23730455732623740140209) (1571409050369928296561329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P08LogY ^ 2) = (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) := pow_two q11EdgeS004G014082P08LogY
  have hBridge10 : (q11EdgeS004G014082P08LogY ^ 2) = N3.frac (23730455732623740140209) (1571409050369928296561329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23730455732623740140209 : Int) * (1571409050369928296561329 : Int) = (23730455732623740140209 : Int) * 1 * 1571409050369928296561329 := rfl
  have hBridge15 : (q11EdgeS004G014082P08LogP0 * (q11EdgeS004G014082P08LogY ^ 2)) = N3.frac (23730455732623740140209) (1571409050369928296561329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23730455732623740140209 : Int) * 1571409050369928296561329 = (23730455732623740140209 : Int) * 1571409050369928296561329 := rfl
  have hBridge19 : (q11EdgeS004G014082P08LogP0 * (q11EdgeS004G014082P08LogY ^ 2)) = q11EdgeS004G014082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P08LogY ^ 2) 0 q11EdgeS004G014082P08LogP0 q11EdgeS004G014082P08LogP1 q11EdgeS004G014082P08LogP0_exact hBridge19
theorem q11EdgeS004G014082P08LogP2_exact : (q11EdgeS004G014082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G014082P08LogP2 := by
  have hBridge1 : q11EdgeS004G014082P08LogP2 = N3.frac (563134529278014931395391347218483942978563681) (2469326403584519846271959485851666577245858246241) := rfl
  have hBridge2 : q11EdgeS004G014082P08LogP1 = N3.frac (23730455732623740140209) (1571409050369928296561329) := rfl
  have hBridge3 : q11EdgeS004G014082P08LogY = N3.frac (154046927047) (1253558554823) := rfl
  have hInt4 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (154046927047 : Int) * (154046927047 : Int) * (1571409050369928296561329 : Int) = (23730455732623740140209 : Int) * 1253558554823 * 1253558554823 := rfl
  have hBridge8 : (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) = N3.frac (23730455732623740140209) (1571409050369928296561329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P08LogY ^ 2) = (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) := pow_two q11EdgeS004G014082P08LogY
  have hBridge10 : (q11EdgeS004G014082P08LogY ^ 2) = N3.frac (23730455732623740140209) (1571409050369928296561329) := hBridge9.trans hBridge8
  have hInt11 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2469326403584519846271959485851666577245858246241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23730455732623740140209 : Int) * (23730455732623740140209 : Int) * (2469326403584519846271959485851666577245858246241 : Int) = (563134529278014931395391347218483942978563681 : Int) * 1571409050369928296561329 * 1571409050369928296561329 := rfl
  have hBridge15 : (q11EdgeS004G014082P08LogP1 * (q11EdgeS004G014082P08LogY ^ 2)) = N3.frac (563134529278014931395391347218483942978563681) (2469326403584519846271959485851666577245858246241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2469326403584519846271959485851666577245858246241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2469326403584519846271959485851666577245858246241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (563134529278014931395391347218483942978563681 : Int) * 2469326403584519846271959485851666577245858246241 = (563134529278014931395391347218483942978563681 : Int) * 2469326403584519846271959485851666577245858246241 := rfl
  have hBridge19 : (q11EdgeS004G014082P08LogP1 * (q11EdgeS004G014082P08LogY ^ 2)) = q11EdgeS004G014082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P08LogY ^ 2) 1 q11EdgeS004G014082P08LogP1 q11EdgeS004G014082P08LogP2 q11EdgeS004G014082P08LogP1_exact hBridge19
theorem q11EdgeS004G014082P08LogP3_exact : (q11EdgeS004G014082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G014082P08LogP3 := by
  have hBridge1 : q11EdgeS004G014082P08LogP3 = N3.frac (13363439018543840860561749602833831455936100233663333963468375149329) (3880321858910140636468300136807918683036801595074578743278321898840214289) := rfl
  have hBridge2 : q11EdgeS004G014082P08LogP2 = N3.frac (563134529278014931395391347218483942978563681) (2469326403584519846271959485851666577245858246241) := rfl
  have hBridge3 : q11EdgeS004G014082P08LogY = N3.frac (154046927047) (1253558554823) := rfl
  have hInt4 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (154046927047 : Int) * (154046927047 : Int) * (1571409050369928296561329 : Int) = (23730455732623740140209 : Int) * 1253558554823 * 1253558554823 := rfl
  have hBridge8 : (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) = N3.frac (23730455732623740140209) (1571409050369928296561329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P08LogY ^ 2) = (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) := pow_two q11EdgeS004G014082P08LogY
  have hBridge10 : (q11EdgeS004G014082P08LogY ^ 2) = N3.frac (23730455732623740140209) (1571409050369928296561329) := hBridge9.trans hBridge8
  have hInt11 : (2469326403584519846271959485851666577245858246241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3880321858910140636468300136807918683036801595074578743278321898840214289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (563134529278014931395391347218483942978563681 : Int) * (23730455732623740140209 : Int) * (3880321858910140636468300136807918683036801595074578743278321898840214289 : Int) = (13363439018543840860561749602833831455936100233663333963468375149329 : Int) * 2469326403584519846271959485851666577245858246241 * 1571409050369928296561329 := rfl
  have hBridge15 : (q11EdgeS004G014082P08LogP2 * (q11EdgeS004G014082P08LogY ^ 2)) = N3.frac (13363439018543840860561749602833831455936100233663333963468375149329) (3880321858910140636468300136807918683036801595074578743278321898840214289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3880321858910140636468300136807918683036801595074578743278321898840214289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3880321858910140636468300136807918683036801595074578743278321898840214289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13363439018543840860561749602833831455936100233663333963468375149329 : Int) * 3880321858910140636468300136807918683036801595074578743278321898840214289 = (13363439018543840860561749602833831455936100233663333963468375149329 : Int) * 3880321858910140636468300136807918683036801595074578743278321898840214289 := rfl
  have hBridge19 : (q11EdgeS004G014082P08LogP2 * (q11EdgeS004G014082P08LogY ^ 2)) = q11EdgeS004G014082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P08LogY ^ 2) 2 q11EdgeS004G014082P08LogP2 q11EdgeS004G014082P08LogP3 q11EdgeS004G014082P08LogP2_exact hBridge19
theorem q11EdgeS004G014082P08LogP4_exact : (q11EdgeS004G014082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G014082P08LogP4 := by
  have hBridge1 : q11EdgeS004G014082P08LogP4 = N3.frac (317120498065171455969914340251896988032814659311716860576708227251196880003407881772269761) (6097572887439658988295364804605445591142146194771248767911567410631086522837037451358700190630081) := rfl
  have hBridge2 : q11EdgeS004G014082P08LogP3 = N3.frac (13363439018543840860561749602833831455936100233663333963468375149329) (3880321858910140636468300136807918683036801595074578743278321898840214289) := rfl
  have hBridge3 : q11EdgeS004G014082P08LogY = N3.frac (154046927047) (1253558554823) := rfl
  have hInt4 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (154046927047 : Int) * (154046927047 : Int) * (1571409050369928296561329 : Int) = (23730455732623740140209 : Int) * 1253558554823 * 1253558554823 := rfl
  have hBridge8 : (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) = N3.frac (23730455732623740140209) (1571409050369928296561329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P08LogY ^ 2) = (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) := pow_two q11EdgeS004G014082P08LogY
  have hBridge10 : (q11EdgeS004G014082P08LogY ^ 2) = N3.frac (23730455732623740140209) (1571409050369928296561329) := hBridge9.trans hBridge8
  have hInt11 : (3880321858910140636468300136807918683036801595074578743278321898840214289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6097572887439658988295364804605445591142146194771248767911567410631086522837037451358700190630081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13363439018543840860561749602833831455936100233663333963468375149329 : Int) * (23730455732623740140209 : Int) * (6097572887439658988295364804605445591142146194771248767911567410631086522837037451358700190630081 : Int) = (317120498065171455969914340251896988032814659311716860576708227251196880003407881772269761 : Int) * 3880321858910140636468300136807918683036801595074578743278321898840214289 * 1571409050369928296561329 := rfl
  have hBridge15 : (q11EdgeS004G014082P08LogP3 * (q11EdgeS004G014082P08LogY ^ 2)) = N3.frac (317120498065171455969914340251896988032814659311716860576708227251196880003407881772269761) (6097572887439658988295364804605445591142146194771248767911567410631086522837037451358700190630081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6097572887439658988295364804605445591142146194771248767911567410631086522837037451358700190630081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6097572887439658988295364804605445591142146194771248767911567410631086522837037451358700190630081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (317120498065171455969914340251896988032814659311716860576708227251196880003407881772269761 : Int) * 6097572887439658988295364804605445591142146194771248767911567410631086522837037451358700190630081 = (317120498065171455969914340251896988032814659311716860576708227251196880003407881772269761 : Int) * 6097572887439658988295364804605445591142146194771248767911567410631086522837037451358700190630081 := rfl
  have hBridge19 : (q11EdgeS004G014082P08LogP3 * (q11EdgeS004G014082P08LogY ^ 2)) = q11EdgeS004G014082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P08LogY ^ 2) 3 q11EdgeS004G014082P08LogP3 q11EdgeS004G014082P08LogP4 q11EdgeS004G014082P08LogP3_exact hBridge19
theorem q11EdgeS004G014082P08LogP5_exact : (q11EdgeS004G014082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G014082P08LogP5 := by
  have hBridge1 : q11EdgeS004G014082P08LogP5 = N3.frac (7525413941243143670810357332345926244211279995851171159525591419117348899202732124133126249147171288134310920049) (9581781220612976214530277670703283468310282637142899997542428576621131483866074671317803792639732727461438849978168737649) := rfl
  have hBridge2 : q11EdgeS004G014082P08LogP4 = N3.frac (317120498065171455969914340251896988032814659311716860576708227251196880003407881772269761) (6097572887439658988295364804605445591142146194771248767911567410631086522837037451358700190630081) := rfl
  have hBridge3 : q11EdgeS004G014082P08LogY = N3.frac (154046927047) (1253558554823) := rfl
  have hInt4 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (154046927047 : Int) * (154046927047 : Int) * (1571409050369928296561329 : Int) = (23730455732623740140209 : Int) * 1253558554823 * 1253558554823 := rfl
  have hBridge8 : (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) = N3.frac (23730455732623740140209) (1571409050369928296561329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P08LogY ^ 2) = (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) := pow_two q11EdgeS004G014082P08LogY
  have hBridge10 : (q11EdgeS004G014082P08LogY ^ 2) = N3.frac (23730455732623740140209) (1571409050369928296561329) := hBridge9.trans hBridge8
  have hInt11 : (6097572887439658988295364804605445591142146194771248767911567410631086522837037451358700190630081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9581781220612976214530277670703283468310282637142899997542428576621131483866074671317803792639732727461438849978168737649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317120498065171455969914340251896988032814659311716860576708227251196880003407881772269761 : Int) * (23730455732623740140209 : Int) * (9581781220612976214530277670703283468310282637142899997542428576621131483866074671317803792639732727461438849978168737649 : Int) = (7525413941243143670810357332345926244211279995851171159525591419117348899202732124133126249147171288134310920049 : Int) * 6097572887439658988295364804605445591142146194771248767911567410631086522837037451358700190630081 * 1571409050369928296561329 := rfl
  have hBridge15 : (q11EdgeS004G014082P08LogP4 * (q11EdgeS004G014082P08LogY ^ 2)) = N3.frac (7525413941243143670810357332345926244211279995851171159525591419117348899202732124133126249147171288134310920049) (9581781220612976214530277670703283468310282637142899997542428576621131483866074671317803792639732727461438849978168737649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9581781220612976214530277670703283468310282637142899997542428576621131483866074671317803792639732727461438849978168737649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9581781220612976214530277670703283468310282637142899997542428576621131483866074671317803792639732727461438849978168737649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7525413941243143670810357332345926244211279995851171159525591419117348899202732124133126249147171288134310920049 : Int) * 9581781220612976214530277670703283468310282637142899997542428576621131483866074671317803792639732727461438849978168737649 = (7525413941243143670810357332345926244211279995851171159525591419117348899202732124133126249147171288134310920049 : Int) * 9581781220612976214530277670703283468310282637142899997542428576621131483866074671317803792639732727461438849978168737649 := rfl
  have hBridge19 : (q11EdgeS004G014082P08LogP4 * (q11EdgeS004G014082P08LogY ^ 2)) = q11EdgeS004G014082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P08LogY ^ 2) 4 q11EdgeS004G014082P08LogP4 q11EdgeS004G014082P08LogP5 q11EdgeS004G014082P08LogP4_exact hBridge19
theorem q11EdgeS004G014082P08LogP6_exact : (q11EdgeS004G014082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G014082P08LogP6 := by
  have hBridge1 : q11EdgeS004G014082P08LogP6 = N3.frac (178581502402339972675522926963327797671919640443057677420708723729822656063413267250608565273576815565317237044483620002162963049150241) (15056897728735849375912309868071236891474347353719415460602951971295126138758733224389263915954814458163793689761197668422539929988361095439775521) := rfl
  have hBridge2 : q11EdgeS004G014082P08LogP5 = N3.frac (7525413941243143670810357332345926244211279995851171159525591419117348899202732124133126249147171288134310920049) (9581781220612976214530277670703283468310282637142899997542428576621131483866074671317803792639732727461438849978168737649) := rfl
  have hBridge3 : q11EdgeS004G014082P08LogY = N3.frac (154046927047) (1253558554823) := rfl
  have hInt4 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (154046927047 : Int) * (154046927047 : Int) * (1571409050369928296561329 : Int) = (23730455732623740140209 : Int) * 1253558554823 * 1253558554823 := rfl
  have hBridge8 : (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) = N3.frac (23730455732623740140209) (1571409050369928296561329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P08LogY ^ 2) = (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) := pow_two q11EdgeS004G014082P08LogY
  have hBridge10 : (q11EdgeS004G014082P08LogY ^ 2) = N3.frac (23730455732623740140209) (1571409050369928296561329) := hBridge9.trans hBridge8
  have hInt11 : (9581781220612976214530277670703283468310282637142899997542428576621131483866074671317803792639732727461438849978168737649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15056897728735849375912309868071236891474347353719415460602951971295126138758733224389263915954814458163793689761197668422539929988361095439775521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7525413941243143670810357332345926244211279995851171159525591419117348899202732124133126249147171288134310920049 : Int) * (23730455732623740140209 : Int) * (15056897728735849375912309868071236891474347353719415460602951971295126138758733224389263915954814458163793689761197668422539929988361095439775521 : Int) = (178581502402339972675522926963327797671919640443057677420708723729822656063413267250608565273576815565317237044483620002162963049150241 : Int) * 9581781220612976214530277670703283468310282637142899997542428576621131483866074671317803792639732727461438849978168737649 * 1571409050369928296561329 := rfl
  have hBridge15 : (q11EdgeS004G014082P08LogP5 * (q11EdgeS004G014082P08LogY ^ 2)) = N3.frac (178581502402339972675522926963327797671919640443057677420708723729822656063413267250608565273576815565317237044483620002162963049150241) (15056897728735849375912309868071236891474347353719415460602951971295126138758733224389263915954814458163793689761197668422539929988361095439775521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15056897728735849375912309868071236891474347353719415460602951971295126138758733224389263915954814458163793689761197668422539929988361095439775521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15056897728735849375912309868071236891474347353719415460602951971295126138758733224389263915954814458163793689761197668422539929988361095439775521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178581502402339972675522926963327797671919640443057677420708723729822656063413267250608565273576815565317237044483620002162963049150241 : Int) * 15056897728735849375912309868071236891474347353719415460602951971295126138758733224389263915954814458163793689761197668422539929988361095439775521 = (178581502402339972675522926963327797671919640443057677420708723729822656063413267250608565273576815565317237044483620002162963049150241 : Int) * 15056897728735849375912309868071236891474347353719415460602951971295126138758733224389263915954814458163793689761197668422539929988361095439775521 := rfl
  have hBridge19 : (q11EdgeS004G014082P08LogP5 * (q11EdgeS004G014082P08LogY ^ 2)) = q11EdgeS004G014082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P08LogY ^ 2) 5 q11EdgeS004G014082P08LogP5 q11EdgeS004G014082P08LogP6 q11EdgeS004G014082P08LogP5_exact hBridge19
def q11EdgeS004G014082P08LogPositive : QI := ⟨((271605666293 : Rat) / 1099511627776), ((271605666301 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G014082P08LogPositive_exact : logPos q11EdgeS004G014082P08LogArgument q11EdgeS004G014082P08LogK = q11EdgeS004G014082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G014082P08LogArgument q11EdgeS004G014082P08LogK q11EdgeS004G014082P08LogDown q11EdgeS004G014082P08LogUp q11EdgeS004G014082P08LogY q11EdgeS004G014082P08LogH0 q11EdgeS004G014082P08LogP6 q11EdgeS004G014082P08LogPositive
    q11EdgeS004G014082P08LogDown_exact q11EdgeS004G014082P08LogUp_exact q11EdgeS004G014082P08LogY_exact q11EdgeS004G014082P08LogH0_exact q11EdgeS004G014082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P08LogDown = N3.frac (703802740935) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G014082P08LogUp = N3.frac (1407605481871) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082P08LogY = N3.frac (154046927047) (1253558554823) := rfl
  have hBridge7 : q11EdgeS004G014082P08LogH0 = N3.frac (33369529164178306169217137970263021016103567012723967882610224546974065312094452055767397512026274434481924833382900360268972) (33200871929423962583347412128986877217695129337700148491484515017992220591595948736116190141496673900653885615174354675953785) := rfl
  have hBridge8 : q11EdgeS004G014082P08LogP6 = N3.frac (178581502402339972675522926963327797671919640443057677420708723729822656063413267250608565273576815565317237044483620002162963049150241) (15056897728735849375912309868071236891474347353719415460602951971295126138758733224389263915954814458163793689761197668422539929988361095439775521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (703802740935 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703802740934 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G014082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1253558554823 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253558554822 rfl
  have hInt15 : (0 : Int) * 1253558554823 ≤ (154046927047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154046927047 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G014082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33200871929423962583347412128986877217695129337700148491484515017992220591595948736116190141496673900653885615174354675953785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41619237034712210186847007634149771472145649495573467273497832167837367887857639596787404699587250417164987126477512366760259193736855055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (154046927047 : Int) * (33369529164178306169217137970263021016103567012723967882610224546974065312094452055767397512026274434481924833382900360268972 : Int) * (41619237034712210186847007634149771472145649495573467273497832167837367887857639596787404699587250417164987126477512366760259193736855055 : Int) = (5140473424746914416149422490007241253869533999805564801160828320724002463733227342608239460136160802955838256048273282015624346981685684 : Int) * 1253558554823 * 33200871929423962583347412128986877217695129337700148491484515017992220591595948736116190141496673900653885615174354675953785 := rfl
  have hBridge21 : (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogH0) = N3.frac (5140473424746914416149422490007241253869533999805564801160828320724002463733227342608239460136160802955838256048273282015624346981685684) (41619237034712210186847007634149771472145649495573467273497832167837367887857639596787404699587250417164987126477512366760259193736855055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (41619237034712210186847007634149771472145649495573467273497832167837367887857639596787404699587250417164987126477512366760259193736855055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41619237034712210186847007634149771472145649495573467273497832167837367887857639596787404699587250417164987126477512366760259193736855055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5140473424746914416149422490007241253869533999805564801160828320724002463733227342608239460136160802955838256048273282015624346981685684 : Int) * (41619237034712210186847007634149771472145649495573467273497832167837367887857639596787404699587250417164987126477512366760259193736855055 : Int) = (10280946849493828832298844980014482507739067999611129602321656641448004927466454685216478920272321605911676512096546564031248693963371368 : Int) * 1 * 41619237034712210186847007634149771472145649495573467273497832167837367887857639596787404699587250417164987126477512366760259193736855055 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogH0)) = N3.frac (10280946849493828832298844980014482507739067999611129602321656641448004927466454685216478920272321605911676512096546564031248693963371368) (41619237034712210186847007634149771472145649495573467273497832167837367887857639596787404699587250417164987126477512366760259193736855055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15056897728735849375912309868071236891474347353719415460602951971295126138758733224389263915954814458163793689761197668422539929988361095439775521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (18874702956951822422380041625395141508090665758505624838629759365344397302125889787835600651281058944344911011960173761209396296755221534009762177736291887783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154046927047 : Int) * (178581502402339972675522926963327797671919640443057677420708723729822656063413267250608565273576815565317237044483620002162963049150241 : Int) * (18874702956951822422380041625395141508090665758505624838629759365344397302125889787835600651281058944344911011960173761209396296755221534009762177736291887783 : Int) = (27509931672516921012838253732495666492313381291778176791241175891444468436848395785966411921052025304140998478403174104259667951037803850669468327 : Int) * 1253558554823 * 15056897728735849375912309868071236891474347353719415460602951971295126138758733224389263915954814458163793689761197668422539929988361095439775521 := rfl
  have hBridge31 : (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogP6) = N3.frac (27509931672516921012838253732495666492313381291778176791241175891444468436848395785966411921052025304140998478403174104259667951037803850669468327) (18874702956951822422380041625395141508090665758505624838629759365344397302125889787835600651281058944344911011960173761209396296755221534009762177736291887783) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1253558554823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (154046927047 : Int) * (154046927047 : Int) * (1571409050369928296561329 : Int) = (23730455732623740140209 : Int) * 1253558554823 * 1253558554823 := rfl
  have hBridge36 : (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) = N3.frac (23730455732623740140209) (1571409050369928296561329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G014082P08LogY ^ 2) = (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogY) := pow_two q11EdgeS004G014082P08LogY
  have hBridge38 : (q11EdgeS004G014082P08LogY ^ 2) = N3.frac (23730455732623740140209) (1571409050369928296561329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1571409050369928296561329 - (23730455732623740140209 : Int) * 1) * (1571409050369928296561329 : Int) = (1547678594637304556421120 : Int) * 1 * 1571409050369928296561329 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G014082P08LogY ^ 2)) = N3.frac (1547678594637304556421120) (1571409050369928296561329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (18874702956951822422380041625395141508090665758505624838629759365344397302125889787835600651281058944344911011960173761209396296755221534009762177736291887783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1571409050369928296561329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18589668768761977504647783223461298669993400108218284079368019276553960920127497728084877512767507437640894262452278876613886443181268568341603871090792202240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1547678594637304556421120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (27509931672516921012838253732495666492313381291778176791241175891444468436848395785966411921052025304140998478403174104259667951037803850669468327 : Int) * 1571409050369928296561329 * (18589668768761977504647783223461298669993400108218284079368019276553960920127497728084877512767507437640894262452278876613886443181268568341603871090792202240 : Int) = (27509931672516921012838253732495666492313381291778176791241175891444468436848395785966411921052025304140998478403174104259667951037803850669468327 : Int) * 18874702956951822422380041625395141508090665758505624838629759365344397302125889787835600651281058944344911011960173761209396296755221534009762177736291887783 * (1547678594637304556421120 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogP6) / ((1 : Rat) - (q11EdgeS004G014082P08LogY ^ 2))) = N3.frac (27509931672516921012838253732495666492313381291778176791241175891444468436848395785966411921052025304140998478403174104259667951037803850669468327) (18589668768761977504647783223461298669993400108218284079368019276553960920127497728084877512767507437640894262452278876613886443181268568341603871090792202240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18589668768761977504647783223461298669993400108218284079368019276553960920127497728084877512767507437640894262452278876613886443181268568341603871090792202240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9294834384380988752323891611730649334996700054109142039684009638276980460063748864042438756383753718820447131226139438306943221590634284170801935545396101120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (27509931672516921012838253732495666492313381291778176791241175891444468436848395785966411921052025304140998478403174104259667951037803850669468327 : Int) * (9294834384380988752323891611730649334996700054109142039684009638276980460063748864042438756383753718820447131226139438306943221590634284170801935545396101120 : Int) = (27509931672516921012838253732495666492313381291778176791241175891444468436848395785966411921052025304140998478403174104259667951037803850669468327 : Int) * 1 * 18589668768761977504647783223461298669993400108218284079368019276553960920127497728084877512767507437640894262452278876613886443181268568341603871090792202240 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogP6) / ((1 : Rat) - (q11EdgeS004G014082P08LogY ^ 2)))) = N3.frac (27509931672516921012838253732495666492313381291778176791241175891444468436848395785966411921052025304140998478403174104259667951037803850669468327) (9294834384380988752323891611730649334996700054109142039684009638276980460063748864042438756383753718820447131226139438306943221590634284170801935545396101120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G014082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G014082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G014082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G014082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1407605481871 : Int) * 549755813888 - (703802740935 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G014082P08LogUp - q11EdgeS004G014082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1407605481870 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (703802740935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1407605481870 : Int) = (1 : Int) * 1099511627776 * (703802740935 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G014082P08LogUp - q11EdgeS004G014082P08LogDown) / q11EdgeS004G014082P08LogDown) = N3.frac (1) (1407605481870) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (41619237034712210186847007634149771472145649495573467273497832167837367887857639596787404699587250417164987126477512366760259193736855055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (9294834384380988752323891611730649334996700054109142039684009638276980460063748864042438756383753718820447131226139438306943221590634284170801935545396101120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((10280946849493828832298844980014482507739067999611129602321656641448004927466454685216478920272321605911676512096546564031248693963371368 : Int) * 9294834384380988752323891611730649334996700054109142039684009638276980460063748864042438756383753718820447131226139438306943221590634284170801935545396101120 - (27509931672516921012838253732495666492313381291778176791241175891444468436848395785966411921052025304140998478403174104259667951037803850669468327 : Int) * 41619237034712210186847007634149771472145649495573467273497832167837367887857639596787404699587250417164987126477512366760259193736855055) * (61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392 : Int) = (15153906067975989584632544447467484139054903007490405758405707963129531328105535643185331658353941737853514266777655341389450861040386281430619363107683945701 : Int) * 41619237034712210186847007634149771472145649495573467273497832167837367887857639596787404699587250417164987126477512366760259193736855055 * 9294834384380988752323891611730649334996700054109142039684009638276980460063748864042438756383753718820447131226139438306943221590634284170801935545396101120 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogP6) / ((1 : Rat) - (q11EdgeS004G014082P08LogY ^ 2))))) = N3.frac (15153906067975989584632544447467484139054903007490405758405707963129531328105535643185331658353941737853514266777655341389450861040386281430619363107683945701) (61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G014082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((15153906067975989584632544447467484139054903007490405758405707963129531328105535643185331658353941737853514266777655341389450861040386281430619363107683945701 : Int) * 1 + (0 : Int) * 61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392) * (61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392 : Int) = (15153906067975989584632544447467484139054903007490405758405707963129531328105535643185331658353941737853514266777655341389450861040386281430619363107683945701 : Int) * 61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogP6) / ((1 : Rat) - (q11EdgeS004G014082P08LogY ^ 2))))) + ((q11EdgeS004G014082P08LogK : Rat) * L2.lo)) = N3.frac (15153906067975989584632544447467484139054903007490405758405707963129531328105535643185331658353941737853514266777655341389450861040386281430619363107683945701) (61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (41619237034712210186847007634149771472145649495573467273497832167837367887857639596787404699587250417164987126477512366760259193736855055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (9294834384380988752323891611730649334996700054109142039684009638276980460063748864042438756383753718820447131226139438306943221590634284170801935545396101120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (306729534684572628826688423187111428054891101785601687309572318063140355182103712513400478960663872721074755330462601464129126312490931377636463872998071336960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((10280946849493828832298844980014482507739067999611129602321656641448004927466454685216478920272321605911676512096546564031248693963371368 : Int) * 9294834384380988752323891611730649334996700054109142039684009638276980460063748864042438756383753718820447131226139438306943221590634284170801935545396101120 + (27509931672516921012838253732495666492313381291778176791241175891444468436848395785966411921052025304140998478403174104259667951037803850669468327 : Int) * 41619237034712210186847007634149771472145649495573467273497832167837367887857639596787404699587250417164987126477512366760259193736855055) * (306729534684572628826688423187111428054891101785601687309572318063140355182103712513400478960663872721074755330462601464129126312490931377636463872998071336960 : Int) = (75769530341695603413548839024184745441619229025944711957285899483869574249363013132758652413643491876057005003961582606521863796083069491921591869682604638087 : Int) * 41619237034712210186847007634149771472145649495573467273497832167837367887857639596787404699587250417164987126477512366760259193736855055 * 9294834384380988752323891611730649334996700054109142039684009638276980460063748864042438756383753718820447131226139438306943221590634284170801935545396101120 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogP6) / ((1 : Rat) - (q11EdgeS004G014082P08LogY ^ 2))))) = N3.frac (75769530341695603413548839024184745441619229025944711957285899483869574249363013132758652413643491876057005003961582606521863796083069491921591869682604638087) (306729534684572628826688423187111428054891101785601687309572318063140355182103712513400478960663872721074755330462601464129126312490931377636463872998071336960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (306729534684572628826688423187111428054891101785601687309572318063140355182103712513400478960663872721074755330462601464129126312490931377636463872998071336960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1407605481870 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((75769530341695603413548839024184745441619229025944711957285899483869574249363013132758652413643491876057005003961582606521863796083069491921591869682604638087 : Int) * 1407605481870 + (1 : Int) * 306729534684572628826688423187111428054891101785601687309572318063140355182103712513400478960663872721074755330462601464129126312490931377636463872998071336960) * (61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392 : Int) = (15153906068382702430384845524492418424008511247014768363762165359924848055617427501980318772574813491060408286488995768967789306275124129719226258551498093339 : Int) * 306729534684572628826688423187111428054891101785601687309572318063140355182103712513400478960663872721074755330462601464129126312490931377636463872998071336960 * 1407605481870 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogP6) / ((1 : Rat) - (q11EdgeS004G014082P08LogY ^ 2))))) + ((q11EdgeS004G014082P08LogUp - q11EdgeS004G014082P08LogDown) / q11EdgeS004G014082P08LogDown)) = N3.frac (15153906068382702430384845524492418424008511247014768363762165359924848055617427501980318772574813491060408286488995768967789306275124129719226258551498093339) (61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G014082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((15153906068382702430384845524492418424008511247014768363762165359924848055617427501980318772574813491060408286488995768967789306275124129719226258551498093339 : Int) * 1 + (0 : Int) * 61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392) * (61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392 : Int) = (15153906068382702430384845524492418424008511247014768363762165359924848055617427501980318772574813491060408286488995768967789306275124129719226258551498093339 : Int) * 61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogP6) / ((1 : Rat) - (q11EdgeS004G014082P08LogY ^ 2))))) + ((q11EdgeS004G014082P08LogUp - q11EdgeS004G014082P08LogDown) / q11EdgeS004G014082P08LogDown)) + ((q11EdgeS004G014082P08LogK : Rat) * L2.hi)) = N3.frac (15153906068382702430384845524492418424008511247014768363762165359924848055617427501980318772574813491060408286488995768967789306275124129719226258551498093339) (61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (271605666293 : Int) * 61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392 ≤ (15153906067975989584632544447467484139054903007490405758405707963129531328105535643185331658353941737853514266777655341389450861040386281430619363107683945701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15843525799093460170654001187032204392528293003097356268685299058913796028879377471880131328932574788289288559234363558868392102981503986781077715255683973120 rfl
  have hInt114 : (15153906067975989584632544447467484139054903007490405758405707963129531328105535643185331658353941737853514266777655341389450861040386281430619363107683945701 : Int) * 1099511627776 < ((271605666293 : Int)+1) * 61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45502381137821065594683683450390081218449927354022981193229164553714275007541365030799964463200199755925662506858156733957433159516682288746215059343930294271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogP6) / ((1 : Rat) - (q11EdgeS004G014082P08LogY ^ 2))))) + ((q11EdgeS004G014082P08LogK : Rat) * L2.lo))) = N3.frac (271605666293) 1099511627776 := root129_rdn_cert (271605666293 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((271605666301 : Int)-1) * 61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392 < (15153906068382702430384845524492418424008511247014768363762165359924848055617427501980318772574813491060408286488995768967789306275124129719226258551498093339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33607680311213544310613659713848625199718378727597763098498274730598958834892803779055000146254144696720374270121467186575257257936103502895959712533749694463 rfl
  have hInt118 : (15153906068382702430384845524492418424008511247014768363762165359924848055617427501980318772574813491060408286488995768967789306275124129719226258551498093339 : Int) * 1099511627776 ≤ (271605666301 : Int) * 61345906936914525765337684637422285610978220357120337461914463612628071036420742502680095792132774544214951066092520292825825262498186275527292774599614267392 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27738226625700981454724024923573660411259841629522574363416188882029112201527938723625095645878629847494576795971053106250568004562082772631333062065864572928 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogP6) / ((1 : Rat) - (q11EdgeS004G014082P08LogY ^ 2))))) + ((q11EdgeS004G014082P08LogUp - q11EdgeS004G014082P08LogDown) / q11EdgeS004G014082P08LogDown)) + ((q11EdgeS004G014082P08LogK : Rat) * L2.hi))) = N3.frac (271605666301) 1099511627776 := root129_rup_cert (271605666301 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G014082P08LogPositive.lo = N3.frac (271605666293) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G014082P08LogPositive.hi = N3.frac (271605666301) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (271605666293 : Int) * 1099511627776 = (271605666293 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogP6) / ((1 : Rat) - (q11EdgeS004G014082P08LogY ^ 2))))) + ((q11EdgeS004G014082P08LogK : Rat) * L2.lo))) = q11EdgeS004G014082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (271605666301 : Int) * 1099511627776 = (271605666301 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P08LogY * q11EdgeS004G014082P08LogP6) / ((1 : Rat) - (q11EdgeS004G014082P08LogY ^ 2))))) + ((q11EdgeS004G014082P08LogUp - q11EdgeS004G014082P08LogDown) / q11EdgeS004G014082P08LogDown)) + ((q11EdgeS004G014082P08LogK : Rat) * L2.hi))) = q11EdgeS004G014082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G014082P08LogValue : QI := ⟨((271605666293 : Rat) / 1099511627776), ((271605666301 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G014082P08LogValue_exact : logI q11EdgeS004G014082P08LogArgument = q11EdgeS004G014082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G014082P08LogArgument q11EdgeS004G014082P08LogK q11EdgeS004G014082P08LogPositive q11EdgeS004G014082P08LogValue q11EdgeS004G014082P08LogK_exact q11EdgeS004G014082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P08LogArgument = N3.frac (40199483267461624708345356859222716000805681) (31400701299075361992158195195706792025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31400701299075361992158195195706792025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31400701299075361992158195195706792024999999 rfl
  have hInt7 : (0 : Int) * 31400701299075361992158195195706792025000000 < (40199483267461624708345356859222716000805681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40199483267461624708345356859222716000805680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G014082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082P08LogPositive.lo = N3.frac (271605666293) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G014082P08LogPositive.hi = N3.frac (271605666301) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G014082P08LogValue.lo = N3.frac (271605666293) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G014082P08LogValue.hi = N3.frac (271605666301) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (271605666293 : Int) * 1099511627776 = (271605666293 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G014082P08LogPositive.lo = q11EdgeS004G014082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (271605666301 : Int) * 1099511627776 = (271605666301 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G014082P08LogPositive.hi = q11EdgeS004G014082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G014082P08AtanMagnitude : Rat := ((4936793260756937990791 : Rat) / 3978386050650000000000)
def q11EdgeS004G014082P08AtanReduced : Rat := ((3978386050650000000000 : Rat) / 4936793260756937990791)
def q11EdgeS004G014082P08AtanRatio : Rat := ((1103164420329186027627 : Rat) / 31682331194977751963164)
def q11EdgeS004G014082P08AtanDown : Rat := ((38284496807 : Rat) / 1099511627776)
def q11EdgeS004G014082P08AtanUp : Rat := ((4785562101 : Rat) / 137438953472)
def q11EdgeS004G014082P08AtanIndex : Nat := 3
theorem q11EdgeS004G014082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G014082P08AtanArgument = q11EdgeS004G014082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G014082P08AtanArgument = N3.frac (4936793260756937990791) (3978386050650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt5 : (0 : Int) * 3978386050650000000000 ≤ (4936793260756937990791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4936793260756937990791 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G014082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G014082P08AtanMagnitude = N3.frac (4936793260756937990791) (3978386050650000000000) := rfl
  have hInt8 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4936793260756937990791 : Int) * 3978386050650000000000 = (4936793260756937990791 : Int) * 3978386050650000000000 := rfl
  have hBridge11 : q11EdgeS004G014082P08AtanArgument = q11EdgeS004G014082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G014082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G014082P08AtanMagnitude = q11EdgeS004G014082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G014082P08AtanMagnitude = N3.frac (4936793260756937990791) (3978386050650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt5 : (1 : Int) * 3978386050650000000000 < (4936793260756937990791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958407210106937990790 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G014082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4936793260756937990791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4936793260756937990791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3978386050650000000000 * (4936793260756937990791 : Int) = (3978386050650000000000 : Int) * 1 * (4936793260756937990791 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G014082P08AtanMagnitude) = N3.frac (3978386050650000000000) (4936793260756937990791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G014082P08AtanReduced = N3.frac (3978386050650000000000) (4936793260756937990791) := rfl
  have hInt14 : (4936793260756937990791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4936793260756937990791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3978386050650000000000 : Int) * 4936793260756937990791 = (3978386050650000000000 : Int) * 4936793260756937990791 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G014082P08AtanMagnitude) = q11EdgeS004G014082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G014082P08AtanIndex_exact : atIdx q11EdgeS004G014082P08AtanReduced = q11EdgeS004G014082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G014082P08AtanReduced = N3.frac (3978386050650000000000) (4936793260756937990791) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4936793260756937990791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4936793260756937990790 rfl
  have hInt12 : (1 : Int) * 4936793260756937990791 ≤ (3978386050650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26890295144443062009209 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4936793260756937990791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4936793260756937990790 rfl
  have hInt24 : (3 : Int) * 4936793260756937990791 ≤ (3978386050650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17016708622929186027627 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (4936793260756937990791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4936793260756937990790 rfl
  have hInt36 : (5 : Int) * 4936793260756937990791 ≤ (3978386050650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7143122101415310046045 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G014082P08AtanIndex]
theorem q11EdgeS004G014082P08AtanRatio_exact : (q11EdgeS004G014082P08AtanReduced - (q11EdgeS004G014082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G014082P08AtanReduced * ((q11EdgeS004G014082P08AtanIndex : Rat) / 4)) = q11EdgeS004G014082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G014082P08AtanReduced = N3.frac (3978386050650000000000) (4936793260756937990791) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G014082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G014082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G014082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G014082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4936793260756937990791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19747173043027751963164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3978386050650000000000 : Int) * 4 - (3 : Int) * 4936793260756937990791) * (19747173043027751963164 : Int) = (1103164420329186027627 : Int) * 4936793260756937990791 * 4 := rfl
  have hBridge16 : (q11EdgeS004G014082P08AtanReduced - ((q11EdgeS004G014082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1103164420329186027627) (19747173043027751963164) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4936793260756937990791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4936793260756937990791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3978386050650000000000 : Int) * (3 : Int) * (4936793260756937990791 : Int) = (2983789537987500000000 : Int) * 4936793260756937990791 * 4 := rfl
  have hBridge22 : (q11EdgeS004G014082P08AtanReduced * ((q11EdgeS004G014082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (2983789537987500000000) (4936793260756937990791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4936793260756937990791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4936793260756937990791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4936793260756937990791 + (2983789537987500000000 : Int) * 1) * (4936793260756937990791 : Int) = (7920582798744437990791 : Int) * 1 * 4936793260756937990791 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G014082P08AtanReduced * ((q11EdgeS004G014082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7920582798744437990791) (4936793260756937990791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19747173043027751963164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4936793260756937990791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31682331194977751963164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7920582798744437990791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1103164420329186027627 : Int) * 4936793260756937990791 * (31682331194977751963164 : Int) = (1103164420329186027627 : Int) * 19747173043027751963164 * (7920582798744437990791 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082P08AtanReduced - ((q11EdgeS004G014082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082P08AtanReduced * ((q11EdgeS004G014082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1103164420329186027627) (31682331194977751963164) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G014082P08AtanRatio = N3.frac (1103164420329186027627) (31682331194977751963164) := rfl
  have hInt35 : (31682331194977751963164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (31682331194977751963164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1103164420329186027627 : Int) * 31682331194977751963164 = (1103164420329186027627 : Int) * 31682331194977751963164 := rfl
  have hBridge38 : ((q11EdgeS004G014082P08AtanReduced - ((q11EdgeS004G014082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082P08AtanReduced * ((q11EdgeS004G014082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G014082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G014082P08AtanDown_exact : rdn q11EdgeS004G014082P08AtanRatio = q11EdgeS004G014082P08AtanDown := by
  have hBridge1 : q11EdgeS004G014082P08AtanRatio = N3.frac (1103164420329186027627) (31682331194977751963164) := rfl
  have hInt2 : 0 < (31682331194977751963164 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38284496807 : Int) * 31682331194977751963164 ≤ (1103164420329186027627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28268555527487936950204 rfl
  have hInt4 : (1103164420329186027627 : Int) * 1099511627776 < ((38284496807 : Int)+1) * 31682331194977751963164 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3413775667489815012959 rfl
  have hBridge5 : (rdn q11EdgeS004G014082P08AtanRatio) = N3.frac (38284496807) 1099511627776 := root129_rdn_cert (38284496807 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082P08AtanDown = N3.frac (38284496807) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38284496807 : Int) * 1099511627776 = (38284496807 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G014082P08AtanRatio) = q11EdgeS004G014082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G014082P08AtanUp_exact : rup q11EdgeS004G014082P08AtanRatio = q11EdgeS004G014082P08AtanUp := by
  have hBridge1 : q11EdgeS004G014082P08AtanRatio = N3.frac (1103164420329186027627) (31682331194977751963164) := rfl
  have hInt2 : 0 < (31682331194977751963164 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38284496808 : Int)-1) * 31682331194977751963164 < (1103164420329186027627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28268555527487936950203 rfl
  have hInt4 : (1103164420329186027627 : Int) * 1099511627776 ≤ (38284496808 : Int) * 31682331194977751963164 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3413775667489815012960 rfl
  have hBridge5 : (rup q11EdgeS004G014082P08AtanRatio) = N3.frac (38284496808) 1099511627776 := root129_rup_cert (38284496808 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082P08AtanUp = N3.frac (4785562101) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38284496808 : Int) * 137438953472 = (4785562101 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G014082P08AtanRatio) = q11EdgeS004G014082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G014082P08AtanH0 : Rat := ((8943882471848543614408241004991583271875112803603598524137941237458572203496282144280196393368364680857310517536733230881333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G014082P08AtanH1 : Rat := ((2465271936139981948758226532524308095865869589618530422153101998645613338011874346054932339025029243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G014082P08AtanH2 : Rat := ((1223365661979004090031993759226986701415056464147191439920574725618771872213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G014082P08AtanH3 : Rat := ((144552359148551331734175972837382089775372790438239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G014082P08AtanH4 : Rat := ((13284992691499034183010695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G014082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082P08AtanP1 : Rat := ((1465702695765193195249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G014082P08AtanP2 : Rat := ((2148284392373354482529761618165374236172001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G014082P08AtanP3 : Rat := ((3148746225171915709737925584508035214983111742313011199540023249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G014082P08AtanP4 : Rat := ((4615125830514952879143240689195740366162340700062265962404299390104708763962056344001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G014082P08AtanP5 : Rat := ((6764402371081342553486188789852142509730787054373420609036355120690727924218748892920812017557696302851249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G014082P08AtanP6 : Rat := ((9914602790534388509140532858355883412334683823355637143956729468819806357645177154142954193129960293127263766606356211460516001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G014082P08AtanH6_exact : hsum (-q11EdgeS004G014082P08AtanDown ^ 2) 6 0 = q11EdgeS004G014082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G014082P08AtanDown = N3.frac (38284496807) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38284496807 : Int) * (38284496807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1465702695765193195249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P08AtanDown ^ 2) = (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) := pow_two q11EdgeS004G014082P08AtanDown
  have hBridge8 : (q11EdgeS004G014082P08AtanDown ^ 2) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P08AtanDown ^ 2)) = N3.frac (-1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G014082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G014082P08AtanH5_exact : hsum (-q11EdgeS004G014082P08AtanDown ^ 2) 5 1 = q11EdgeS004G014082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G014082P08AtanDown = N3.frac (38284496807) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38284496807 : Int) * (38284496807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1465702695765193195249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P08AtanDown ^ 2) = (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) := pow_two q11EdgeS004G014082P08AtanDown
  have hBridge8 : (q11EdgeS004G014082P08AtanDown ^ 2) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P08AtanDown ^ 2)) = N3.frac (-1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1465702695765193195249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P08AtanDown ^ 2)) * q11EdgeS004G014082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082P08AtanDown ^ 2)) * q11EdgeS004G014082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082P08AtanDown ^ 2)) * q11EdgeS004G014082P08AtanH6)) = q11EdgeS004G014082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P08AtanDown ^ 2) 5 0 q11EdgeS004G014082P08AtanH6 q11EdgeS004G014082P08AtanH5 q11EdgeS004G014082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_46afb3a8293bfc5f : q11EdgeS004G014082P08AtanH4 = N3.frac (13284992691499034183010695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G014082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P08AtanH4_exact : hsum (-q11EdgeS004G014082P08AtanDown ^ 2) 4 2 = q11EdgeS004G014082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G014082P08AtanDown = N3.frac (38284496807) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38284496807 : Int) * (38284496807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1465702695765193195249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P08AtanDown ^ 2) = (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) := pow_two q11EdgeS004G014082P08AtanDown
  have hBridge8 : (q11EdgeS004G014082P08AtanDown ^ 2) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P08AtanDown ^ 2)) = N3.frac (-1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P08AtanH4 = N3.frac (13284992691499034183010695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_46afb3a8293bfc5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1465702695765193195249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1465702695765193195249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P08AtanDown ^ 2)) * q11EdgeS004G014082P08AtanH5) = N3.frac (-1465702695765193195249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1465702695765193195249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284992691499034183010695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082P08AtanDown ^ 2)) * q11EdgeS004G014082P08AtanH5)) = N3.frac (13284992691499034183010695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284992691499034183010695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284992691499034183010695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082P08AtanDown ^ 2)) * q11EdgeS004G014082P08AtanH5)) = q11EdgeS004G014082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P08AtanDown ^ 2) 4 1 q11EdgeS004G014082P08AtanH5 q11EdgeS004G014082P08AtanH4 q11EdgeS004G014082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a50c760c5ec79950 : q11EdgeS004G014082P08AtanH3 = N3.frac (144552359148551331734175972837382089775372790438239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G014082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P08AtanH3_exact : hsum (-q11EdgeS004G014082P08AtanDown ^ 2) 3 3 = q11EdgeS004G014082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G014082P08AtanDown = N3.frac (38284496807) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38284496807 : Int) * (38284496807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1465702695765193195249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P08AtanDown ^ 2) = (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) := pow_two q11EdgeS004G014082P08AtanDown
  have hBridge8 : (q11EdgeS004G014082P08AtanDown ^ 2) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P08AtanDown ^ 2)) = N3.frac (-1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P08AtanH3 = N3.frac (144552359148551331734175972837382089775372790438239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a50c760c5ec79950
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P08AtanH4 = N3.frac (13284992691499034183010695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_46afb3a8293bfc5f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1465702695765193195249 : Int) * (13284992691499034183010695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-19471849601151023998403657361418452937790188055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P08AtanDown ^ 2)) * q11EdgeS004G014082P08AtanH4) = N3.frac (-19471849601151023998403657361418452937790188055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-19471849601151023998403657361418452937790188055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144552359148551331734175972837382089775372790438239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082P08AtanDown ^ 2)) * q11EdgeS004G014082P08AtanH4)) = N3.frac (144552359148551331734175972837382089775372790438239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144552359148551331734175972837382089775372790438239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144552359148551331734175972837382089775372790438239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082P08AtanDown ^ 2)) * q11EdgeS004G014082P08AtanH4)) = q11EdgeS004G014082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P08AtanDown ^ 2) 3 2 q11EdgeS004G014082P08AtanH4 q11EdgeS004G014082P08AtanH3 q11EdgeS004G014082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9a76cf081f979092 : q11EdgeS004G014082P08AtanH2 = N3.frac (1223365661979004090031993759226986701415056464147191439920574725618771872213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G014082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P08AtanH2_exact : hsum (-q11EdgeS004G014082P08AtanDown ^ 2) 2 4 = q11EdgeS004G014082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G014082P08AtanDown = N3.frac (38284496807) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38284496807 : Int) * (38284496807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1465702695765193195249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P08AtanDown ^ 2) = (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) := pow_two q11EdgeS004G014082P08AtanDown
  have hBridge8 : (q11EdgeS004G014082P08AtanDown ^ 2) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P08AtanDown ^ 2)) = N3.frac (-1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P08AtanH2 = N3.frac (1223365661979004090031993759226986701415056464147191439920574725618771872213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a76cf081f979092
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P08AtanH3 = N3.frac (144552359148551331734175972837382089775372790438239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a50c760c5ec79950
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1465702695765193195249 : Int) * (144552359148551331734175972837382089775372790438239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-211870782483250073846281757571166010677975277522499611539674375402726511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P08AtanDown ^ 2)) * q11EdgeS004G014082P08AtanH3) = N3.frac (-211870782483250073846281757571166010677975277522499611539674375402726511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-211870782483250073846281757571166010677975277522499611539674375402726511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223365661979004090031993759226986701415056464147191439920574725618771872213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082P08AtanDown ^ 2)) * q11EdgeS004G014082P08AtanH3)) = N3.frac (1223365661979004090031993759226986701415056464147191439920574725618771872213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223365661979004090031993759226986701415056464147191439920574725618771872213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223365661979004090031993759226986701415056464147191439920574725618771872213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082P08AtanDown ^ 2)) * q11EdgeS004G014082P08AtanH3)) = q11EdgeS004G014082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P08AtanDown ^ 2) 2 3 q11EdgeS004G014082P08AtanH3 q11EdgeS004G014082P08AtanH2 q11EdgeS004G014082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_43e41c2e076c21f9 : q11EdgeS004G014082P08AtanH1 = N3.frac (2465271936139981948758226532524308095865869589618530422153101998645613338011874346054932339025029243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G014082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P08AtanH1_exact : hsum (-q11EdgeS004G014082P08AtanDown ^ 2) 1 5 = q11EdgeS004G014082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G014082P08AtanDown = N3.frac (38284496807) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38284496807 : Int) * (38284496807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1465702695765193195249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P08AtanDown ^ 2) = (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) := pow_two q11EdgeS004G014082P08AtanDown
  have hBridge8 : (q11EdgeS004G014082P08AtanDown ^ 2) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P08AtanDown ^ 2)) = N3.frac (-1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P08AtanH1 = N3.frac (2465271936139981948758226532524308095865869589618530422153101998645613338011874346054932339025029243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_43e41c2e076c21f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P08AtanH2 = N3.frac (1223365661979004090031993759226986701415056464147191439920574725618771872213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a76cf081f979092
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1465702695765193195249 : Int) * (1223365661979004090031993759226986701415056464147191439920574725618771872213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1793090348669196408023538101524596500254133703403527135731058389050445264765489221588871386716037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P08AtanDown ^ 2)) * q11EdgeS004G014082P08AtanH2) = N3.frac (-1793090348669196408023538101524596500254133703403527135731058389050445264765489221588871386716037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1793090348669196408023538101524596500254133703403527135731058389050445264765489221588871386716037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465271936139981948758226532524308095865869589618530422153101998645613338011874346054932339025029243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082P08AtanDown ^ 2)) * q11EdgeS004G014082P08AtanH2)) = N3.frac (2465271936139981948758226532524308095865869589618530422153101998645613338011874346054932339025029243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465271936139981948758226532524308095865869589618530422153101998645613338011874346054932339025029243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465271936139981948758226532524308095865869589618530422153101998645613338011874346054932339025029243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082P08AtanDown ^ 2)) * q11EdgeS004G014082P08AtanH2)) = q11EdgeS004G014082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P08AtanDown ^ 2) 1 4 q11EdgeS004G014082P08AtanH2 q11EdgeS004G014082P08AtanH1 q11EdgeS004G014082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e6e149964b05f91c : q11EdgeS004G014082P08AtanH0 = N3.frac (8943882471848543614408241004991583271875112803603598524137941237458572203496282144280196393368364680857310517536733230881333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G014082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P08AtanH0_exact : hsum (-q11EdgeS004G014082P08AtanDown ^ 2) 0 6 = q11EdgeS004G014082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G014082P08AtanDown = N3.frac (38284496807) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38284496807 : Int) * (38284496807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1465702695765193195249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P08AtanDown ^ 2) = (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) := pow_two q11EdgeS004G014082P08AtanDown
  have hBridge8 : (q11EdgeS004G014082P08AtanDown ^ 2) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P08AtanDown ^ 2)) = N3.frac (-1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P08AtanH0 = N3.frac (8943882471848543614408241004991583271875112803603598524137941237458572203496282144280196393368364680857310517536733230881333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6e149964b05f91c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P08AtanH1 = N3.frac (2465271936139981948758226532524308095865869589618530422153101998645613338011874346054932339025029243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_43e41c2e076c21f9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1465702695765193195249 : Int) * (2465271936139981948758226532524308095865869589618530422153101998645613338011874346054932339025029243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3613355722594648749518925998852872677317768549660947820293432954771806792072595111524755747312905068093973348836833666507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P08AtanDown ^ 2)) * q11EdgeS004G014082P08AtanH1) = N3.frac (-3613355722594648749518925998852872677317768549660947820293432954771806792072595111524755747312905068093973348836833666507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3613355722594648749518925998852872677317768549660947820293432954771806792072595111524755747312905068093973348836833666507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943882471848543614408241004991583271875112803603598524137941237458572203496282144280196393368364680857310517536733230881333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082P08AtanDown ^ 2)) * q11EdgeS004G014082P08AtanH1)) = N3.frac (8943882471848543614408241004991583271875112803603598524137941237458572203496282144280196393368364680857310517536733230881333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943882471848543614408241004991583271875112803603598524137941237458572203496282144280196393368364680857310517536733230881333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943882471848543614408241004991583271875112803603598524137941237458572203496282144280196393368364680857310517536733230881333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082P08AtanDown ^ 2)) * q11EdgeS004G014082P08AtanH1)) = q11EdgeS004G014082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P08AtanDown ^ 2) 0 5 q11EdgeS004G014082P08AtanH1 q11EdgeS004G014082P08AtanH0 q11EdgeS004G014082P08AtanH1_exact hBridge33
theorem q11EdgeS004G014082P08AtanP0_exact : (q11EdgeS004G014082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G014082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G014082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_464386644bb40eab : q11EdgeS004G014082P08AtanP1 = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G014082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P08AtanP1_exact : (q11EdgeS004G014082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G014082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G014082P08AtanP1 = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_464386644bb40eab
  have hBridge2 : q11EdgeS004G014082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082P08AtanDown = N3.frac (38284496807) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38284496807 : Int) * (38284496807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1465702695765193195249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P08AtanDown ^ 2) = (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) := pow_two q11EdgeS004G014082P08AtanDown
  have hBridge10 : (q11EdgeS004G014082P08AtanDown ^ 2) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1465702695765193195249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1465702695765193195249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P08AtanP0 * (q11EdgeS004G014082P08AtanDown ^ 2)) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1465702695765193195249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1465702695765193195249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P08AtanP0 * (q11EdgeS004G014082P08AtanDown ^ 2)) = q11EdgeS004G014082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P08AtanDown ^ 2) 0 q11EdgeS004G014082P08AtanP0 q11EdgeS004G014082P08AtanP1 q11EdgeS004G014082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_218d5e619c85d67b : q11EdgeS004G014082P08AtanP2 = N3.frac (2148284392373354482529761618165374236172001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G014082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P08AtanP2_exact : (q11EdgeS004G014082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G014082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G014082P08AtanP2 = N3.frac (2148284392373354482529761618165374236172001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_218d5e619c85d67b
  have hBridge2 : q11EdgeS004G014082P08AtanP1 = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_464386644bb40eab
  have hBridge3 : q11EdgeS004G014082P08AtanDown = N3.frac (38284496807) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38284496807 : Int) * (38284496807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1465702695765193195249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P08AtanDown ^ 2) = (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) := pow_two q11EdgeS004G014082P08AtanDown
  have hBridge10 : (q11EdgeS004G014082P08AtanDown ^ 2) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1465702695765193195249 : Int) * (1465702695765193195249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2148284392373354482529761618165374236172001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P08AtanP1 * (q11EdgeS004G014082P08AtanDown ^ 2)) = N3.frac (2148284392373354482529761618165374236172001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2148284392373354482529761618165374236172001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2148284392373354482529761618165374236172001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P08AtanP1 * (q11EdgeS004G014082P08AtanDown ^ 2)) = q11EdgeS004G014082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P08AtanDown ^ 2) 1 q11EdgeS004G014082P08AtanP1 q11EdgeS004G014082P08AtanP2 q11EdgeS004G014082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8fbefb060a2ca327 : q11EdgeS004G014082P08AtanP3 = N3.frac (3148746225171915709737925584508035214983111742313011199540023249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G014082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P08AtanP3_exact : (q11EdgeS004G014082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G014082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G014082P08AtanP3 = N3.frac (3148746225171915709737925584508035214983111742313011199540023249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8fbefb060a2ca327
  have hBridge2 : q11EdgeS004G014082P08AtanP2 = N3.frac (2148284392373354482529761618165374236172001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_218d5e619c85d67b
  have hBridge3 : q11EdgeS004G014082P08AtanDown = N3.frac (38284496807) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38284496807 : Int) * (38284496807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1465702695765193195249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P08AtanDown ^ 2) = (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) := pow_two q11EdgeS004G014082P08AtanDown
  have hBridge10 : (q11EdgeS004G014082P08AtanDown ^ 2) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2148284392373354482529761618165374236172001 : Int) * (1465702695765193195249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3148746225171915709737925584508035214983111742313011199540023249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P08AtanP2 * (q11EdgeS004G014082P08AtanDown ^ 2)) = N3.frac (3148746225171915709737925584508035214983111742313011199540023249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3148746225171915709737925584508035214983111742313011199540023249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3148746225171915709737925584508035214983111742313011199540023249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P08AtanP2 * (q11EdgeS004G014082P08AtanDown ^ 2)) = q11EdgeS004G014082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P08AtanDown ^ 2) 2 q11EdgeS004G014082P08AtanP2 q11EdgeS004G014082P08AtanP3 q11EdgeS004G014082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7a9ce9dfff90d8c8 : q11EdgeS004G014082P08AtanP4 = N3.frac (4615125830514952879143240689195740366162340700062265962404299390104708763962056344001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G014082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P08AtanP4_exact : (q11EdgeS004G014082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G014082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G014082P08AtanP4 = N3.frac (4615125830514952879143240689195740366162340700062265962404299390104708763962056344001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7a9ce9dfff90d8c8
  have hBridge2 : q11EdgeS004G014082P08AtanP3 = N3.frac (3148746225171915709737925584508035214983111742313011199540023249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8fbefb060a2ca327
  have hBridge3 : q11EdgeS004G014082P08AtanDown = N3.frac (38284496807) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38284496807 : Int) * (38284496807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1465702695765193195249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P08AtanDown ^ 2) = (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) := pow_two q11EdgeS004G014082P08AtanDown
  have hBridge10 : (q11EdgeS004G014082P08AtanDown ^ 2) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3148746225171915709737925584508035214983111742313011199540023249 : Int) * (1465702695765193195249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4615125830514952879143240689195740366162340700062265962404299390104708763962056344001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P08AtanP3 * (q11EdgeS004G014082P08AtanDown ^ 2)) = N3.frac (4615125830514952879143240689195740366162340700062265962404299390104708763962056344001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4615125830514952879143240689195740366162340700062265962404299390104708763962056344001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4615125830514952879143240689195740366162340700062265962404299390104708763962056344001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P08AtanP3 * (q11EdgeS004G014082P08AtanDown ^ 2)) = q11EdgeS004G014082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P08AtanDown ^ 2) 3 q11EdgeS004G014082P08AtanP3 q11EdgeS004G014082P08AtanP4 q11EdgeS004G014082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dc49961e77ae8697 : q11EdgeS004G014082P08AtanP5 = N3.frac (6764402371081342553486188789852142509730787054373420609036355120690727924218748892920812017557696302851249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G014082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P08AtanP5_exact : (q11EdgeS004G014082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G014082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G014082P08AtanP5 = N3.frac (6764402371081342553486188789852142509730787054373420609036355120690727924218748892920812017557696302851249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc49961e77ae8697
  have hBridge2 : q11EdgeS004G014082P08AtanP4 = N3.frac (4615125830514952879143240689195740366162340700062265962404299390104708763962056344001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7a9ce9dfff90d8c8
  have hBridge3 : q11EdgeS004G014082P08AtanDown = N3.frac (38284496807) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38284496807 : Int) * (38284496807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1465702695765193195249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P08AtanDown ^ 2) = (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) := pow_two q11EdgeS004G014082P08AtanDown
  have hBridge10 : (q11EdgeS004G014082P08AtanDown ^ 2) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4615125830514952879143240689195740366162340700062265962404299390104708763962056344001 : Int) * (1465702695765193195249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6764402371081342553486188789852142509730787054373420609036355120690727924218748892920812017557696302851249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P08AtanP4 * (q11EdgeS004G014082P08AtanDown ^ 2)) = N3.frac (6764402371081342553486188789852142509730787054373420609036355120690727924218748892920812017557696302851249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6764402371081342553486188789852142509730787054373420609036355120690727924218748892920812017557696302851249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6764402371081342553486188789852142509730787054373420609036355120690727924218748892920812017557696302851249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P08AtanP4 * (q11EdgeS004G014082P08AtanDown ^ 2)) = q11EdgeS004G014082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P08AtanDown ^ 2) 4 q11EdgeS004G014082P08AtanP4 q11EdgeS004G014082P08AtanP5 q11EdgeS004G014082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9ad162f9c5032b75 : q11EdgeS004G014082P08AtanP6 = N3.frac (9914602790534388509140532858355883412334683823355637143956729468819806357645177154142954193129960293127263766606356211460516001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G014082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P08AtanP6_exact : (q11EdgeS004G014082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G014082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G014082P08AtanP6 = N3.frac (9914602790534388509140532858355883412334683823355637143956729468819806357645177154142954193129960293127263766606356211460516001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9ad162f9c5032b75
  have hBridge2 : q11EdgeS004G014082P08AtanP5 = N3.frac (6764402371081342553486188789852142509730787054373420609036355120690727924218748892920812017557696302851249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc49961e77ae8697
  have hBridge3 : q11EdgeS004G014082P08AtanDown = N3.frac (38284496807) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38284496807 : Int) * (38284496807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1465702695765193195249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P08AtanDown ^ 2) = (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanDown) := pow_two q11EdgeS004G014082P08AtanDown
  have hBridge10 : (q11EdgeS004G014082P08AtanDown ^ 2) = N3.frac (1465702695765193195249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6764402371081342553486188789852142509730787054373420609036355120690727924218748892920812017557696302851249 : Int) * (1465702695765193195249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9914602790534388509140532858355883412334683823355637143956729468819806357645177154142954193129960293127263766606356211460516001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P08AtanP5 * (q11EdgeS004G014082P08AtanDown ^ 2)) = N3.frac (9914602790534388509140532858355883412334683823355637143956729468819806357645177154142954193129960293127263766606356211460516001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9914602790534388509140532858355883412334683823355637143956729468819806357645177154142954193129960293127263766606356211460516001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9914602790534388509140532858355883412334683823355637143956729468819806357645177154142954193129960293127263766606356211460516001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P08AtanP5 * (q11EdgeS004G014082P08AtanDown ^ 2)) = q11EdgeS004G014082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P08AtanDown ^ 2) 5 q11EdgeS004G014082P08AtanP5 q11EdgeS004G014082P08AtanP6 q11EdgeS004G014082P08AtanP5_exact hBridge19
def q11EdgeS004G014082P08AtanSeries : QI := ⟨((5381359828326892586211155481393110243903204709993548873571814790232904178602535724029731592503597980532024127831146367708835953324669637385453747650959491838273 : Rat) / (45045 * 2 ^ 520)), ((5381359828467511752290598113072521801963323254508924981168655283770106058733266314262567084986259006585894590707069169236593584713799806042630948075299710848703 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G014082P08AtanShifted : QI := ⟨((10001622588373303786868725071245747741257736357067073084534365115786345818398577429877403282533997223336890565361965039319268301468175986442651223729360960095726843847070794609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10001622588386714275591912998203803544114734648584587006875978060397387791151512590847360814351503511339648668959865469211067635761774618900605466473717481427580586308483857551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G014082P08AtanPositive : QI := ⟨((13159750390073782654381055629661594912814698165347339551011804266275229363033189061761245133348383840147028157037987625199161579697957476506498305504897462715904333423662154609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((13159750390087193143177968496585991570939068521811653075259216531368276262507261652569147838595414410812144711290298231470391759334819080663757643909808687812801667647706938511 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G014082P08AtanValue : QI := ⟨((245325709643 : Rat) / 274877906944), ((490651419287 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5e4f16201f01dec7 : q11EdgeS004G014082P08AtanSeries.lo = N3.frac (5381359828326892586211155481393110243903204709993548873571814790232904178602535724029731592503597980532024127831146367708835953324669637385453747650959491838273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_402553d6bc9eec8c : q11EdgeS004G014082P08AtanSeries.hi = N3.frac (5381359828467511752290598113072521801963323254508924981168655283770106058733266314262567084986259006585894590707069169236593584713799806042630948075299710848703) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P08AtanSeries_exact : atser q11EdgeS004G014082P08AtanRatio = q11EdgeS004G014082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G014082P08AtanRatio q11EdgeS004G014082P08AtanDown q11EdgeS004G014082P08AtanUp q11EdgeS004G014082P08AtanH0 q11EdgeS004G014082P08AtanP6 q11EdgeS004G014082P08AtanSeries
    q11EdgeS004G014082P08AtanDown_exact q11EdgeS004G014082P08AtanUp_exact q11EdgeS004G014082P08AtanH0_exact q11EdgeS004G014082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P08AtanDown = N3.frac (38284496807) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G014082P08AtanUp = N3.frac (4785562101) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G014082P08AtanH0 = N3.frac (8943882471848543614408241004991583271875112803603598524137941237458572203496282144280196393368364680857310517536733230881333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6e149964b05f91c
  have hBridge7 : q11EdgeS004G014082P08AtanP6 = N3.frac (9914602790534388509140532858355883412334683823355637143956729468819806357645177154142954193129960293127263766606356211460516001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9ad162f9c5032b75
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (38284496807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38284496807 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G014082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (38284496807 : Int) * (8943882471848543614408241004991583271875112803603598524137941237458572203496282144280196393368364680857310517536733230881333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (342412039935668835393412541950086740833977369032326785791068923733036336319532367989066292135244073599093278531242580882887187034403731 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanH0) = N3.frac (342412039935668835393412541950086740833977369032326785791068923733036336319532367989066292135244073599093278531242580882887187034403731) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38284496807 : Int) * (9914602790534388509140532858355883412334683823355637143956729468819806357645177154142954193129960293127263766606356211460516001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (379575578876887086701888220530004401769191467250613442263262008695194682557625084796735276628431226178267513717287837603564741646856908807 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanP6) = N3.frac (379575578876887086701888220530004401769191467250613442263262008695194682557625084796735276628431226178267513717287837603564741646856908807) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (379575578876887086701888220530004401769191467250613442263262008695194682557625084796735276628431226178267513717287837603564741646856908807 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (379575578876887086701888220530004401769191467250613442263262008695194682557625084796735276628431226178267513717287837603564741646856908807 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanP6) / (13 : Rat)) = N3.frac (379575578876887086701888220530004401769191467250613442263262008695194682557625084796735276628431226178267513717287837603564741646856908807) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((342412039935668835393412541950086740833977369032326785791068923733036336319532367989066292135244073599093278531242580882887187034403731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (379575578876887086701888220530004401769191467250613442263262008695194682557625084796735276628431226178267513717287837603564741646856908807 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5381359828326892586211155481393110243903204709993548873571814790232904178602535724029731592503597980532024127831146367708835953324669637385453747650959491838273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanH0) - ((q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanP6) / (13 : Rat))) = N3.frac (5381359828326892586211155481393110243903204709993548873571814790232904178602535724029731592503597980532024127831146367708835953324669637385453747650959491838273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((342412039935668835393412541950086740833977369032326785791068923733036336319532367989066292135244073599093278531242580882887187034403731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (379575578876887086701888220530004401769191467250613442263262008695194682557625084796735276628431226178267513717287837603564741646856908807 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5381359828326892588841614243009937754747290078266479377832311658279655333486941444287430742627939818173399594866174765124229823385474351978157407263677869870783 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanH0) + ((q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanP6) / (13 : Rat))) = N3.frac (5381359828326892588841614243009937754747290078266479377832311658279655333486941444287430742627939818173399594866174765124229823385474351978157407263677869870783) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4785562101 : Int) * 1099511627776 - (38284496807 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G014082P08AtanUp - q11EdgeS004G014082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5381359828326892588841614243009937754747290078266479377832311658279655333486941444287430742627939818173399594866174765124229823385474351978157407263677869870783 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5381359828467511752290598113072521801963323254508924981168655283770106058733266314262567084986259006585894590707069169236593584713799806042630948075299710848703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanH0) + ((q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G014082P08AtanUp - q11EdgeS004G014082P08AtanDown)) = N3.frac (5381359828467511752290598113072521801963323254508924981168655283770106058733266314262567084986259006585894590707069169236593584713799806042630948075299710848703) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G014082P08AtanSeries.lo = N3.frac (5381359828326892586211155481393110243903204709993548873571814790232904178602535724029731592503597980532024127831146367708835953324669637385453747650959491838273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e4f16201f01dec7
  have hBridge52 : q11EdgeS004G014082P08AtanSeries.hi = N3.frac (5381359828467511752290598113072521801963323254508924981168655283770106058733266314262567084986259006585894590707069169236593584713799806042630948075299710848703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_402553d6bc9eec8c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5381359828326892586211155481393110243903204709993548873571814790232904178602535724029731592503597980532024127831146367708835953324669637385453747650959491838273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5381359828326892586211155481393110243903204709993548873571814790232904178602535724029731592503597980532024127831146367708835953324669637385453747650959491838273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanH0) - ((q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanP6) / (13 : Rat))) = q11EdgeS004G014082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5381359828467511752290598113072521801963323254508924981168655283770106058733266314262567084986259006585894590707069169236593584713799806042630948075299710848703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5381359828467511752290598113072521801963323254508924981168655283770106058733266314262567084986259006585894590707069169236593584713799806042630948075299710848703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanH0) + ((q11EdgeS004G014082P08AtanDown * q11EdgeS004G014082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G014082P08AtanUp - q11EdgeS004G014082P08AtanDown)) = q11EdgeS004G014082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1c9ef967fe4ca75c : q11EdgeS004G014082P08AtanShifted.lo = N3.frac (10001622588373303786868725071245747741257736357067073084534365115786345818398577429877403282533997223336890565361965039319268301468175986442651223729360960095726843847070794609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4568f78cb66abce1 : q11EdgeS004G014082P08AtanShifted.hi = N3.frac (10001622588386714275591912998203803544114734648584587006875978060397387791151512590847360814351503511339648668959865469211067635761774618900605466473717481427580586308483857551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P08AtanShifted_exact : atanS q11EdgeS004G014082P08AtanReduced = q11EdgeS004G014082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G014082P08AtanReduced q11EdgeS004G014082P08AtanRatio q11EdgeS004G014082P08AtanIndex q11EdgeS004G014082P08AtanSeries q11EdgeS004G014082P08AtanShifted
    q11EdgeS004G014082P08AtanIndex_exact q11EdgeS004G014082P08AtanRatio_exact q11EdgeS004G014082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G014082P08AtanSeries.lo = N3.frac (5381359828326892586211155481393110243903204709993548873571814790232904178602535724029731592503597980532024127831146367708835953324669637385453747650959491838273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e4f16201f01dec7
  have hBridge9 : q11EdgeS004G014082P08AtanSeries.hi = N3.frac (5381359828467511752290598113072521801963323254508924981168655283770106058733266314262567084986259006585894590707069169236593584713799806042630948075299710848703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_402553d6bc9eec8c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5381359828326892586211155481393110243903204709993548873571814790232904178602535724029731592503597980532024127831146367708835953324669637385453747650959491838273 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10001622588373303786868725071245747741257736357067073084534365115786345818398577429877403282533997223336890565361965039319268301468175986442651223729360960095726843847070794609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G014082P08AtanSeries.lo) = N3.frac (10001622588373303786868725071245747741257736357067073084534365115786345818398577429877403282533997223336890565361965039319268301468175986442651223729360960095726843847070794609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5381359828467511752290598113072521801963323254508924981168655283770106058733266314262567084986259006585894590707069169236593584713799806042630948075299710848703 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10001622588386714275591912998203803544114734648584587006875978060397387791151512590847360814351503511339648668959865469211067635761774618900605466473717481427580586308483857551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G014082P08AtanSeries.hi) = N3.frac (10001622588386714275591912998203803544114734648584587006875978060397387791151512590847360814351503511339648668959865469211067635761774618900605466473717481427580586308483857551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G014082P08AtanShifted.lo = N3.frac (10001622588373303786868725071245747741257736357067073084534365115786345818398577429877403282533997223336890565361965039319268301468175986442651223729360960095726843847070794609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c9ef967fe4ca75c
  have hBridge21 : q11EdgeS004G014082P08AtanShifted.hi = N3.frac (10001622588386714275591912998203803544114734648584587006875978060397387791151512590847360814351503511339648668959865469211067635761774618900605466473717481427580586308483857551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4568f78cb66abce1
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10001622588373303786868725071245747741257736357067073084534365115786345818398577429877403282533997223336890565361965039319268301468175986442651223729360960095726843847070794609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10001622588373303786868725071245747741257736357067073084534365115786345818398577429877403282533997223336890565361965039319268301468175986442651223729360960095726843847070794609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G014082P08AtanSeries.lo) = q11EdgeS004G014082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10001622588386714275591912998203803544114734648584587006875978060397387791151512590847360814351503511339648668959865469211067635761774618900605466473717481427580586308483857551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10001622588386714275591912998203803544114734648584587006875978060397387791151512590847360814351503511339648668959865469211067635761774618900605466473717481427580586308483857551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G014082P08AtanSeries.hi) = q11EdgeS004G014082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G014082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_51bfb8bcdb3c5c93 : q11EdgeS004G014082P08AtanPositive.lo = N3.frac (13159750390073782654381055629661594912814698165347339551011804266275229363033189061761245133348383840147028157037987625199161579697957476506498305504897462715904333423662154609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b59fb3410d7880d4 : q11EdgeS004G014082P08AtanPositive.hi = N3.frac (13159750390087193143177968496585991570939068521811653075259216531368276262507261652569147838595414410812144711290298231470391759334819080663757643909808687812801667647706938511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P08AtanPositive_exact : atanP q11EdgeS004G014082P08AtanMagnitude = q11EdgeS004G014082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G014082P08AtanMagnitude q11EdgeS004G014082P08AtanReduced q11EdgeS004G014082P08AtanShifted q11EdgeS004G014082P08AtanPositive
    q11EdgeS004G014082P08AtanReduced_exact q11EdgeS004G014082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P08AtanMagnitude = N3.frac (4936793260756937990791) (3978386050650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt7 : (1 : Int) * 3978386050650000000000 < (4936793260756937990791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958407210106937990790 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G014082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G014082P08AtanShifted.lo = N3.frac (10001622588373303786868725071245747741257736357067073084534365115786345818398577429877403282533997223336890565361965039319268301468175986442651223729360960095726843847070794609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c9ef967fe4ca75c
  have hBridge24 : q11EdgeS004G014082P08AtanShifted.hi = N3.frac (10001622588386714275591912998203803544114734648584587006875978060397387791151512590847360814351503511339648668959865469211067635761774618900605466473717481427580586308483857551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4568f78cb66abce1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10001622588386714275591912998203803544114734648584587006875978060397387791151512590847360814351503511339648668959865469211067635761774618900605466473717481427580586308483857551 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13159750390073782654381055629661594912814698165347339551011804266275229363033189061761245133348383840147028157037987625199161579697957476506498305504897462715904333423662154609 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082P08AtanShifted.hi) = N3.frac (13159750390073782654381055629661594912814698165347339551011804266275229363033189061761245133348383840147028157037987625199161579697957476506498305504897462715904333423662154609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10001622588373303786868725071245747741257736357067073084534365115786345818398577429877403282533997223336890565361965039319268301468175986442651223729360960095726843847070794609 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13159750390087193143177968496585991570939068521811653075259216531368276262507261652569147838595414410812144711290298231470391759334819080663757643909808687812801667647706938511 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082P08AtanShifted.lo) = N3.frac (13159750390087193143177968496585991570939068521811653075259216531368276262507261652569147838595414410812144711290298231470391759334819080663757643909808687812801667647706938511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G014082P08AtanPositive.lo = N3.frac (13159750390073782654381055629661594912814698165347339551011804266275229363033189061761245133348383840147028157037987625199161579697957476506498305504897462715904333423662154609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51bfb8bcdb3c5c93
  have hBridge46 : q11EdgeS004G014082P08AtanPositive.hi = N3.frac (13159750390087193143177968496585991570939068521811653075259216531368276262507261652569147838595414410812144711290298231470391759334819080663757643909808687812801667647706938511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b59fb3410d7880d4
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (13159750390073782654381055629661594912814698165347339551011804266275229363033189061761245133348383840147028157037987625199161579697957476506498305504897462715904333423662154609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13159750390073782654381055629661594912814698165347339551011804266275229363033189061761245133348383840147028157037987625199161579697957476506498305504897462715904333423662154609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082P08AtanShifted.hi) = q11EdgeS004G014082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (13159750390087193143177968496585991570939068521811653075259216531368276262507261652569147838595414410812144711290298231470391759334819080663757643909808687812801667647706938511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13159750390087193143177968496585991570939068521811653075259216531368276262507261652569147838595414410812144711290298231470391759334819080663757643909808687812801667647706938511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082P08AtanShifted.lo) = q11EdgeS004G014082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G014082P08AtanValue_exact : atanI q11EdgeS004G014082P08AtanArgument = q11EdgeS004G014082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G014082P08AtanArgument q11EdgeS004G014082P08AtanMagnitude q11EdgeS004G014082P08AtanPositive q11EdgeS004G014082P08AtanValue
    q11EdgeS004G014082P08AtanMagnitude_exact q11EdgeS004G014082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P08AtanArgument = N3.frac (4936793260756937990791) (3978386050650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt7 : (0 : Int) * 3978386050650000000000 ≤ (4936793260756937990791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4936793260756937990791 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G014082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082P08AtanPositive.lo = N3.frac (13159750390073782654381055629661594912814698165347339551011804266275229363033189061761245133348383840147028157037987625199161579697957476506498305504897462715904333423662154609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51bfb8bcdb3c5c93
  have hBridge10 : q11EdgeS004G014082P08AtanPositive.hi = N3.frac (13159750390087193143177968496585991570939068521811653075259216531368276262507261652569147838595414410812144711290298231470391759334819080663757643909808687812801667647706938511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b59fb3410d7880d4
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (981302838572 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (13159750390073782654381055629661594912814698165347339551011804266275229363033189061761245133348383840147028157037987625199161579697957476506498305504897462715904333423662154609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11761437066863423716110947221118754123139338735771382104561048956571192374578217375500283071177858290246755412436182370874744071318760929702627751250469662543018649228970819584 rfl
  have hInt13 : (13159750390073782654381055629661594912814698165347339551011804266275229363033189061761245133348383840147028157037987625199161579697957476506498305504897462715904333423662154609 : Int) * 1099511627776 < ((981302838572 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2983550926404747337363465768241166258020525360629603239666437011017842311326639156971407059704176985639413656216411968986275060792179823306090601275874529456981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G014082P08AtanPositive.lo) = N3.frac (981302838572) 1099511627776 := root129_rdn_cert (981302838572 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((981302838574 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (13159750390087193143177968496585991570939068521811653075259216531368276262507261652569147838595414410812144711290298231470391759334819080663757643909808687812801667647706938511 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11761437439960730858318774532779859433138201739053901708536783529229550315856039213825111882732320561082835654213316601516315898190604033254681897788056750377612876039151681535 rfl
  have hInt17 : (13159750390087193143177968496585991570939068521811653075259216531368276262507261652569147838595414410812144711290298231470391759334819080663757643909808687812801667647706938511 : Int) * 1099511627776 ≤ (981302838574 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2983550553307440195155638456580060948021662357347083635690702438359484370048817318646578248149714714803333414439277738344703233920336719754036454738287441622387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G014082P08AtanPositive.hi) = N3.frac (981302838574) 1099511627776 := root129_rup_cert (981302838574 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G014082P08AtanValue.lo = N3.frac (245325709643) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G014082P08AtanValue.hi = N3.frac (490651419287) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (981302838572 : Int) * 274877906944 = (245325709643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G014082P08AtanPositive.lo) = q11EdgeS004G014082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (981302838574 : Int) * 549755813888 = (490651419287 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G014082P08AtanPositive.hi) = q11EdgeS004G014082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G014082P08 : EV := ⟨⟨((-152335025975 : Rat) / 1099511627776), ((-152335025969 : Rat) / 1099511627776)⟩, ⟨((271605666293 : Rat) / 2199023255552), ((271605666301 : Rat) / 2199023255552)⟩, ⟨((245325709643 : Rat) / 274877906944), ((490651419287 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G014082P08AtU_exact : edge q11EdgeS004G014082P08U q11EdgeS004G014082Y = q11EdgeS004G014082P08 := by
  refine q11Edge082_exact q11EdgeS004G014082P08U q11EdgeS004G014082Y q11EdgeS004G014082P08LogArgument q11EdgeS004G014082P08AtanArgument q11EdgeS004G014082P08LogValue q11EdgeS004G014082P08AtanValue q11EdgeS004G014082P08
    q11EdgeS004G014082P08LogArgument_exact q11EdgeS004G014082P08AtanArgument_exact q11EdgeS004G014082P08LogValue_exact q11EdgeS004G014082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P08U = N3.frac (4936793260756937990791) (5603632866192731045000) := rfl
  have hBridge5 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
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
  have hInt17 : 0 < (5603632866192731045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5603632866192731044999 rfl
  have hInt18 : (0 : Int) * 5603632866192731045000 ≤ (4936793260756937990791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4936793260756937990791 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G014082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1120726573238546209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120726573238546208 rfl
  have hInt22 : (0 : Int) * 1120726573238546209 ≤ (795677210130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795677210130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G014082P08LogValue.lo = N3.frac (271605666293) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G014082P08LogValue.hi = N3.frac (271605666301) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (271605666293 : Int) * (2199023255552 : Int) = (271605666293 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P08LogValue.lo) = N3.frac (271605666293) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (271605666301 : Int) * (2199023255552 : Int) = (271605666301 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P08LogValue.hi) = N3.frac (271605666301) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G014082P08AtanValue.lo = N3.frac (245325709643) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G014082P08AtanValue.hi = N3.frac (490651419287) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((271605666293 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1927417589259 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1927417589259) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4936793260756937990791 : Int) * (-1927417589259 : Int) * (12322518988333324222053839011840000 : Int) = (-9515262165318215191768940362513869 : Int) * 5603632866192731045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P08LogValue.lo) - (1 : Rat))) = N3.frac (-9515262165318215191768940362513869) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2406741989908852387119890432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (795677210130000000 : Int) * (245325709643 : Int) * (2406741989908852387119890432 : Int) = (1525000595483630299090546875 : Int) * 1120726573238546209 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G014082Y * q11EdgeS004G014082P08AtanValue.lo) = N3.frac (1525000595483630299090546875) (2406741989908852387119890432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2406741989908852387119890432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9515262165318215191768940362513869 : Int) * 2406741989908852387119890432 + (1525000595483630299090546875 : Int) * 12322518988333324222053839011840000) * (12322518988333324222053839011840000 : Int) = (-1707259116442028060425340362513869 : Int) * 12322518988333324222053839011840000 * 2406741989908852387119890432 := rfl
  have hBridge57 : ((q11EdgeS004G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P08AtanValue.lo)) = N3.frac (-1707259116442028060425340362513869) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((271605666301 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1927417589251 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1927417589251) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4936793260756937990791 : Int) * (-1927417589251 : Int) * (12322518988333324222053839011840000 : Int) = (-9515262165278720845682884858587541 : Int) * 5603632866192731045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P08LogValue.hi) - (1 : Rat))) = N3.frac (-9515262165278720845682884858587541) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (795677210130000000 : Int) * (490651419287 : Int) * (4813483979817704774239780864 : Int) = (3050001190973476826385234375 : Int) * 1120726573238546209 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G014082Y * q11EdgeS004G014082P08AtanValue.hi) = N3.frac (3050001190973476826385234375) (4813483979817704774239780864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9515262165278720845682884858587541 : Int) * 4813483979817704774239780864 + (3050001190973476826385234375 : Int) * 12322518988333324222053839011840000) * (12322518988333324222053839011840000 : Int) = (-1707259116386620170136684858587541 : Int) * 12322518988333324222053839011840000 * 4813483979817704774239780864 := rfl
  have hBridge77 : ((q11EdgeS004G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P08AtanValue.hi)) = N3.frac (-1707259116386620170136684858587541) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12322518988333324222053839011840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-152335025975 : Int) * 12322518988333324222053839011840000 ≤ (-1707259116442028060425340362513869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10597869067734164810656696978374656 rfl
  have hInt80 : (-1707259116442028060425340362513869 : Int) * 1099511627776 < ((-152335025975 : Int)+1) * 12322518988333324222053839011840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1724649920599159411397142033465343 rfl
  have hBridge81 : (rdn ((q11EdgeS004G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P08AtanValue.lo))) = N3.frac (-152335025975) 1099511627776 := root129_rdn_cert (-152335025975 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12322518988333324222053839011840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-152335025969 : Int)-1) * 12322518988333324222053839011840000 < (-1707259116386620170136684858587541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9906893768981179328925960381661183 rfl
  have hInt84 : (-1707259116386620170136684858587541 : Int) * 1099511627776 ≤ (-152335025969 : Int) * 12322518988333324222053839011840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2415625219352144893127878630178816 rfl
  have hBridge85 : (rup ((q11EdgeS004G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P08AtanValue.hi))) = N3.frac (-152335025969) 1099511627776 := root129_rup_cert (-152335025969 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G014082P08.g.lo = N3.frac (-152335025975) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-152335025975 : Int) * 1099511627776 = (-152335025975 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P08AtanValue.lo))) = q11EdgeS004G014082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G014082P08.g.hi = N3.frac (-152335025969) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-152335025969 : Int) * 1099511627776 = (-152335025969 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P08AtanValue.hi))) = q11EdgeS004G014082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G014082P08.l.lo = N3.frac (271605666293) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (271605666293 : Int) * 2199023255552 = (271605666293 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P08LogValue.lo) = q11EdgeS004G014082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G014082P08.l.hi = N3.frac (271605666301) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (271605666301 : Int) * 2199023255552 = (271605666301 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P08LogValue.hi) = q11EdgeS004G014082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G014082P08.a.lo = N3.frac (245325709643) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (245325709643 : Int) * 274877906944 = (245325709643 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G014082P08AtanValue.lo = q11EdgeS004G014082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G014082P08.a.hi = N3.frac (490651419287) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (490651419287 : Int) * 549755813888 = (490651419287 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G014082P08AtanValue.hi = q11EdgeS004G014082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G014082P08_exact : edge (q11EdgeS004G014082X - pinnedEdge 8) q11EdgeS004G014082Y = q11EdgeS004G014082P08 := by
  rw [q11EdgeS004G014082P08U_exact]
  exact q11EdgeS004G014082P08AtU_exact

end Li2Lean.P0.Q11Data
end
