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
def q11EdgeS004G014082P03U : Rat := ((2109765950531848723479 : Rat) / 1400908216548182761250)
def q11EdgeS004G014082P03LogArgument : Rat := ((5440334589023961677815688794766241805863441 : Rat) / 1962543831192210124509887199731674501562500)
def q11EdgeS004G014082P03AtanArgument : Rat := ((703255316843949574493 : Rat) / 331532170887500000000)
theorem q11EdgeS004G014082P03U_exact : q11EdgeS004G014082X - pinnedEdge 3 = q11EdgeS004G014082P03U := by
  have hBridge1 : q11EdgeS004G014082X = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1400908216548182761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11941334343497851797041 : Int) * 32 - (20 : Int) * 5603632866192731045000) * (1400908216548182761250 : Int) = (2109765950531848723479 : Int) * 5603632866192731045000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G014082X - pinnedEdge 3) = N3.frac (2109765950531848723479) (1400908216548182761250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G014082P03U = N3.frac (2109765950531848723479) (1400908216548182761250) := rfl
  have hInt9 : (1400908216548182761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1400908216548182761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2109765950531848723479 : Int) * 1400908216548182761250 = (2109765950531848723479 : Int) * 1400908216548182761250 := rfl
  have hBridge12 : (q11EdgeS004G014082X - pinnedEdge 3) = q11EdgeS004G014082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G014082P03LogArgument_exact : q11EdgeS004G014082P03U ^ 2 + q11EdgeS004G014082Y ^ 2 = q11EdgeS004G014082P03LogArgument := by
  have hBridge1 : q11EdgeS004G014082P03U = N3.frac (2109765950531848723479) (1400908216548182761250) := rfl
  have hInt2 : (1400908216548182761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1400908216548182761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1962543831192210124509887199731674501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2109765950531848723479 : Int) * (2109765950531848723479 : Int) * (1962543831192210124509887199731674501562500 : Int) = (4451112366023555154976782544766241805863441 : Int) * 1400908216548182761250 * 1400908216548182761250 := rfl
  have hBridge6 : (q11EdgeS004G014082P03U * q11EdgeS004G014082P03U) = N3.frac (4451112366023555154976782544766241805863441) (1962543831192210124509887199731674501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P03U ^ 2) = (q11EdgeS004G014082P03U * q11EdgeS004G014082P03U) := pow_two q11EdgeS004G014082P03U
  have hBridge8 : (q11EdgeS004G014082P03U ^ 2) = N3.frac (4451112366023555154976782544766241805863441) (1962543831192210124509887199731674501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt10 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (795677210130000000 : Int) * (795677210130000000 : Int) * (1256028051963014479686327807828271681 : Int) = (633102222720260174616900000000000000 : Int) * 1120726573238546209 * 1120726573238546209 := rfl
  have hBridge14 : (q11EdgeS004G014082Y * q11EdgeS004G014082Y) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G014082Y ^ 2) = (q11EdgeS004G014082Y * q11EdgeS004G014082Y) := pow_two q11EdgeS004G014082Y
  have hBridge16 : (q11EdgeS004G014082Y ^ 2) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := hBridge15.trans hBridge14
  have hInt17 : (1962543831192210124509887199731674501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1962543831192210124509887199731674501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4451112366023555154976782544766241805863441 : Int) * 1256028051963014479686327807828271681 + (633102222720260174616900000000000000 : Int) * 1962543831192210124509887199731674501562500) * (1962543831192210124509887199731674501562500 : Int) = (5440334589023961677815688794766241805863441 : Int) * 1962543831192210124509887199731674501562500 * 1256028051963014479686327807828271681 := rfl
  have hBridge21 : ((q11EdgeS004G014082P03U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = N3.frac (5440334589023961677815688794766241805863441) (1962543831192210124509887199731674501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G014082P03LogArgument = N3.frac (5440334589023961677815688794766241805863441) (1962543831192210124509887199731674501562500) := rfl
  have hInt23 : (1962543831192210124509887199731674501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1962543831192210124509887199731674501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5440334589023961677815688794766241805863441 : Int) * 1962543831192210124509887199731674501562500 = (5440334589023961677815688794766241805863441 : Int) * 1962543831192210124509887199731674501562500 := rfl
  have hBridge26 : ((q11EdgeS004G014082P03U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = q11EdgeS004G014082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G014082P03AtanArgument_exact : q11EdgeS004G014082P03U / q11EdgeS004G014082Y = q11EdgeS004G014082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G014082P03U = N3.frac (2109765950531848723479) (1400908216548182761250) := rfl
  have hBridge2 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt3 : (1400908216548182761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (331532170887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (795677210130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2109765950531848723479 : Int) * 1120726573238546209 * (331532170887500000000 : Int) = (703255316843949574493 : Int) * 1400908216548182761250 * (795677210130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G014082P03U / q11EdgeS004G014082Y) = N3.frac (703255316843949574493) (331532170887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G014082P03AtanArgument = N3.frac (703255316843949574493) (331532170887500000000) := rfl
  have hInt10 : (331532170887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (331532170887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (703255316843949574493 : Int) * 331532170887500000000 = (703255316843949574493 : Int) * 331532170887500000000 := rfl
  have hBridge13 : (q11EdgeS004G014082P03U / q11EdgeS004G014082Y) = q11EdgeS004G014082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G014082P03LogK : Int := 2
def q11EdgeS004G014082P03LogDown : Rat := ((380992200311 : Rat) / 549755813888)
def q11EdgeS004G014082P03LogUp : Rat := ((761984400623 : Rat) / 1099511627776)
def q11EdgeS004G014082P03LogY : Rat := ((-168763613577 : Rat) / 930748014199)
theorem q11EdgeS004G014082P03LogK_exact : logRed q11EdgeS004G014082P03LogArgument = q11EdgeS004G014082P03LogK := by
  have hBridge1 : q11EdgeS004G014082P03LogArgument = N3.frac (5440334589023961677815688794766241805863441) (1962543831192210124509887199731674501562500) := rfl
  have hInt2 : (1962543831192210124509887199731674501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-814138228060881899183328243915784447441339 : Int) * 5440334589023961677815688794766241805863441 + (2256858823721478043452961359071280037570939 : Int) * 1962543831192210124509887199731674501562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G014082P03LogArgument.num = (5440334589023961677815688794766241805863441 : Int) ∧ q11EdgeS004G014082P03LogArgument.den = (1962543831192210124509887199731674501562500 : Nat) := N3.canonical hInt2 (-814138228060881899183328243915784447441339) (2256858823721478043452961359071280037570939) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5440334589023961677815688794766241805863441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5440334589023961677815688794766241805863441 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5440334589023961677815688794766241805863441 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1962543831192210124509887199731674501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1962543831192210124509887199731674501562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1962543831192210124509887199731674501562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1962543831192210124509887199731674501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3925087662384420249019774399463349003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5440334589023961677815688794766241805863441 : Int) * 1 * (3925087662384420249019774399463349003125000 : Int) = (5440334589023961677815688794766241805863441 : Int) * 1962543831192210124509887199731674501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G014082P03LogArgument / pow2z (1 : Int)) = N3.frac (5440334589023961677815688794766241805863441) (3925087662384420249019774399463349003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (3925087662384420249019774399463349003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3925087662384420249019774399463349003124999 rfl
  have hInt41 : (4 : Int) * 3925087662384420249019774399463349003125000 < (5440334589023961677815688794766241805863441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 620653117534204037367968786445329405090322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G014082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G014082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G014082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5440334589023961677815688794766241805863441 : Int) - (Nat.log2 1962543831192210124509887199731674501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G014082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G014082P03LogDown_exact : rdn (q11EdgeS004G014082P03LogArgument / pow2z q11EdgeS004G014082P03LogK) = q11EdgeS004G014082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G014082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G014082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P03LogArgument = N3.frac (5440334589023961677815688794766241805863441) (1962543831192210124509887199731674501562500) := rfl
  have hInt10 : (1962543831192210124509887199731674501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7850175324768840498039548798926698006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5440334589023961677815688794766241805863441 : Int) * 1 * (7850175324768840498039548798926698006250000 : Int) = (5440334589023961677815688794766241805863441 : Int) * 1962543831192210124509887199731674501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P03LogArgument / pow2z q11EdgeS004G014082P03LogK) = N3.frac (5440334589023961677815688794766241805863441) (7850175324768840498039548798926698006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7850175324768840498039548798926698006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (761984400622 : Int) * 7850175324768840498039548798926698006250000 ≤ (5440334589023961677815688794766241805863441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212969842786497242594140172925135191037216 rfl
  have hInt18 : (5440334589023961677815688794766241805863441 : Int) * 1099511627776 < ((761984400622 : Int)+1) * 7850175324768840498039548798926698006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5637205481982343255445408626001562815212783 rfl
  have hBridge19 : (rdn (q11EdgeS004G014082P03LogArgument / pow2z q11EdgeS004G014082P03LogK)) = N3.frac (761984400622) 1099511627776 := root129_rdn_cert (761984400622 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082P03LogDown = N3.frac (380992200311) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (761984400622 : Int) * 549755813888 = (380992200311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G014082P03LogArgument / pow2z q11EdgeS004G014082P03LogK)) = q11EdgeS004G014082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082P03LogUp_exact : rup (q11EdgeS004G014082P03LogArgument / pow2z q11EdgeS004G014082P03LogK) = q11EdgeS004G014082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G014082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G014082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P03LogArgument = N3.frac (5440334589023961677815688794766241805863441) (1962543831192210124509887199731674501562500) := rfl
  have hInt10 : (1962543831192210124509887199731674501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7850175324768840498039548798926698006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5440334589023961677815688794766241805863441 : Int) * 1 * (7850175324768840498039548798926698006250000 : Int) = (5440334589023961677815688794766241805863441 : Int) * 1962543831192210124509887199731674501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P03LogArgument / pow2z q11EdgeS004G014082P03LogK) = N3.frac (5440334589023961677815688794766241805863441) (7850175324768840498039548798926698006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7850175324768840498039548798926698006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((761984400623 : Int)-1) * 7850175324768840498039548798926698006250000 < (5440334589023961677815688794766241805863441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2212969842786497242594140172925135191037215 rfl
  have hInt18 : (5440334589023961677815688794766241805863441 : Int) * 1099511627776 ≤ (761984400623 : Int) * 7850175324768840498039548798926698006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5637205481982343255445408626001562815212784 rfl
  have hBridge19 : (rup (q11EdgeS004G014082P03LogArgument / pow2z q11EdgeS004G014082P03LogK)) = N3.frac (761984400623) 1099511627776 := root129_rup_cert (761984400623 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082P03LogUp = N3.frac (761984400623) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (761984400623 : Int) * 1099511627776 = (761984400623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G014082P03LogArgument / pow2z q11EdgeS004G014082P03LogK)) = q11EdgeS004G014082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082P03LogY_exact : logCoordinate q11EdgeS004G014082P03LogDown = q11EdgeS004G014082P03LogY := by
  have hBridge1 : q11EdgeS004G014082P03LogDown = N3.frac (380992200311) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((380992200311 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-168763613577 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G014082P03LogDown - (1 : Rat)) = N3.frac (-168763613577) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((380992200311 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (930748014199 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G014082P03LogDown + (1 : Rat)) = N3.frac (930748014199) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-168763613577 : Int) * 549755813888 * (930748014199 : Int) = (-168763613577 : Int) * 549755813888 * (930748014199 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G014082P03LogDown - (1 : Rat)) / (q11EdgeS004G014082P03LogDown + (1 : Rat))) = N3.frac (-168763613577) (930748014199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G014082P03LogDown = ((q11EdgeS004G014082P03LogDown - (1 : Rat)) / (q11EdgeS004G014082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G014082P03LogDown = N3.frac (-168763613577) (930748014199) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G014082P03LogY = N3.frac (-168763613577) (930748014199) := rfl
  have hInt23 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-168763613577 : Int) * 930748014199 = (-168763613577 : Int) * 930748014199 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G014082P03LogDown = q11EdgeS004G014082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G014082P03LogH0 : Rat := ((189937433171201925678442113661858840590492489277160993232147076282021150106257788920131359620643673019676496447753042509772 : Rat) / 187837332660752971061944231000868066504545413774358025523682303742970960368536494154370330752803504912127279650407958330385)
def q11EdgeS004G014082P03LogH1 : Rat := ((221209463932891346984136401106936306209682531095275425589791489829802889538719265464284015816522209 : Rat) / 650487462875811156999149347623363426046198179645676241636254070612192573701933182538261789546393155)
def q11EdgeS004G014082P03LogH2 : Rat := ((51265585872598280517713009437135142453857379111421658772465225290892934752 : Rat) / 250295729208786874824559797232892861880570404364862735191801664538958198385)
def q11EdgeS004G014082P03LogH3 : Rat := ((8471846979439585616796603884463873983521401168535 : Rat) / 57785542967907038659297607392193643259707665306477)
def q11EdgeS004G014082P03LogH4 : Rat := ((9785540940697303770341972 : Rat) / 85762894727602808655548499)
def q11EdgeS004G014082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082P03LogP1 : Rat := ((28481157267566978734929 : Rat) / 866291865935381905611601)
def q11EdgeS004G014082P03LogP2 : Rat := ((811176319299883330322436575043947689244635041 : Rat) / 750461596985805696873994901197320042333865783201)
def q11EdgeS004G014082P03LogP3 : Rat := ((23103240321706104188986036330063032088880952072165968942146484047089 : Rat) / 650118777165680194349505966838682758131351699648994117381303024776514801)
def q11EdgeS004G014082P03LogP4 : Rat := ((658007020992906273130760379915509107359951089832632149259873378879992160460586801285071681 : Rat) / 563192608550485850215713720886028940299738683675910165918834693170729501040634790076417133806401)
def q11EdgeS004G014082P03LogP5 : Rat := ((18740801448062210044765000779889029723489884940549164063583291966717310353825174504551985324486660480186463445649 : Rat) / 487889175742215509251803197404852120791027048764566300061512477254470026931263621180182677280009103667863064027033658001)
def q11EdgeS004G014082P03LogP6 : Rat := ((533759713362506772581116980419069842964030117533145260678820859472952369716452839085241172220404152171017223205467936595727572369373921 : Rat) / 422654424423399339674696186230424050916817817664508035704278114943341591056361025356511745519497596533007473713912485928570894207091684172069601)
theorem q11EdgeS004G014082P03LogH6_exact : hsum (q11EdgeS004G014082P03LogY ^ 2) 6 0 = q11EdgeS004G014082P03LogH6 := by
  have hBridge1 : q11EdgeS004G014082P03LogY = N3.frac (-168763613577) (930748014199) := rfl
  have hInt2 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-168763613577 : Int) * (-168763613577 : Int) * (866291865935381905611601 : Int) = (28481157267566978734929 : Int) * 930748014199 * 930748014199 := rfl
  have hBridge6 : (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) = N3.frac (28481157267566978734929) (866291865935381905611601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P03LogY ^ 2) = (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) := pow_two q11EdgeS004G014082P03LogY
  have hBridge8 : (q11EdgeS004G014082P03LogY ^ 2) = N3.frac (28481157267566978734929) (866291865935381905611601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G014082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G014082P03LogH5_exact : hsum (q11EdgeS004G014082P03LogY ^ 2) 5 1 = q11EdgeS004G014082P03LogH5 := by
  have hBridge1 : q11EdgeS004G014082P03LogY = N3.frac (-168763613577) (930748014199) := rfl
  have hInt2 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-168763613577 : Int) * (-168763613577 : Int) * (866291865935381905611601 : Int) = (28481157267566978734929 : Int) * 930748014199 * 930748014199 := rfl
  have hBridge6 : (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) = N3.frac (28481157267566978734929) (866291865935381905611601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P03LogY ^ 2) = (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) := pow_two q11EdgeS004G014082P03LogY
  have hBridge8 : (q11EdgeS004G014082P03LogY ^ 2) = N3.frac (28481157267566978734929) (866291865935381905611601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28481157267566978734929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 866291865935381905611601 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G014082P03LogY ^ 2) * q11EdgeS004G014082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082P03LogY ^ 2) * q11EdgeS004G014082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082P03LogY ^ 2) * q11EdgeS004G014082P03LogH6)) = q11EdgeS004G014082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P03LogY ^ 2) 5 0 q11EdgeS004G014082P03LogH6 q11EdgeS004G014082P03LogH5 q11EdgeS004G014082P03LogH6_exact hBridge32
theorem q11EdgeS004G014082P03LogH4_exact : hsum (q11EdgeS004G014082P03LogY ^ 2) 4 2 = q11EdgeS004G014082P03LogH4 := by
  have hBridge1 : q11EdgeS004G014082P03LogY = N3.frac (-168763613577) (930748014199) := rfl
  have hInt2 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-168763613577 : Int) * (-168763613577 : Int) * (866291865935381905611601 : Int) = (28481157267566978734929 : Int) * 930748014199 * 930748014199 := rfl
  have hBridge6 : (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) = N3.frac (28481157267566978734929) (866291865935381905611601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P03LogY ^ 2) = (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) := pow_two q11EdgeS004G014082P03LogY
  have hBridge8 : (q11EdgeS004G014082P03LogY ^ 2) = N3.frac (28481157267566978734929) (866291865935381905611601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P03LogH4 = N3.frac (9785540940697303770341972) (85762894727602808655548499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9529210525289200961727611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28481157267566978734929 : Int) * (1 : Int) * (9529210525289200961727611 : Int) = (28481157267566978734929 : Int) * 866291865935381905611601 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G014082P03LogY ^ 2) * q11EdgeS004G014082P03LogH5) = N3.frac (28481157267566978734929) (9529210525289200961727611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9529210525289200961727611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85762894727602808655548499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9529210525289200961727611 + (28481157267566978734929 : Int) * 9) * (85762894727602808655548499 : Int) = (9785540940697303770341972 : Int) * 9 * 9529210525289200961727611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082P03LogY ^ 2) * q11EdgeS004G014082P03LogH5)) = N3.frac (9785540940697303770341972) (85762894727602808655548499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85762894727602808655548499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85762894727602808655548499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9785540940697303770341972 : Int) * 85762894727602808655548499 = (9785540940697303770341972 : Int) * 85762894727602808655548499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082P03LogY ^ 2) * q11EdgeS004G014082P03LogH5)) = q11EdgeS004G014082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P03LogY ^ 2) 4 1 q11EdgeS004G014082P03LogH5 q11EdgeS004G014082P03LogH4 q11EdgeS004G014082P03LogH5_exact hBridge32
theorem q11EdgeS004G014082P03LogH3_exact : hsum (q11EdgeS004G014082P03LogY ^ 2) 3 3 = q11EdgeS004G014082P03LogH3 := by
  have hBridge1 : q11EdgeS004G014082P03LogY = N3.frac (-168763613577) (930748014199) := rfl
  have hInt2 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-168763613577 : Int) * (-168763613577 : Int) * (866291865935381905611601 : Int) = (28481157267566978734929 : Int) * 930748014199 * 930748014199 := rfl
  have hBridge6 : (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) = N3.frac (28481157267566978734929) (866291865935381905611601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P03LogY ^ 2) = (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) := pow_two q11EdgeS004G014082P03LogY
  have hBridge8 : (q11EdgeS004G014082P03LogY ^ 2) = N3.frac (28481157267566978734929) (866291865935381905611601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P03LogH3 = N3.frac (8471846979439585616796603884463873983521401168535) (57785542967907038659297607392193643259707665306477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P03LogH4 = N3.frac (9785540940697303770341972) (85762894727602808655548499) := rfl
  have hInt19 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85762894727602808655548499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8255077566843862665613943913170520465672523615211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28481157267566978734929 : Int) * (9785540940697303770341972 : Int) * (8255077566843862665613943913170520465672523615211 : Int) = (30967058942246135883237138756193359692696793332 : Int) * 866291865935381905611601 * 85762894727602808655548499 := rfl
  have hBridge23 : ((q11EdgeS004G014082P03LogY ^ 2) * q11EdgeS004G014082P03LogH4) = N3.frac (30967058942246135883237138756193359692696793332) (8255077566843862665613943913170520465672523615211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8255077566843862665613943913170520465672523615211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57785542967907038659297607392193643259707665306477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8255077566843862665613943913170520465672523615211 + (30967058942246135883237138756193359692696793332 : Int) * 7) * (57785542967907038659297607392193643259707665306477 : Int) = (8471846979439585616796603884463873983521401168535 : Int) * 7 * 8255077566843862665613943913170520465672523615211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082P03LogY ^ 2) * q11EdgeS004G014082P03LogH4)) = N3.frac (8471846979439585616796603884463873983521401168535) (57785542967907038659297607392193643259707665306477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57785542967907038659297607392193643259707665306477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57785542967907038659297607392193643259707665306477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8471846979439585616796603884463873983521401168535 : Int) * 57785542967907038659297607392193643259707665306477 = (8471846979439585616796603884463873983521401168535 : Int) * 57785542967907038659297607392193643259707665306477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082P03LogY ^ 2) * q11EdgeS004G014082P03LogH4)) = q11EdgeS004G014082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P03LogY ^ 2) 3 2 q11EdgeS004G014082P03LogH4 q11EdgeS004G014082P03LogH3 q11EdgeS004G014082P03LogH4_exact hBridge32
theorem q11EdgeS004G014082P03LogH2_exact : hsum (q11EdgeS004G014082P03LogY ^ 2) 2 4 = q11EdgeS004G014082P03LogH2 := by
  have hBridge1 : q11EdgeS004G014082P03LogY = N3.frac (-168763613577) (930748014199) := rfl
  have hInt2 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-168763613577 : Int) * (-168763613577 : Int) * (866291865935381905611601 : Int) = (28481157267566978734929 : Int) * 930748014199 * 930748014199 := rfl
  have hBridge6 : (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) = N3.frac (28481157267566978734929) (866291865935381905611601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P03LogY ^ 2) = (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) := pow_two q11EdgeS004G014082P03LogY
  have hBridge8 : (q11EdgeS004G014082P03LogY ^ 2) = N3.frac (28481157267566978734929) (866291865935381905611601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P03LogH2 = N3.frac (51265585872598280517713009437135142453857379111421658772465225290892934752) (250295729208786874824559797232892861880570404364862735191801664538958198385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P03LogH3 = N3.frac (8471846979439585616796603884463873983521401168535) (57785542967907038659297607392193643259707665306477) := rfl
  have hInt19 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57785542967907038659297607392193643259707665306477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50059145841757374964911959446578572376114080872972547038360332907791639677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28481157267566978734929 : Int) * (8471846979439585616796603884463873983521401168535 : Int) * (50059145841757374964911959446578572376114080872972547038360332907791639677 : Int) = (241288006168181110560209998111314015548659647689822346820978476620259015 : Int) * 866291865935381905611601 * 57785542967907038659297607392193643259707665306477 := rfl
  have hBridge23 : ((q11EdgeS004G014082P03LogY ^ 2) * q11EdgeS004G014082P03LogH3) = N3.frac (241288006168181110560209998111314015548659647689822346820978476620259015) (50059145841757374964911959446578572376114080872972547038360332907791639677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50059145841757374964911959446578572376114080872972547038360332907791639677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (250295729208786874824559797232892861880570404364862735191801664538958198385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50059145841757374964911959446578572376114080872972547038360332907791639677 + (241288006168181110560209998111314015548659647689822346820978476620259015 : Int) * 5) * (250295729208786874824559797232892861880570404364862735191801664538958198385 : Int) = (51265585872598280517713009437135142453857379111421658772465225290892934752 : Int) * 5 * 50059145841757374964911959446578572376114080872972547038360332907791639677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082P03LogY ^ 2) * q11EdgeS004G014082P03LogH3)) = N3.frac (51265585872598280517713009437135142453857379111421658772465225290892934752) (250295729208786874824559797232892861880570404364862735191801664538958198385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (250295729208786874824559797232892861880570404364862735191801664538958198385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (250295729208786874824559797232892861880570404364862735191801664538958198385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51265585872598280517713009437135142453857379111421658772465225290892934752 : Int) * 250295729208786874824559797232892861880570404364862735191801664538958198385 = (51265585872598280517713009437135142453857379111421658772465225290892934752 : Int) * 250295729208786874824559797232892861880570404364862735191801664538958198385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082P03LogY ^ 2) * q11EdgeS004G014082P03LogH3)) = q11EdgeS004G014082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P03LogY ^ 2) 2 3 q11EdgeS004G014082P03LogH3 q11EdgeS004G014082P03LogH2 q11EdgeS004G014082P03LogH3_exact hBridge32
theorem q11EdgeS004G014082P03LogH1_exact : hsum (q11EdgeS004G014082P03LogY ^ 2) 1 5 = q11EdgeS004G014082P03LogH1 := by
  have hBridge1 : q11EdgeS004G014082P03LogY = N3.frac (-168763613577) (930748014199) := rfl
  have hInt2 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-168763613577 : Int) * (-168763613577 : Int) * (866291865935381905611601 : Int) = (28481157267566978734929 : Int) * 930748014199 * 930748014199 := rfl
  have hBridge6 : (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) = N3.frac (28481157267566978734929) (866291865935381905611601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P03LogY ^ 2) = (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) := pow_two q11EdgeS004G014082P03LogY
  have hBridge8 : (q11EdgeS004G014082P03LogY ^ 2) = N3.frac (28481157267566978734929) (866291865935381905611601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P03LogH1 = N3.frac (221209463932891346984136401106936306209682531095275425589791489829802889538719265464284015816522209) (650487462875811156999149347623363426046198179645676241636254070612192573701933182538261789546393155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P03LogH2 = N3.frac (51265585872598280517713009437135142453857379111421658772465225290892934752) (250295729208786874824559797232892861880570404364862735191801664538958198385) := rfl
  have hInt19 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (250295729208786874824559797232892861880570404364862735191801664538958198385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (216829154291937052333049782541121142015399393215225413878751356870730857900644394179420596515464385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28481157267566978734929 : Int) * (51265585872598280517713009437135142453857379111421658772465225290892934752 : Int) * (216829154291937052333049782541121142015399393215225413878751356870730857900644394179420596515464385 : Int) = (1460103213651431550362206188605054731427712626683337237013377653024010546024957094954473100352608 : Int) * 866291865935381905611601 * 250295729208786874824559797232892861880570404364862735191801664538958198385 := rfl
  have hBridge23 : ((q11EdgeS004G014082P03LogY ^ 2) * q11EdgeS004G014082P03LogH2) = N3.frac (1460103213651431550362206188605054731427712626683337237013377653024010546024957094954473100352608) (216829154291937052333049782541121142015399393215225413878751356870730857900644394179420596515464385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (216829154291937052333049782541121142015399393215225413878751356870730857900644394179420596515464385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (650487462875811156999149347623363426046198179645676241636254070612192573701933182538261789546393155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 216829154291937052333049782541121142015399393215225413878751356870730857900644394179420596515464385 + (1460103213651431550362206188605054731427712626683337237013377653024010546024957094954473100352608 : Int) * 3) * (650487462875811156999149347623363426046198179645676241636254070612192573701933182538261789546393155 : Int) = (221209463932891346984136401106936306209682531095275425589791489829802889538719265464284015816522209 : Int) * 3 * 216829154291937052333049782541121142015399393215225413878751356870730857900644394179420596515464385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082P03LogY ^ 2) * q11EdgeS004G014082P03LogH2)) = N3.frac (221209463932891346984136401106936306209682531095275425589791489829802889538719265464284015816522209) (650487462875811156999149347623363426046198179645676241636254070612192573701933182538261789546393155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (650487462875811156999149347623363426046198179645676241636254070612192573701933182538261789546393155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (650487462875811156999149347623363426046198179645676241636254070612192573701933182538261789546393155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (221209463932891346984136401106936306209682531095275425589791489829802889538719265464284015816522209 : Int) * 650487462875811156999149347623363426046198179645676241636254070612192573701933182538261789546393155 = (221209463932891346984136401106936306209682531095275425589791489829802889538719265464284015816522209 : Int) * 650487462875811156999149347623363426046198179645676241636254070612192573701933182538261789546393155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082P03LogY ^ 2) * q11EdgeS004G014082P03LogH2)) = q11EdgeS004G014082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P03LogY ^ 2) 1 4 q11EdgeS004G014082P03LogH2 q11EdgeS004G014082P03LogH1 q11EdgeS004G014082P03LogH2_exact hBridge32
theorem q11EdgeS004G014082P03LogH0_exact : hsum (q11EdgeS004G014082P03LogY ^ 2) 0 6 = q11EdgeS004G014082P03LogH0 := by
  have hBridge1 : q11EdgeS004G014082P03LogY = N3.frac (-168763613577) (930748014199) := rfl
  have hInt2 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-168763613577 : Int) * (-168763613577 : Int) * (866291865935381905611601 : Int) = (28481157267566978734929 : Int) * 930748014199 * 930748014199 := rfl
  have hBridge6 : (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) = N3.frac (28481157267566978734929) (866291865935381905611601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P03LogY ^ 2) = (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) := pow_two q11EdgeS004G014082P03LogY
  have hBridge8 : (q11EdgeS004G014082P03LogY ^ 2) = N3.frac (28481157267566978734929) (866291865935381905611601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P03LogH0 = N3.frac (189937433171201925678442113661858840590492489277160993232147076282021150106257788920131359620643673019676496447753042509772) (187837332660752971061944231000868066504545413774358025523682303742970960368536494154370330752803504912127279650407958330385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P03LogH1 = N3.frac (221209463932891346984136401106936306209682531095275425589791489829802889538719265464284015816522209) (650487462875811156999149347623363426046198179645676241636254070612192573701933182538261789546393155) := rfl
  have hInt19 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (650487462875811156999149347623363426046198179645676241636254070612192573701933182538261789546393155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (187837332660752971061944231000868066504545413774358025523682303742970960368536494154370330752803504912127279650407958330385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28481157267566978734929 : Int) * (221209463932891346984136401106936306209682531095275425589791489829802889538719265464284015816522209 : Int) * (187837332660752971061944231000868066504545413774358025523682303742970960368536494154370330752803504912127279650407958330385 : Int) = (2100100510448954616497882660990774085947075502802967708464772539050189737721294765761028867840168107549216797345084179387 : Int) * 866291865935381905611601 * 650487462875811156999149347623363426046198179645676241636254070612192573701933182538261789546393155 := rfl
  have hBridge23 : ((q11EdgeS004G014082P03LogY ^ 2) * q11EdgeS004G014082P03LogH1) = N3.frac (2100100510448954616497882660990774085947075502802967708464772539050189737721294765761028867840168107549216797345084179387) (187837332660752971061944231000868066504545413774358025523682303742970960368536494154370330752803504912127279650407958330385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187837332660752971061944231000868066504545413774358025523682303742970960368536494154370330752803504912127279650407958330385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (187837332660752971061944231000868066504545413774358025523682303742970960368536494154370330752803504912127279650407958330385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 187837332660752971061944231000868066504545413774358025523682303742970960368536494154370330752803504912127279650407958330385 + (2100100510448954616497882660990774085947075502802967708464772539050189737721294765761028867840168107549216797345084179387 : Int) * 1) * (187837332660752971061944231000868066504545413774358025523682303742970960368536494154370330752803504912127279650407958330385 : Int) = (189937433171201925678442113661858840590492489277160993232147076282021150106257788920131359620643673019676496447753042509772 : Int) * 1 * 187837332660752971061944231000868066504545413774358025523682303742970960368536494154370330752803504912127279650407958330385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082P03LogY ^ 2) * q11EdgeS004G014082P03LogH1)) = N3.frac (189937433171201925678442113661858840590492489277160993232147076282021150106257788920131359620643673019676496447753042509772) (187837332660752971061944231000868066504545413774358025523682303742970960368536494154370330752803504912127279650407958330385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (187837332660752971061944231000868066504545413774358025523682303742970960368536494154370330752803504912127279650407958330385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187837332660752971061944231000868066504545413774358025523682303742970960368536494154370330752803504912127279650407958330385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (189937433171201925678442113661858840590492489277160993232147076282021150106257788920131359620643673019676496447753042509772 : Int) * 187837332660752971061944231000868066504545413774358025523682303742970960368536494154370330752803504912127279650407958330385 = (189937433171201925678442113661858840590492489277160993232147076282021150106257788920131359620643673019676496447753042509772 : Int) * 187837332660752971061944231000868066504545413774358025523682303742970960368536494154370330752803504912127279650407958330385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082P03LogY ^ 2) * q11EdgeS004G014082P03LogH1)) = q11EdgeS004G014082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P03LogY ^ 2) 0 5 q11EdgeS004G014082P03LogH1 q11EdgeS004G014082P03LogH0 q11EdgeS004G014082P03LogH1_exact hBridge32
theorem q11EdgeS004G014082P03LogP0_exact : (q11EdgeS004G014082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G014082P03LogP0 := by
  have hBridge1 : q11EdgeS004G014082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G014082P03LogP1_exact : (q11EdgeS004G014082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G014082P03LogP1 := by
  have hBridge1 : q11EdgeS004G014082P03LogP1 = N3.frac (28481157267566978734929) (866291865935381905611601) := rfl
  have hBridge2 : q11EdgeS004G014082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082P03LogY = N3.frac (-168763613577) (930748014199) := rfl
  have hInt4 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-168763613577 : Int) * (-168763613577 : Int) * (866291865935381905611601 : Int) = (28481157267566978734929 : Int) * 930748014199 * 930748014199 := rfl
  have hBridge8 : (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) = N3.frac (28481157267566978734929) (866291865935381905611601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P03LogY ^ 2) = (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) := pow_two q11EdgeS004G014082P03LogY
  have hBridge10 : (q11EdgeS004G014082P03LogY ^ 2) = N3.frac (28481157267566978734929) (866291865935381905611601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28481157267566978734929 : Int) * (866291865935381905611601 : Int) = (28481157267566978734929 : Int) * 1 * 866291865935381905611601 := rfl
  have hBridge15 : (q11EdgeS004G014082P03LogP0 * (q11EdgeS004G014082P03LogY ^ 2)) = N3.frac (28481157267566978734929) (866291865935381905611601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28481157267566978734929 : Int) * 866291865935381905611601 = (28481157267566978734929 : Int) * 866291865935381905611601 := rfl
  have hBridge19 : (q11EdgeS004G014082P03LogP0 * (q11EdgeS004G014082P03LogY ^ 2)) = q11EdgeS004G014082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P03LogY ^ 2) 0 q11EdgeS004G014082P03LogP0 q11EdgeS004G014082P03LogP1 q11EdgeS004G014082P03LogP0_exact hBridge19
theorem q11EdgeS004G014082P03LogP2_exact : (q11EdgeS004G014082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G014082P03LogP2 := by
  have hBridge1 : q11EdgeS004G014082P03LogP2 = N3.frac (811176319299883330322436575043947689244635041) (750461596985805696873994901197320042333865783201) := rfl
  have hBridge2 : q11EdgeS004G014082P03LogP1 = N3.frac (28481157267566978734929) (866291865935381905611601) := rfl
  have hBridge3 : q11EdgeS004G014082P03LogY = N3.frac (-168763613577) (930748014199) := rfl
  have hInt4 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-168763613577 : Int) * (-168763613577 : Int) * (866291865935381905611601 : Int) = (28481157267566978734929 : Int) * 930748014199 * 930748014199 := rfl
  have hBridge8 : (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) = N3.frac (28481157267566978734929) (866291865935381905611601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P03LogY ^ 2) = (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) := pow_two q11EdgeS004G014082P03LogY
  have hBridge10 : (q11EdgeS004G014082P03LogY ^ 2) = N3.frac (28481157267566978734929) (866291865935381905611601) := hBridge9.trans hBridge8
  have hInt11 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (750461596985805696873994901197320042333865783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28481157267566978734929 : Int) * (28481157267566978734929 : Int) * (750461596985805696873994901197320042333865783201 : Int) = (811176319299883330322436575043947689244635041 : Int) * 866291865935381905611601 * 866291865935381905611601 := rfl
  have hBridge15 : (q11EdgeS004G014082P03LogP1 * (q11EdgeS004G014082P03LogY ^ 2)) = N3.frac (811176319299883330322436575043947689244635041) (750461596985805696873994901197320042333865783201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (750461596985805696873994901197320042333865783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (750461596985805696873994901197320042333865783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (811176319299883330322436575043947689244635041 : Int) * 750461596985805696873994901197320042333865783201 = (811176319299883330322436575043947689244635041 : Int) * 750461596985805696873994901197320042333865783201 := rfl
  have hBridge19 : (q11EdgeS004G014082P03LogP1 * (q11EdgeS004G014082P03LogY ^ 2)) = q11EdgeS004G014082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P03LogY ^ 2) 1 q11EdgeS004G014082P03LogP1 q11EdgeS004G014082P03LogP2 q11EdgeS004G014082P03LogP1_exact hBridge19
theorem q11EdgeS004G014082P03LogP3_exact : (q11EdgeS004G014082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G014082P03LogP3 := by
  have hBridge1 : q11EdgeS004G014082P03LogP3 = N3.frac (23103240321706104188986036330063032088880952072165968942146484047089) (650118777165680194349505966838682758131351699648994117381303024776514801) := rfl
  have hBridge2 : q11EdgeS004G014082P03LogP2 = N3.frac (811176319299883330322436575043947689244635041) (750461596985805696873994901197320042333865783201) := rfl
  have hBridge3 : q11EdgeS004G014082P03LogY = N3.frac (-168763613577) (930748014199) := rfl
  have hInt4 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-168763613577 : Int) * (-168763613577 : Int) * (866291865935381905611601 : Int) = (28481157267566978734929 : Int) * 930748014199 * 930748014199 := rfl
  have hBridge8 : (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) = N3.frac (28481157267566978734929) (866291865935381905611601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P03LogY ^ 2) = (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) := pow_two q11EdgeS004G014082P03LogY
  have hBridge10 : (q11EdgeS004G014082P03LogY ^ 2) = N3.frac (28481157267566978734929) (866291865935381905611601) := hBridge9.trans hBridge8
  have hInt11 : (750461596985805696873994901197320042333865783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (650118777165680194349505966838682758131351699648994117381303024776514801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (811176319299883330322436575043947689244635041 : Int) * (28481157267566978734929 : Int) * (650118777165680194349505966838682758131351699648994117381303024776514801 : Int) = (23103240321706104188986036330063032088880952072165968942146484047089 : Int) * 750461596985805696873994901197320042333865783201 * 866291865935381905611601 := rfl
  have hBridge15 : (q11EdgeS004G014082P03LogP2 * (q11EdgeS004G014082P03LogY ^ 2)) = N3.frac (23103240321706104188986036330063032088880952072165968942146484047089) (650118777165680194349505966838682758131351699648994117381303024776514801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (650118777165680194349505966838682758131351699648994117381303024776514801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (650118777165680194349505966838682758131351699648994117381303024776514801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23103240321706104188986036330063032088880952072165968942146484047089 : Int) * 650118777165680194349505966838682758131351699648994117381303024776514801 = (23103240321706104188986036330063032088880952072165968942146484047089 : Int) * 650118777165680194349505966838682758131351699648994117381303024776514801 := rfl
  have hBridge19 : (q11EdgeS004G014082P03LogP2 * (q11EdgeS004G014082P03LogY ^ 2)) = q11EdgeS004G014082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P03LogY ^ 2) 2 q11EdgeS004G014082P03LogP2 q11EdgeS004G014082P03LogP3 q11EdgeS004G014082P03LogP2_exact hBridge19
theorem q11EdgeS004G014082P03LogP4_exact : (q11EdgeS004G014082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G014082P03LogP4 := by
  have hBridge1 : q11EdgeS004G014082P03LogP4 = N3.frac (658007020992906273130760379915509107359951089832632149259873378879992160460586801285071681) (563192608550485850215713720886028940299738683675910165918834693170729501040634790076417133806401) := rfl
  have hBridge2 : q11EdgeS004G014082P03LogP3 = N3.frac (23103240321706104188986036330063032088880952072165968942146484047089) (650118777165680194349505966838682758131351699648994117381303024776514801) := rfl
  have hBridge3 : q11EdgeS004G014082P03LogY = N3.frac (-168763613577) (930748014199) := rfl
  have hInt4 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-168763613577 : Int) * (-168763613577 : Int) * (866291865935381905611601 : Int) = (28481157267566978734929 : Int) * 930748014199 * 930748014199 := rfl
  have hBridge8 : (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) = N3.frac (28481157267566978734929) (866291865935381905611601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P03LogY ^ 2) = (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) := pow_two q11EdgeS004G014082P03LogY
  have hBridge10 : (q11EdgeS004G014082P03LogY ^ 2) = N3.frac (28481157267566978734929) (866291865935381905611601) := hBridge9.trans hBridge8
  have hInt11 : (650118777165680194349505966838682758131351699648994117381303024776514801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (563192608550485850215713720886028940299738683675910165918834693170729501040634790076417133806401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23103240321706104188986036330063032088880952072165968942146484047089 : Int) * (28481157267566978734929 : Int) * (563192608550485850215713720886028940299738683675910165918834693170729501040634790076417133806401 : Int) = (658007020992906273130760379915509107359951089832632149259873378879992160460586801285071681 : Int) * 650118777165680194349505966838682758131351699648994117381303024776514801 * 866291865935381905611601 := rfl
  have hBridge15 : (q11EdgeS004G014082P03LogP3 * (q11EdgeS004G014082P03LogY ^ 2)) = N3.frac (658007020992906273130760379915509107359951089832632149259873378879992160460586801285071681) (563192608550485850215713720886028940299738683675910165918834693170729501040634790076417133806401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (563192608550485850215713720886028940299738683675910165918834693170729501040634790076417133806401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (563192608550485850215713720886028940299738683675910165918834693170729501040634790076417133806401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (658007020992906273130760379915509107359951089832632149259873378879992160460586801285071681 : Int) * 563192608550485850215713720886028940299738683675910165918834693170729501040634790076417133806401 = (658007020992906273130760379915509107359951089832632149259873378879992160460586801285071681 : Int) * 563192608550485850215713720886028940299738683675910165918834693170729501040634790076417133806401 := rfl
  have hBridge19 : (q11EdgeS004G014082P03LogP3 * (q11EdgeS004G014082P03LogY ^ 2)) = q11EdgeS004G014082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P03LogY ^ 2) 3 q11EdgeS004G014082P03LogP3 q11EdgeS004G014082P03LogP4 q11EdgeS004G014082P03LogP3_exact hBridge19
theorem q11EdgeS004G014082P03LogP5_exact : (q11EdgeS004G014082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G014082P03LogP5 := by
  have hBridge1 : q11EdgeS004G014082P03LogP5 = N3.frac (18740801448062210044765000779889029723489884940549164063583291966717310353825174504551985324486660480186463445649) (487889175742215509251803197404852120791027048764566300061512477254470026931263621180182677280009103667863064027033658001) := rfl
  have hBridge2 : q11EdgeS004G014082P03LogP4 = N3.frac (658007020992906273130760379915509107359951089832632149259873378879992160460586801285071681) (563192608550485850215713720886028940299738683675910165918834693170729501040634790076417133806401) := rfl
  have hBridge3 : q11EdgeS004G014082P03LogY = N3.frac (-168763613577) (930748014199) := rfl
  have hInt4 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-168763613577 : Int) * (-168763613577 : Int) * (866291865935381905611601 : Int) = (28481157267566978734929 : Int) * 930748014199 * 930748014199 := rfl
  have hBridge8 : (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) = N3.frac (28481157267566978734929) (866291865935381905611601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P03LogY ^ 2) = (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) := pow_two q11EdgeS004G014082P03LogY
  have hBridge10 : (q11EdgeS004G014082P03LogY ^ 2) = N3.frac (28481157267566978734929) (866291865935381905611601) := hBridge9.trans hBridge8
  have hInt11 : (563192608550485850215713720886028940299738683675910165918834693170729501040634790076417133806401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (487889175742215509251803197404852120791027048764566300061512477254470026931263621180182677280009103667863064027033658001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (658007020992906273130760379915509107359951089832632149259873378879992160460586801285071681 : Int) * (28481157267566978734929 : Int) * (487889175742215509251803197404852120791027048764566300061512477254470026931263621180182677280009103667863064027033658001 : Int) = (18740801448062210044765000779889029723489884940549164063583291966717310353825174504551985324486660480186463445649 : Int) * 563192608550485850215713720886028940299738683675910165918834693170729501040634790076417133806401 * 866291865935381905611601 := rfl
  have hBridge15 : (q11EdgeS004G014082P03LogP4 * (q11EdgeS004G014082P03LogY ^ 2)) = N3.frac (18740801448062210044765000779889029723489884940549164063583291966717310353825174504551985324486660480186463445649) (487889175742215509251803197404852120791027048764566300061512477254470026931263621180182677280009103667863064027033658001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (487889175742215509251803197404852120791027048764566300061512477254470026931263621180182677280009103667863064027033658001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (487889175742215509251803197404852120791027048764566300061512477254470026931263621180182677280009103667863064027033658001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18740801448062210044765000779889029723489884940549164063583291966717310353825174504551985324486660480186463445649 : Int) * 487889175742215509251803197404852120791027048764566300061512477254470026931263621180182677280009103667863064027033658001 = (18740801448062210044765000779889029723489884940549164063583291966717310353825174504551985324486660480186463445649 : Int) * 487889175742215509251803197404852120791027048764566300061512477254470026931263621180182677280009103667863064027033658001 := rfl
  have hBridge19 : (q11EdgeS004G014082P03LogP4 * (q11EdgeS004G014082P03LogY ^ 2)) = q11EdgeS004G014082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P03LogY ^ 2) 4 q11EdgeS004G014082P03LogP4 q11EdgeS004G014082P03LogP5 q11EdgeS004G014082P03LogP4_exact hBridge19
theorem q11EdgeS004G014082P03LogP6_exact : (q11EdgeS004G014082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G014082P03LogP6 := by
  have hBridge1 : q11EdgeS004G014082P03LogP6 = N3.frac (533759713362506772581116980419069842964030117533145260678820859472952369716452839085241172220404152171017223205467936595727572369373921) (422654424423399339674696186230424050916817817664508035704278114943341591056361025356511745519497596533007473713912485928570894207091684172069601) := rfl
  have hBridge2 : q11EdgeS004G014082P03LogP5 = N3.frac (18740801448062210044765000779889029723489884940549164063583291966717310353825174504551985324486660480186463445649) (487889175742215509251803197404852120791027048764566300061512477254470026931263621180182677280009103667863064027033658001) := rfl
  have hBridge3 : q11EdgeS004G014082P03LogY = N3.frac (-168763613577) (930748014199) := rfl
  have hInt4 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-168763613577 : Int) * (-168763613577 : Int) * (866291865935381905611601 : Int) = (28481157267566978734929 : Int) * 930748014199 * 930748014199 := rfl
  have hBridge8 : (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) = N3.frac (28481157267566978734929) (866291865935381905611601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P03LogY ^ 2) = (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) := pow_two q11EdgeS004G014082P03LogY
  have hBridge10 : (q11EdgeS004G014082P03LogY ^ 2) = N3.frac (28481157267566978734929) (866291865935381905611601) := hBridge9.trans hBridge8
  have hInt11 : (487889175742215509251803197404852120791027048764566300061512477254470026931263621180182677280009103667863064027033658001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (422654424423399339674696186230424050916817817664508035704278114943341591056361025356511745519497596533007473713912485928570894207091684172069601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18740801448062210044765000779889029723489884940549164063583291966717310353825174504551985324486660480186463445649 : Int) * (28481157267566978734929 : Int) * (422654424423399339674696186230424050916817817664508035704278114943341591056361025356511745519497596533007473713912485928570894207091684172069601 : Int) = (533759713362506772581116980419069842964030117533145260678820859472952369716452839085241172220404152171017223205467936595727572369373921 : Int) * 487889175742215509251803197404852120791027048764566300061512477254470026931263621180182677280009103667863064027033658001 * 866291865935381905611601 := rfl
  have hBridge15 : (q11EdgeS004G014082P03LogP5 * (q11EdgeS004G014082P03LogY ^ 2)) = N3.frac (533759713362506772581116980419069842964030117533145260678820859472952369716452839085241172220404152171017223205467936595727572369373921) (422654424423399339674696186230424050916817817664508035704278114943341591056361025356511745519497596533007473713912485928570894207091684172069601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (422654424423399339674696186230424050916817817664508035704278114943341591056361025356511745519497596533007473713912485928570894207091684172069601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (422654424423399339674696186230424050916817817664508035704278114943341591056361025356511745519497596533007473713912485928570894207091684172069601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (533759713362506772581116980419069842964030117533145260678820859472952369716452839085241172220404152171017223205467936595727572369373921 : Int) * 422654424423399339674696186230424050916817817664508035704278114943341591056361025356511745519497596533007473713912485928570894207091684172069601 = (533759713362506772581116980419069842964030117533145260678820859472952369716452839085241172220404152171017223205467936595727572369373921 : Int) * 422654424423399339674696186230424050916817817664508035704278114943341591056361025356511745519497596533007473713912485928570894207091684172069601 := rfl
  have hBridge19 : (q11EdgeS004G014082P03LogP5 * (q11EdgeS004G014082P03LogY ^ 2)) = q11EdgeS004G014082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P03LogY ^ 2) 5 q11EdgeS004G014082P03LogP5 q11EdgeS004G014082P03LogP6 q11EdgeS004G014082P03LogP5_exact hBridge19
def q11EdgeS004G014082P03LogPositive : QI := ⟨((1121061021131 : Rat) / 1099511627776), ((1121061022175 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G014082P03LogPositive_exact : logPos q11EdgeS004G014082P03LogArgument q11EdgeS004G014082P03LogK = q11EdgeS004G014082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G014082P03LogArgument q11EdgeS004G014082P03LogK q11EdgeS004G014082P03LogDown q11EdgeS004G014082P03LogUp q11EdgeS004G014082P03LogY q11EdgeS004G014082P03LogH0 q11EdgeS004G014082P03LogP6 q11EdgeS004G014082P03LogPositive
    q11EdgeS004G014082P03LogDown_exact q11EdgeS004G014082P03LogUp_exact q11EdgeS004G014082P03LogY_exact q11EdgeS004G014082P03LogH0_exact q11EdgeS004G014082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P03LogDown = N3.frac (380992200311) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G014082P03LogUp = N3.frac (761984400623) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082P03LogY = N3.frac (-168763613577) (930748014199) := rfl
  have hBridge7 : q11EdgeS004G014082P03LogH0 = N3.frac (189937433171201925678442113661858840590492489277160993232147076282021150106257788920131359620643673019676496447753042509772) (187837332660752971061944231000868066504545413774358025523682303742970960368536494154370330752803504912127279650407958330385) := rfl
  have hBridge8 : q11EdgeS004G014082P03LogP6 = N3.frac (533759713362506772581116980419069842964030117533145260678820859472952369716452839085241172220404152171017223205467936595727572369373921) (422654424423399339674696186230424050916817817664508035704278114943341591056361025356511745519497596533007473713912485928570894207091684172069601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (380992200311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380992200310 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G014082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (930748014199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 930748014198 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-168763613577 : Int) * 1 < (0 : Int) * 930748014199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168763613576 rfl
  have hBridge16 : q11EdgeS004G014082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G014082P03LogY) = N3.frac (168763613577) (930748014199) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-168763613577) (930748014199))
  have hInt18 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (187837332660752971061944231000868066504545413774358025523682303742970960368536494154370330752803504912127279650407958330385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174829224366432792759993905224142087144298311077696513722225861254927766267539271134041557105414682949009607527353150156231778313136615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-168763613577 : Int) * (189937433171201925678442113661858840590492489277160993232147076282021150106257788920131359620643673019676496447753042509772 : Int) * (174829224366432792759993905224142087144298311077696513722225861254927766267539271134041557105414682949009607527353150156231778313136615 : Int) = (-32054527575511983469834878429393057816935116960491613913447581435689359249073601978863480891097930145502624964057807636045216054374444 : Int) * 930748014199 * 187837332660752971061944231000868066504545413774358025523682303742970960368536494154370330752803504912127279650407958330385 := rfl
  have hBridge22 : (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogH0) = N3.frac (-32054527575511983469834878429393057816935116960491613913447581435689359249073601978863480891097930145502624964057807636045216054374444) (174829224366432792759993905224142087144298311077696513722225861254927766267539271134041557105414682949009607527353150156231778313136615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (174829224366432792759993905224142087144298311077696513722225861254927766267539271134041557105414682949009607527353150156231778313136615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174829224366432792759993905224142087144298311077696513722225861254927766267539271134041557105414682949009607527353150156231778313136615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-32054527575511983469834878429393057816935116960491613913447581435689359249073601978863480891097930145502624964057807636045216054374444 : Int) * (174829224366432792759993905224142087144298311077696513722225861254927766267539271134041557105414682949009607527353150156231778313136615 : Int) = (-64109055151023966939669756858786115633870233920983227826895162871378718498147203957726961782195860291005249928115615272090432108748888 : Int) * 1 * 174829224366432792759993905224142087144298311077696513722225861254927766267539271134041557105414682949009607527353150156231778313136615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogH0)) = N3.frac (-64109055151023966939669756858786115633870233920983227826895162871378718498147203957726961782195860291005249928115615272090432108748888) (174829224366432792759993905224142087144298311077696513722225861254927766267539271134041557105414682949009607527353150156231778313136615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (422654424423399339674696186230424050916817817664508035704278114943341591056361025356511745519497596533007473713912485928570894207091684172069601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (393384766224500260991391349982605872828517449123501718234035045892330253273033163037792793155891623609250013316449737716888890341240297706280260550764264599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168763613577 : Int) * (533759713362506772581116980419069842964030117533145260678820859472952369716452839085241172220404152171017223205467936595727572369373921 : Int) * (393384766224500260991391349982605872828517449123501718234035045892330253273033163037792793155891623609250013316449737716888890341240297706280260550764264599 : Int) = (90079218008880376287925044970476978499755651065953619262609456236100353606153883994526203352454793411755856276059148125104904892509322713065325417 : Int) * 930748014199 * 422654424423399339674696186230424050916817817664508035704278114943341591056361025356511745519497596533007473713912485928570894207091684172069601 := rfl
  have hBridge32 : ((-q11EdgeS004G014082P03LogY) * q11EdgeS004G014082P03LogP6) = N3.frac (90079218008880376287925044970476978499755651065953619262609456236100353606153883994526203352454793411755856276059148125104904892509322713065325417) (393384766224500260991391349982605872828517449123501718234035045892330253273033163037792793155891623609250013316449737716888890341240297706280260550764264599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (930748014199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-168763613577 : Int) * (-168763613577 : Int) * (866291865935381905611601 : Int) = (28481157267566978734929 : Int) * 930748014199 * 930748014199 := rfl
  have hBridge37 : (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) = N3.frac (28481157267566978734929) (866291865935381905611601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G014082P03LogY ^ 2) = (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogY) := pow_two q11EdgeS004G014082P03LogY
  have hBridge39 : (q11EdgeS004G014082P03LogY ^ 2) = N3.frac (28481157267566978734929) (866291865935381905611601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 866291865935381905611601 - (28481157267566978734929 : Int) * 1) * (866291865935381905611601 : Int) = (837810708667814926876672 : Int) * 1 * 866291865935381905611601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G014082P03LogY ^ 2)) = N3.frac (837810708667814926876672) (866291865935381905611601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (393384766224500260991391349982605872828517449123501718234035045892330253273033163037792793155891623609250013316449737716888890341240297706280260550764264599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (866291865935381905611601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (380451419122819416163226924613717962584839232175645140067514105674995861071695163038954257464103876877935137207579963254195829605970356988761503718050889728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (837810708667814926876672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (90079218008880376287925044970476978499755651065953619262609456236100353606153883994526203352454793411755856276059148125104904892509322713065325417 : Int) * 866291865935381905611601 * (380451419122819416163226924613717962584839232175645140067514105674995861071695163038954257464103876877935137207579963254195829605970356988761503718050889728 : Int) = (90079218008880376287925044970476978499755651065953619262609456236100353606153883994526203352454793411755856276059148125104904892509322713065325417 : Int) * 393384766224500260991391349982605872828517449123501718234035045892330253273033163037792793155891623609250013316449737716888890341240297706280260550764264599 * (837810708667814926876672 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G014082P03LogY) * q11EdgeS004G014082P03LogP6) / ((1 : Rat) - (q11EdgeS004G014082P03LogY ^ 2))) = N3.frac (90079218008880376287925044970476978499755651065953619262609456236100353606153883994526203352454793411755856276059148125104904892509322713065325417) (380451419122819416163226924613717962584839232175645140067514105674995861071695163038954257464103876877935137207579963254195829605970356988761503718050889728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (380451419122819416163226924613717962584839232175645140067514105674995861071695163038954257464103876877935137207579963254195829605970356988761503718050889728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (190225709561409708081613462306858981292419616087822570033757052837497930535847581519477128732051938438967568603789981627097914802985178494380751859025444864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (90079218008880376287925044970476978499755651065953619262609456236100353606153883994526203352454793411755856276059148125104904892509322713065325417 : Int) * (190225709561409708081613462306858981292419616087822570033757052837497930535847581519477128732051938438967568603789981627097914802985178494380751859025444864 : Int) = (90079218008880376287925044970476978499755651065953619262609456236100353606153883994526203352454793411755856276059148125104904892509322713065325417 : Int) * 1 * 380451419122819416163226924613717962584839232175645140067514105674995861071695163038954257464103876877935137207579963254195829605970356988761503718050889728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G014082P03LogY) * q11EdgeS004G014082P03LogP6) / ((1 : Rat) - (q11EdgeS004G014082P03LogY ^ 2)))) = N3.frac (90079218008880376287925044970476978499755651065953619262609456236100353606153883994526203352454793411755856276059148125104904892509322713065325417) (190225709561409708081613462306858981292419616087822570033757052837497930535847581519477128732051938438967568603789981627097914802985178494380751859025444864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G014082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G014082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G014082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G014082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((761984400623 : Int) * 549755813888 - (380992200311 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G014082P03LogUp - q11EdgeS004G014082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (761984400622 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (380992200311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (761984400622 : Int) = (1 : Int) * 1099511627776 * (380992200311 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G014082P03LogUp - q11EdgeS004G014082P03LogDown) / q11EdgeS004G014082P03LogDown) = N3.frac (1) (761984400622) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (174829224366432792759993905224142087144298311077696513722225861254927766267539271134041557105414682949009607527353150156231778313136615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (190225709561409708081613462306858981292419616087822570033757052837497930535847581519477128732051938438967568603789981627097914802985178494380751859025444864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (73236898181142737611421182988140707797581552193811689462996465342436703256301318884998694561839996299002513912459142926432697199149293720336589465724796272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-64109055151023966939669756858786115633870233920983227826895162871378718498147203957726961782195860291005249928115615272090432108748888 : Int) * 190225709561409708081613462306858981292419616087822570033757052837497930535847581519477128732051938438967568603789981627097914802985178494380751859025444864 - (90079218008880376287925044970476978499755651065953619262609456236100353606153883994526203352454793411755856276059148125104904892509322713065325417 : Int) * 174829224366432792759993905224142087144298311077696513722225861254927766267539271134041557105414682949009607527353150156231778313136615) * (73236898181142737611421182988140707797581552193811689462996465342436703256301318884998694561839996299002513912459142926432697199149293720336589465724796272640 : Int) = (-26855626498732209255672402462575112236536185126521330203540507264844870345515120274687224324279837892638376499154360374461715509372065036275554189501846855913 : Int) * 174829224366432792759993905224142087144298311077696513722225861254927766267539271134041557105414682949009607527353150156231778313136615 * 190225709561409708081613462306858981292419616087822570033757052837497930535847581519477128732051938438967568603789981627097914802985178494380751859025444864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P03LogY) * q11EdgeS004G014082P03LogP6) / ((1 : Rat) - (q11EdgeS004G014082P03LogY ^ 2))))) = N3.frac (-26855626498732209255672402462575112236536185126521330203540507264844870345515120274687224324279837892638376499154360374461715509372065036275554189501846855913) (73236898181142737611421182988140707797581552193811689462996465342436703256301318884998694561839996299002513912459142926432697199149293720336589465724796272640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G014082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (73236898181142737611421182988140707797581552193811689462996465342436703256301318884998694561839996299002513912459142926432697199149293720336589465724796272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6984414880861543427602880762876578120954661578541916796016356024020834279661304367542142349418639783764125243421472828524846763529710170777949282238464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-26855626498732209255672402462575112236536185126521330203540507264844870345515120274687224324279837892638376499154360374461715509372065036275554189501846855913 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 73236898181142737611421182988140707797581552193811689462996465342436703256301318884998694561839996299002513912459142926432697199149293720336589465724796272640) * (6984414880861543427602880762876578120954661578541916796016356024020834279661304367542142349418639783764125243421472828524846763529710170777949282238464000000000000000000000 : Int) = (7121302840776209018284153418669858313795508657293874311065002876023173213194380367977338931107824242709238634156368083689822350694691147672416512612307056097068962145365351 : Int) * 73236898181142737611421182988140707797581552193811689462996465342436703256301318884998694561839996299002513912459142926432697199149293720336589465724796272640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P03LogY) * q11EdgeS004G014082P03LogP6) / ((1 : Rat) - (q11EdgeS004G014082P03LogY ^ 2))))) + ((q11EdgeS004G014082P03LogK : Rat) * L2.lo)) = N3.frac (7121302840776209018284153418669858313795508657293874311065002876023173213194380367977338931107824242709238634156368083689822350694691147672416512612307056097068962145365351) (6984414880861543427602880762876578120954661578541916796016356024020834279661304367542142349418639783764125243421472828524846763529710170777949282238464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (174829224366432792759993905224142087144298311077696513722225861254927766267539271134041557105414682949009607527353150156231778313136615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (190225709561409708081613462306858981292419616087822570033757052837497930535847581519477128732051938438967568603789981627097914802985178494380751859025444864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (73236898181142737611421182988140707797581552193811689462996465342436703256301318884998694561839996299002513912459142926432697199149293720336589465724796272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-64109055151023966939669756858786115633870233920983227826895162871378718498147203957726961782195860291005249928115615272090432108748888 : Int) * 190225709561409708081613462306858981292419616087822570033757052837497930535847581519477128732051938438967568603789981627097914802985178494380751859025444864 + (90079218008880376287925044970476978499755651065953619262609456236100353606153883994526203352454793411755856276059148125104904892509322713065325417 : Int) * 174829224366432792759993905224142087144298311077696513722225861254927766267539271134041557105414682949009607527353150156231778313136615) * (73236898181142737611421182988140707797581552193811689462996465342436703256301318884998694561839996299002513912459142926432697199149293720336589465724796272640 : Int) = (-26855626429371211388834512720872827609268911681709478882756220432635589043717847997948733648494661311248185572102351041896171453041288269043375700441546284823 : Int) * 174829224366432792759993905224142087144298311077696513722225861254927766267539271134041557105414682949009607527353150156231778313136615 * 190225709561409708081613462306858981292419616087822570033757052837497930535847581519477128732051938438967568603789981627097914802985178494380751859025444864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P03LogY) * q11EdgeS004G014082P03LogP6) / ((1 : Rat) - (q11EdgeS004G014082P03LogY ^ 2))))) = N3.frac (-26855626429371211388834512720872827609268911681709478882756220432635589043717847997948733648494661311248185572102351041896171453041288269043375700441546284823) (73236898181142737611421182988140707797581552193811689462996465342436703256301318884998694561839996299002513912459142926432697199149293720336589465724796272640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (73236898181142737611421182988140707797581552193811689462996465342436703256301318884998694561839996299002513912459142926432697199149293720336589465724796272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (761984400622 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (73236898181142737611421182988140707797581552193811689462996465342436703256301318884998694561839996299002513912459142926432697199149293720336589465724796272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-26855626429371211388834512720872827609268911681709478882756220432635589043717847997948733648494661311248185572102351041896171453041288269043375700441546284823 : Int) * 761984400622 + (1 : Int) * 73236898181142737611421182988140707797581552193811689462996465342436703256301318884998694561839996299002513912459142926432697199149293720336589465724796272640) * (73236898181142737611421182988140707797581552193811689462996465342436703256301318884998694561839996299002513912459142926432697199149293720336589465724796272640 : Int) = (-26855626429275098006301536699741804326056493913524910143051037579329966605008683418753672764537363990278883493665972789106439970754748393401667692940087975703 : Int) * 73236898181142737611421182988140707797581552193811689462996465342436703256301318884998694561839996299002513912459142926432697199149293720336589465724796272640 * 761984400622 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P03LogY) * q11EdgeS004G014082P03LogP6) / ((1 : Rat) - (q11EdgeS004G014082P03LogY ^ 2))))) + ((q11EdgeS004G014082P03LogUp - q11EdgeS004G014082P03LogDown) / q11EdgeS004G014082P03LogDown)) = N3.frac (-26855626429275098006301536699741804326056493913524910143051037579329966605008683418753672764537363990278883493665972789106439970754748393401667692940087975703) (73236898181142737611421182988140707797581552193811689462996465342436703256301318884998694561839996299002513912459142926432697199149293720336589465724796272640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G014082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (73236898181142737611421182988140707797581552193811689462996465342436703256301318884998694561839996299002513912459142926432697199149293720336589465724796272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6984414880861543427602880762876578120954661578541916796016356024020834279661304367542142349418639783764125243421472828524846763529710170777949282238464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-26855626429275098006301536699741804326056493913524910143051037579329966605008683418753672764537363990278883493665972789106439970754748393401667692940087975703 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 73236898181142737611421182988140707797581552193811689462996465342436703256301318884998694561839996299002513912459142926432697199149293720336589465724796272640) * (6984414880861543427602880762876578120954661578541916796016356024020834279661304367542142349418639783764125243421472828524846763529710170777949282238464000000000000000000000 : Int) = (7121302847400155327327783976607060136620228427627422043998489126891257846013787810701416629458261077056914948950151994245974748464832265600611692643135290545566083854373529 : Int) * 73236898181142737611421182988140707797581552193811689462996465342436703256301318884998694561839996299002513912459142926432697199149293720336589465724796272640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P03LogY) * q11EdgeS004G014082P03LogP6) / ((1 : Rat) - (q11EdgeS004G014082P03LogY ^ 2))))) + ((q11EdgeS004G014082P03LogUp - q11EdgeS004G014082P03LogDown) / q11EdgeS004G014082P03LogDown)) + ((q11EdgeS004G014082P03LogK : Rat) * L2.hi)) = N3.frac (7121302847400155327327783976607060136620228427627422043998489126891257846013787810701416629458261077056914948950151994245974748464832265600611692643135290545566083854373529) (6984414880861543427602880762876578120954661578541916796016356024020834279661304367542142349418639783764125243421472828524846763529710170777949282238464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6984414880861543427602880762876578120954661578541916796016356024020834279661304367542142349418639783764125243421472828524846763529710170777949282238464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1121061021131 : Int) * 6984414880861543427602880762876578120954661578541916796016356024020834279661304367542142349418639783764125243421472828524846763529710170777949282238464000000000000000000000 ≤ (7121302840776209018284153418669858313795508657293874311065002876023173213194380367977338931107824242709238634156368083689822350694691147672416512612307056097068962145365351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6508941050833192280158198148060182784354277524495963095921059160522739986277557908600035879278190679844954855974791968669214270072054393437991975036056030977582212239589376 rfl
  have hInt115 : (7121302840776209018284153418669858313795508657293874311065002876023173213194380367977338931107824242709238634156368083689822350694691147672416512612307056097068962145365351 : Int) * 1099511627776 < ((1121061021131 : Int)+1) * 6984414880861543427602880762876578120954661578541916796016356024020834279661304367542142349418639783764125243421472828524846763529710170777949282238464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 475473830028351147444682614816395336600384054045953700095296863498094293383746458942106470140449103919170387446680859855632493457655777339957307202407969022417787760410623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P03LogY) * q11EdgeS004G014082P03LogP6) / ((1 : Rat) - (q11EdgeS004G014082P03LogY ^ 2))))) + ((q11EdgeS004G014082P03LogK : Rat) * L2.lo))) = N3.frac (1121061021131) 1099511627776 := root129_rdn_cert (1121061021131 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6984414880861543427602880762876578120954661578541916796016356024020834279661304367542142349418639783764125243421472828524846763529710170777949282238464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1121061022175 : Int)-1) * 6984414880861543427602880762876578120954661578541916796016356024020834279661304367542142349418639783764125243421472828524846763529710170777949282238464000000000000000000000 < (7121302847400155327327783976607060136620228427627422043998489126891257846013787810701416629458261077056914948950151994245974748464832265600611692643135290545566083854373529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4870208869632781852661415468431187639130193403968736081344953785390535892857260303733879249918948215936663229372544141027333171042605353570212520245331958099951007515541503 rfl
  have hInt119 : (7121302847400155327327783976607060136620228427627422043998489126891257846013787810701416629458261077056914948950151994245974748464832265600611692643135290545566083854373529 : Int) * 1099511627776 ≤ (1121061022175 : Int) * 6984414880861543427602880762876578120954661578541916796016356024020834279661304367542142349418639783764125243421472828524846763529710170777949282238464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2114206011228761574941465294445390481824468174573180714671402238630298386804044063808263099499691567827462014048928687497513592487104817207736761993132041900048992484458496 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P03LogY) * q11EdgeS004G014082P03LogP6) / ((1 : Rat) - (q11EdgeS004G014082P03LogY ^ 2))))) + ((q11EdgeS004G014082P03LogUp - q11EdgeS004G014082P03LogDown) / q11EdgeS004G014082P03LogDown)) + ((q11EdgeS004G014082P03LogK : Rat) * L2.hi))) = N3.frac (1121061022175) 1099511627776 := root129_rup_cert (1121061022175 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G014082P03LogPositive.lo = N3.frac (1121061021131) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G014082P03LogPositive.hi = N3.frac (1121061022175) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1121061021131 : Int) * 1099511627776 = (1121061021131 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P03LogY) * q11EdgeS004G014082P03LogP6) / ((1 : Rat) - (q11EdgeS004G014082P03LogY ^ 2))))) + ((q11EdgeS004G014082P03LogK : Rat) * L2.lo))) = q11EdgeS004G014082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1121061022175 : Int) * 1099511627776 = (1121061022175 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G014082P03LogY * q11EdgeS004G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P03LogY) * q11EdgeS004G014082P03LogP6) / ((1 : Rat) - (q11EdgeS004G014082P03LogY ^ 2))))) + ((q11EdgeS004G014082P03LogUp - q11EdgeS004G014082P03LogDown) / q11EdgeS004G014082P03LogDown)) + ((q11EdgeS004G014082P03LogK : Rat) * L2.hi))) = q11EdgeS004G014082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G014082P03LogValue : QI := ⟨((1121061021131 : Rat) / 1099511627776), ((1121061022175 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G014082P03LogValue_exact : logI q11EdgeS004G014082P03LogArgument = q11EdgeS004G014082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G014082P03LogArgument q11EdgeS004G014082P03LogK q11EdgeS004G014082P03LogPositive q11EdgeS004G014082P03LogValue q11EdgeS004G014082P03LogK_exact q11EdgeS004G014082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P03LogArgument = N3.frac (5440334589023961677815688794766241805863441) (1962543831192210124509887199731674501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1962543831192210124509887199731674501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1962543831192210124509887199731674501562499 rfl
  have hInt7 : (0 : Int) * 1962543831192210124509887199731674501562500 < (5440334589023961677815688794766241805863441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5440334589023961677815688794766241805863440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G014082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082P03LogPositive.lo = N3.frac (1121061021131) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G014082P03LogPositive.hi = N3.frac (1121061022175) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G014082P03LogValue.lo = N3.frac (1121061021131) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G014082P03LogValue.hi = N3.frac (1121061022175) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1121061021131 : Int) * 1099511627776 = (1121061021131 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G014082P03LogPositive.lo = q11EdgeS004G014082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1121061022175 : Int) * 1099511627776 = (1121061022175 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G014082P03LogPositive.hi = q11EdgeS004G014082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G014082P03AtanMagnitude : Rat := ((703255316843949574493 : Rat) / 331532170887500000000)
def q11EdgeS004G014082P03AtanReduced : Rat := ((331532170887500000000 : Rat) / 703255316843949574493)
def q11EdgeS004G014082P03AtanRatio : Rat := ((-40190975068949574493 : Rat) / 1738042804575399148986)
def q11EdgeS004G014082P03AtanDown : Rat := ((-12712703135 : Rat) / 549755813888)
def q11EdgeS004G014082P03AtanUp : Rat := ((-25425406269 : Rat) / 1099511627776)
def q11EdgeS004G014082P03AtanIndex : Nat := 2
theorem q11EdgeS004G014082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G014082P03AtanArgument = q11EdgeS004G014082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G014082P03AtanArgument = N3.frac (703255316843949574493) (331532170887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (331532170887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331532170887499999999 rfl
  have hInt5 : (0 : Int) * 331532170887500000000 ≤ (703255316843949574493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 703255316843949574493 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G014082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G014082P03AtanMagnitude = N3.frac (703255316843949574493) (331532170887500000000) := rfl
  have hInt8 : (331532170887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (331532170887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (703255316843949574493 : Int) * 331532170887500000000 = (703255316843949574493 : Int) * 331532170887500000000 := rfl
  have hBridge11 : q11EdgeS004G014082P03AtanArgument = q11EdgeS004G014082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G014082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G014082P03AtanMagnitude = q11EdgeS004G014082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G014082P03AtanMagnitude = N3.frac (703255316843949574493) (331532170887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (331532170887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331532170887499999999 rfl
  have hInt5 : (1 : Int) * 331532170887500000000 < (703255316843949574493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371723145956449574492 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G014082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (331532170887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (703255316843949574493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (703255316843949574493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 331532170887500000000 * (703255316843949574493 : Int) = (331532170887500000000 : Int) * 1 * (703255316843949574493 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G014082P03AtanMagnitude) = N3.frac (331532170887500000000) (703255316843949574493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G014082P03AtanReduced = N3.frac (331532170887500000000) (703255316843949574493) := rfl
  have hInt14 : (703255316843949574493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (703255316843949574493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (331532170887500000000 : Int) * 703255316843949574493 = (331532170887500000000 : Int) * 703255316843949574493 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G014082P03AtanMagnitude) = q11EdgeS004G014082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G014082P03AtanIndex_exact : atIdx q11EdgeS004G014082P03AtanReduced = q11EdgeS004G014082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G014082P03AtanReduced = N3.frac (331532170887500000000) (703255316843949574493) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (703255316843949574493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703255316843949574492 rfl
  have hInt12 : (1 : Int) * 703255316843949574493 ≤ (331532170887500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1949002050256050425507 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (703255316843949574493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703255316843949574492 rfl
  have hInt24 : (3 : Int) * 703255316843949574493 ≤ (331532170887500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 542491416568151276521 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (703255316843949574493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703255316843949574492 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (331532170887500000000 : Int) * 8 < (5 : Int) * 703255316843949574493 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864019217119747872464 rfl
  have hBridge37 : q11EdgeS004G014082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G014082P03AtanIndex]
theorem q11EdgeS004G014082P03AtanRatio_exact : (q11EdgeS004G014082P03AtanReduced - (q11EdgeS004G014082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G014082P03AtanReduced * ((q11EdgeS004G014082P03AtanIndex : Rat) / 4)) = q11EdgeS004G014082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G014082P03AtanReduced = N3.frac (331532170887500000000) (703255316843949574493) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G014082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G014082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G014082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G014082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (703255316843949574493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1406510633687899148986 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((331532170887500000000 : Int) * 2 - (1 : Int) * 703255316843949574493) * (1406510633687899148986 : Int) = (-40190975068949574493 : Int) * 703255316843949574493 * 2 := rfl
  have hBridge16 : (q11EdgeS004G014082P03AtanReduced - ((q11EdgeS004G014082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-40190975068949574493) (1406510633687899148986) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (703255316843949574493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (703255316843949574493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (331532170887500000000 : Int) * (1 : Int) * (703255316843949574493 : Int) = (165766085443750000000 : Int) * 703255316843949574493 * 2 := rfl
  have hBridge22 : (q11EdgeS004G014082P03AtanReduced * ((q11EdgeS004G014082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (165766085443750000000) (703255316843949574493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (703255316843949574493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (703255316843949574493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 703255316843949574493 + (165766085443750000000 : Int) * 1) * (703255316843949574493 : Int) = (869021402287699574493 : Int) * 1 * 703255316843949574493 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G014082P03AtanReduced * ((q11EdgeS004G014082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (869021402287699574493) (703255316843949574493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1406510633687899148986 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (703255316843949574493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1738042804575399148986 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (869021402287699574493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-40190975068949574493 : Int) * 703255316843949574493 * (1738042804575399148986 : Int) = (-40190975068949574493 : Int) * 1406510633687899148986 * (869021402287699574493 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082P03AtanReduced - ((q11EdgeS004G014082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082P03AtanReduced * ((q11EdgeS004G014082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-40190975068949574493) (1738042804575399148986) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G014082P03AtanRatio = N3.frac (-40190975068949574493) (1738042804575399148986) := rfl
  have hInt35 : (1738042804575399148986 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1738042804575399148986 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-40190975068949574493 : Int) * 1738042804575399148986 = (-40190975068949574493 : Int) * 1738042804575399148986 := rfl
  have hBridge38 : ((q11EdgeS004G014082P03AtanReduced - ((q11EdgeS004G014082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082P03AtanReduced * ((q11EdgeS004G014082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G014082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G014082P03AtanDown_exact : rdn q11EdgeS004G014082P03AtanRatio = q11EdgeS004G014082P03AtanDown := by
  have hBridge1 : q11EdgeS004G014082P03AtanRatio = N3.frac (-40190975068949574493) (1738042804575399148986) := rfl
  have hInt2 : 0 < (1738042804575399148986 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-25425406270 : Int) * 1738042804575399148986 ≤ (-40190975068949574493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1014357725120308624652 rfl
  have hInt4 : (-40190975068949574493 : Int) * 1099511627776 < ((-25425406270 : Int)+1) * 1738042804575399148986 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 723685079455090524333 rfl
  have hBridge5 : (rdn q11EdgeS004G014082P03AtanRatio) = N3.frac (-25425406270) 1099511627776 := root129_rdn_cert (-25425406270 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082P03AtanDown = N3.frac (-12712703135) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-25425406270 : Int) * 549755813888 = (-12712703135 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G014082P03AtanRatio) = q11EdgeS004G014082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G014082P03AtanUp_exact : rup q11EdgeS004G014082P03AtanRatio = q11EdgeS004G014082P03AtanUp := by
  have hBridge1 : q11EdgeS004G014082P03AtanRatio = N3.frac (-40190975068949574493) (1738042804575399148986) := rfl
  have hInt2 : 0 < (1738042804575399148986 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-25425406269 : Int)-1) * 1738042804575399148986 < (-40190975068949574493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014357725120308624651 rfl
  have hInt4 : (-40190975068949574493 : Int) * 1099511627776 ≤ (-25425406269 : Int) * 1738042804575399148986 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 723685079455090524334 rfl
  have hBridge5 : (rup q11EdgeS004G014082P03AtanRatio) = N3.frac (-25425406269) 1099511627776 := root129_rup_cert (-25425406269 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082P03AtanUp = N3.frac (-25425406269) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-25425406269 : Int) * 1099511627776 = (-25425406269 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G014082P03AtanRatio) = q11EdgeS004G014082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G014082P03AtanH0 : Rat := ((158840580641122510267358373695613002367321667984098432358139361692043851101372775409006880606905224941706092447480036387 : Rat) / (63 * 2 ^ 390))
def q11EdgeS004G014082P03AtanH1 : Rat := ((175161491304383217397996057103380034027938684256157973547144709381891498040424556531229824310301 : Rat) / (63 * 2 ^ 312))
def q11EdgeS004G014082P03AtanH2 : Rat := ((1738576050362090350500595556835745309555364372251446174874249677325969967 : Rat) / (315 * 2 ^ 234))
def q11EdgeS004G014082P03AtanH3 : Rat := ((821752909241422952815529735708471720328038382749 : Rat) / (63 * 2 ^ 156))
def q11EdgeS004G014082P03AtanH4 : Rat := ((302099226231931134635269 : Rat) / (9 * 2 ^ 78))
def q11EdgeS004G014082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082P03AtanP1 : Rat := ((161612820998638828225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G014082P03AtanP2 : Rat := ((26118703911138075379155198238601056650625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G014082P03AtanP3 : Rat := ((4221117419907205639972492927820619379701404189326993213890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G014082P03AtanP4 : Rat := ((682186693997699395812126433031388310771077529335685905434341632294760543312890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G014082P03AtanP5 : Rat := ((110250116064703393594043108518356226746764771267963935927914711318158409978701883038761953287587890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G014082P03AtanP6 : Rat := ((17817832272644064620828887230153752800011858742792202332359265672225223221879010963264484263945589287586770030449462890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G014082P03AtanH6_exact : hsum (-q11EdgeS004G014082P03AtanDown ^ 2) 6 0 = q11EdgeS004G014082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G014082P03AtanDown = N3.frac (-12712703135) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12712703135 : Int) * (-12712703135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161612820998638828225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P03AtanDown ^ 2) = (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) := pow_two q11EdgeS004G014082P03AtanDown
  have hBridge8 : (q11EdgeS004G014082P03AtanDown ^ 2) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P03AtanDown ^ 2)) = N3.frac (-161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G014082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G014082P03AtanH5_exact : hsum (-q11EdgeS004G014082P03AtanDown ^ 2) 5 1 = q11EdgeS004G014082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G014082P03AtanDown = N3.frac (-12712703135) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12712703135 : Int) * (-12712703135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161612820998638828225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P03AtanDown ^ 2) = (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) := pow_two q11EdgeS004G014082P03AtanDown
  have hBridge8 : (q11EdgeS004G014082P03AtanDown ^ 2) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P03AtanDown ^ 2)) = N3.frac (-161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-161612820998638828225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P03AtanDown ^ 2)) * q11EdgeS004G014082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082P03AtanDown ^ 2)) * q11EdgeS004G014082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082P03AtanDown ^ 2)) * q11EdgeS004G014082P03AtanH6)) = q11EdgeS004G014082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P03AtanDown ^ 2) 5 0 q11EdgeS004G014082P03AtanH6 q11EdgeS004G014082P03AtanH5 q11EdgeS004G014082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1b2272c01a351ba8 : q11EdgeS004G014082P03AtanH4 = N3.frac (302099226231931134635269) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G014082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P03AtanH4_exact : hsum (-q11EdgeS004G014082P03AtanDown ^ 2) 4 2 = q11EdgeS004G014082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G014082P03AtanDown = N3.frac (-12712703135) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12712703135 : Int) * (-12712703135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161612820998638828225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P03AtanDown ^ 2) = (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) := pow_two q11EdgeS004G014082P03AtanDown
  have hBridge8 : (q11EdgeS004G014082P03AtanDown ^ 2) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P03AtanDown ^ 2)) = N3.frac (-161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P03AtanH4 = N3.frac (302099226231931134635269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1b2272c01a351ba8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-161612820998638828225 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-14692074636239893475 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P03AtanDown ^ 2)) * q11EdgeS004G014082P03AtanH5) = N3.frac (-14692074636239893475) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-14692074636239893475 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302099226231931134635269 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082P03AtanDown ^ 2)) * q11EdgeS004G014082P03AtanH5)) = N3.frac (302099226231931134635269) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302099226231931134635269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302099226231931134635269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082P03AtanDown ^ 2)) * q11EdgeS004G014082P03AtanH5)) = q11EdgeS004G014082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P03AtanDown ^ 2) 4 1 q11EdgeS004G014082P03AtanH5 q11EdgeS004G014082P03AtanH4 q11EdgeS004G014082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9821e6f2ea31ae42 : q11EdgeS004G014082P03AtanH3 = N3.frac (821752909241422952815529735708471720328038382749) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G014082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P03AtanH3_exact : hsum (-q11EdgeS004G014082P03AtanDown ^ 2) 3 3 = q11EdgeS004G014082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G014082P03AtanDown = N3.frac (-12712703135) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12712703135 : Int) * (-12712703135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161612820998638828225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P03AtanDown ^ 2) = (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) := pow_two q11EdgeS004G014082P03AtanDown
  have hBridge8 : (q11EdgeS004G014082P03AtanDown ^ 2) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P03AtanDown ^ 2)) = N3.frac (-161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P03AtanH3 = N3.frac (821752909241422952815529735708471720328038382749) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9821e6f2ea31ae42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P03AtanH4 = N3.frac (302099226231931134635269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1b2272c01a351ba8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-161612820998638828225 : Int) * (302099226231931134635269 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-48823108172848382006140384919639746917667525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P03AtanDown ^ 2)) * q11EdgeS004G014082P03AtanH4) = N3.frac (-48823108172848382006140384919639746917667525) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-48823108172848382006140384919639746917667525 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821752909241422952815529735708471720328038382749 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082P03AtanDown ^ 2)) * q11EdgeS004G014082P03AtanH4)) = N3.frac (821752909241422952815529735708471720328038382749) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821752909241422952815529735708471720328038382749 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821752909241422952815529735708471720328038382749 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082P03AtanDown ^ 2)) * q11EdgeS004G014082P03AtanH4)) = q11EdgeS004G014082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P03AtanDown ^ 2) 3 2 q11EdgeS004G014082P03AtanH4 q11EdgeS004G014082P03AtanH3 q11EdgeS004G014082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d3dd8ef3b2a68abb : q11EdgeS004G014082P03AtanH2 = N3.frac (1738576050362090350500595556835745309555364372251446174874249677325969967) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G014082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P03AtanH2_exact : hsum (-q11EdgeS004G014082P03AtanDown ^ 2) 2 4 = q11EdgeS004G014082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G014082P03AtanDown = N3.frac (-12712703135) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12712703135 : Int) * (-12712703135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161612820998638828225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P03AtanDown ^ 2) = (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) := pow_two q11EdgeS004G014082P03AtanDown
  have hBridge8 : (q11EdgeS004G014082P03AtanDown ^ 2) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P03AtanDown ^ 2)) = N3.frac (-161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P03AtanH2 = N3.frac (1738576050362090350500595556835745309555364372251446174874249677325969967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d3dd8ef3b2a68abb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P03AtanH3 = N3.frac (821752909241422952815529735708471720328038382749) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9821e6f2ea31ae42
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-161612820998638828225 : Int) * (821752909241422952815529735708471720328038382749 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-132805805826344786592584091613020892463017747098247405341285414290525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P03AtanDown ^ 2)) * q11EdgeS004G014082P03AtanH3) = N3.frac (-132805805826344786592584091613020892463017747098247405341285414290525) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-132805805826344786592584091613020892463017747098247405341285414290525 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1738576050362090350500595556835745309555364372251446174874249677325969967 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082P03AtanDown ^ 2)) * q11EdgeS004G014082P03AtanH3)) = N3.frac (1738576050362090350500595556835745309555364372251446174874249677325969967) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1738576050362090350500595556835745309555364372251446174874249677325969967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1738576050362090350500595556835745309555364372251446174874249677325969967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082P03AtanDown ^ 2)) * q11EdgeS004G014082P03AtanH3)) = q11EdgeS004G014082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P03AtanDown ^ 2) 2 3 q11EdgeS004G014082P03AtanH3 q11EdgeS004G014082P03AtanH2 q11EdgeS004G014082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_552c3a6a4c5928a3 : q11EdgeS004G014082P03AtanH1 = N3.frac (175161491304383217397996057103380034027938684256157973547144709381891498040424556531229824310301) (((63 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G014082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P03AtanH1_exact : hsum (-q11EdgeS004G014082P03AtanDown ^ 2) 1 5 = q11EdgeS004G014082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G014082P03AtanDown = N3.frac (-12712703135) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12712703135 : Int) * (-12712703135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161612820998638828225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P03AtanDown ^ 2) = (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) := pow_two q11EdgeS004G014082P03AtanDown
  have hBridge8 : (q11EdgeS004G014082P03AtanDown ^ 2) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P03AtanDown ^ 2)) = N3.frac (-161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P03AtanH1 = N3.frac (175161491304383217397996057103380034027938684256157973547144709381891498040424556531229824310301) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_552c3a6a4c5928a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P03AtanH2 = N3.frac (1738576050362090350500595556835745309555364372251446174874249677325969967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d3dd8ef3b2a68abb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-161612820998638828225 : Int) * (1738576050362090350500595556835745309555364372251446174874249677325969967 : Int) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (-56195236003937798470567230841037873064421093411198987573547509774963840018613587841284383715 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P03AtanDown ^ 2)) * q11EdgeS004G014082P03AtanH2) = N3.frac (-56195236003937798470567230841037873064421093411198987573547509774963840018613587841284383715) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 312 : Nat) : Int) + (-56195236003937798470567230841037873064421093411198987573547509774963840018613587841284383715 : Int) * 3) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (175161491304383217397996057103380034027938684256157973547144709381891498040424556531229824310301 : Int) * 3 * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082P03AtanDown ^ 2)) * q11EdgeS004G014082P03AtanH2)) = N3.frac (175161491304383217397996057103380034027938684256157973547144709381891498040424556531229824310301) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (175161491304383217397996057103380034027938684256157973547144709381891498040424556531229824310301 : Int) * ((63 * 2 ^ 312 : Nat) : Int) = (175161491304383217397996057103380034027938684256157973547144709381891498040424556531229824310301 : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082P03AtanDown ^ 2)) * q11EdgeS004G014082P03AtanH2)) = q11EdgeS004G014082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P03AtanDown ^ 2) 1 4 q11EdgeS004G014082P03AtanH2 q11EdgeS004G014082P03AtanH1 q11EdgeS004G014082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_75c1e50f6290657c : q11EdgeS004G014082P03AtanH0 = N3.frac (158840580641122510267358373695613002367321667984098432358139361692043851101372775409006880606905224941706092447480036387) (((63 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G014082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P03AtanH0_exact : hsum (-q11EdgeS004G014082P03AtanDown ^ 2) 0 6 = q11EdgeS004G014082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G014082P03AtanDown = N3.frac (-12712703135) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12712703135 : Int) * (-12712703135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161612820998638828225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P03AtanDown ^ 2) = (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) := pow_two q11EdgeS004G014082P03AtanDown
  have hBridge8 : (q11EdgeS004G014082P03AtanDown ^ 2) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P03AtanDown ^ 2)) = N3.frac (-161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P03AtanH0 = N3.frac (158840580641122510267358373695613002367321667984098432358139361692043851101372775409006880606905224941706092447480036387) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_75c1e50f6290657c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P03AtanH1 = N3.frac (175161491304383217397996057103380034027938684256157973547144709381891498040424556531229824310301) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_552c3a6a4c5928a3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-161612820998638828225 : Int) * (175161491304383217397996057103380034027938684256157973547144709381891498040424556531229824310301 : Int) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (-28308342740029916550715988166048494759840754418248607028157313874899081303977776215440932790754922026231609437045725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P03AtanDown ^ 2)) * q11EdgeS004G014082P03AtanH1) = N3.frac (-28308342740029916550715988166048494759840754418248607028157313874899081303977776215440932790754922026231609437045725) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 390 : Nat) : Int) + (-28308342740029916550715988166048494759840754418248607028157313874899081303977776215440932790754922026231609437045725 : Int) * 1) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (158840580641122510267358373695613002367321667984098432358139361692043851101372775409006880606905224941706092447480036387 : Int) * 1 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082P03AtanDown ^ 2)) * q11EdgeS004G014082P03AtanH1)) = N3.frac (158840580641122510267358373695613002367321667984098432358139361692043851101372775409006880606905224941706092447480036387) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (158840580641122510267358373695613002367321667984098432358139361692043851101372775409006880606905224941706092447480036387 : Int) * ((63 * 2 ^ 390 : Nat) : Int) = (158840580641122510267358373695613002367321667984098432358139361692043851101372775409006880606905224941706092447480036387 : Int) * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082P03AtanDown ^ 2)) * q11EdgeS004G014082P03AtanH1)) = q11EdgeS004G014082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P03AtanDown ^ 2) 0 5 q11EdgeS004G014082P03AtanH1 q11EdgeS004G014082P03AtanH0 q11EdgeS004G014082P03AtanH1_exact hBridge33
theorem q11EdgeS004G014082P03AtanP0_exact : (q11EdgeS004G014082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G014082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G014082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8f79995359a24e3d : q11EdgeS004G014082P03AtanP1 = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G014082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P03AtanP1_exact : (q11EdgeS004G014082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G014082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G014082P03AtanP1 = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8f79995359a24e3d
  have hBridge2 : q11EdgeS004G014082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082P03AtanDown = N3.frac (-12712703135) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12712703135 : Int) * (-12712703135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161612820998638828225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P03AtanDown ^ 2) = (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) := pow_two q11EdgeS004G014082P03AtanDown
  have hBridge10 : (q11EdgeS004G014082P03AtanDown ^ 2) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (161612820998638828225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161612820998638828225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P03AtanP0 * (q11EdgeS004G014082P03AtanDown ^ 2)) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161612820998638828225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (161612820998638828225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P03AtanP0 * (q11EdgeS004G014082P03AtanDown ^ 2)) = q11EdgeS004G014082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P03AtanDown ^ 2) 0 q11EdgeS004G014082P03AtanP0 q11EdgeS004G014082P03AtanP1 q11EdgeS004G014082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_088c77f09cf9e6d3 : q11EdgeS004G014082P03AtanP2 = N3.frac (26118703911138075379155198238601056650625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G014082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P03AtanP2_exact : (q11EdgeS004G014082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G014082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G014082P03AtanP2 = N3.frac (26118703911138075379155198238601056650625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_088c77f09cf9e6d3
  have hBridge2 : q11EdgeS004G014082P03AtanP1 = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8f79995359a24e3d
  have hBridge3 : q11EdgeS004G014082P03AtanDown = N3.frac (-12712703135) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12712703135 : Int) * (-12712703135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161612820998638828225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P03AtanDown ^ 2) = (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) := pow_two q11EdgeS004G014082P03AtanDown
  have hBridge10 : (q11EdgeS004G014082P03AtanDown ^ 2) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161612820998638828225 : Int) * (161612820998638828225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (26118703911138075379155198238601056650625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P03AtanP1 * (q11EdgeS004G014082P03AtanDown ^ 2)) = N3.frac (26118703911138075379155198238601056650625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26118703911138075379155198238601056650625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (26118703911138075379155198238601056650625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P03AtanP1 * (q11EdgeS004G014082P03AtanDown ^ 2)) = q11EdgeS004G014082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P03AtanDown ^ 2) 1 q11EdgeS004G014082P03AtanP1 q11EdgeS004G014082P03AtanP2 q11EdgeS004G014082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d2084a67c7855558 : q11EdgeS004G014082P03AtanP3 = N3.frac (4221117419907205639972492927820619379701404189326993213890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G014082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P03AtanP3_exact : (q11EdgeS004G014082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G014082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G014082P03AtanP3 = N3.frac (4221117419907205639972492927820619379701404189326993213890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d2084a67c7855558
  have hBridge2 : q11EdgeS004G014082P03AtanP2 = N3.frac (26118703911138075379155198238601056650625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_088c77f09cf9e6d3
  have hBridge3 : q11EdgeS004G014082P03AtanDown = N3.frac (-12712703135) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12712703135 : Int) * (-12712703135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161612820998638828225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P03AtanDown ^ 2) = (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) := pow_two q11EdgeS004G014082P03AtanDown
  have hBridge10 : (q11EdgeS004G014082P03AtanDown ^ 2) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26118703911138075379155198238601056650625 : Int) * (161612820998638828225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4221117419907205639972492927820619379701404189326993213890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P03AtanP2 * (q11EdgeS004G014082P03AtanDown ^ 2)) = N3.frac (4221117419907205639972492927820619379701404189326993213890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4221117419907205639972492927820619379701404189326993213890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4221117419907205639972492927820619379701404189326993213890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P03AtanP2 * (q11EdgeS004G014082P03AtanDown ^ 2)) = q11EdgeS004G014082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P03AtanDown ^ 2) 2 q11EdgeS004G014082P03AtanP2 q11EdgeS004G014082P03AtanP3 q11EdgeS004G014082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ef27ff802de2cc0e : q11EdgeS004G014082P03AtanP4 = N3.frac (682186693997699395812126433031388310771077529335685905434341632294760543312890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G014082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P03AtanP4_exact : (q11EdgeS004G014082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G014082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G014082P03AtanP4 = N3.frac (682186693997699395812126433031388310771077529335685905434341632294760543312890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ef27ff802de2cc0e
  have hBridge2 : q11EdgeS004G014082P03AtanP3 = N3.frac (4221117419907205639972492927820619379701404189326993213890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d2084a67c7855558
  have hBridge3 : q11EdgeS004G014082P03AtanDown = N3.frac (-12712703135) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12712703135 : Int) * (-12712703135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161612820998638828225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P03AtanDown ^ 2) = (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) := pow_two q11EdgeS004G014082P03AtanDown
  have hBridge10 : (q11EdgeS004G014082P03AtanDown ^ 2) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4221117419907205639972492927820619379701404189326993213890625 : Int) * (161612820998638828225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (682186693997699395812126433031388310771077529335685905434341632294760543312890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P03AtanP3 * (q11EdgeS004G014082P03AtanDown ^ 2)) = N3.frac (682186693997699395812126433031388310771077529335685905434341632294760543312890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (682186693997699395812126433031388310771077529335685905434341632294760543312890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (682186693997699395812126433031388310771077529335685905434341632294760543312890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P03AtanP3 * (q11EdgeS004G014082P03AtanDown ^ 2)) = q11EdgeS004G014082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P03AtanDown ^ 2) 3 q11EdgeS004G014082P03AtanP3 q11EdgeS004G014082P03AtanP4 q11EdgeS004G014082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5c9457058ad72658 : q11EdgeS004G014082P03AtanP5 = N3.frac (110250116064703393594043108518356226746764771267963935927914711318158409978701883038761953287587890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G014082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P03AtanP5_exact : (q11EdgeS004G014082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G014082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G014082P03AtanP5 = N3.frac (110250116064703393594043108518356226746764771267963935927914711318158409978701883038761953287587890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5c9457058ad72658
  have hBridge2 : q11EdgeS004G014082P03AtanP4 = N3.frac (682186693997699395812126433031388310771077529335685905434341632294760543312890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ef27ff802de2cc0e
  have hBridge3 : q11EdgeS004G014082P03AtanDown = N3.frac (-12712703135) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12712703135 : Int) * (-12712703135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161612820998638828225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P03AtanDown ^ 2) = (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) := pow_two q11EdgeS004G014082P03AtanDown
  have hBridge10 : (q11EdgeS004G014082P03AtanDown ^ 2) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (682186693997699395812126433031388310771077529335685905434341632294760543312890625 : Int) * (161612820998638828225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (110250116064703393594043108518356226746764771267963935927914711318158409978701883038761953287587890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P03AtanP4 * (q11EdgeS004G014082P03AtanDown ^ 2)) = N3.frac (110250116064703393594043108518356226746764771267963935927914711318158409978701883038761953287587890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110250116064703393594043108518356226746764771267963935927914711318158409978701883038761953287587890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (110250116064703393594043108518356226746764771267963935927914711318158409978701883038761953287587890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P03AtanP4 * (q11EdgeS004G014082P03AtanDown ^ 2)) = q11EdgeS004G014082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P03AtanDown ^ 2) 4 q11EdgeS004G014082P03AtanP4 q11EdgeS004G014082P03AtanP5 q11EdgeS004G014082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a198caaabca0f524 : q11EdgeS004G014082P03AtanP6 = N3.frac (17817832272644064620828887230153752800011858742792202332359265672225223221879010963264484263945589287586770030449462890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G014082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P03AtanP6_exact : (q11EdgeS004G014082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G014082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G014082P03AtanP6 = N3.frac (17817832272644064620828887230153752800011858742792202332359265672225223221879010963264484263945589287586770030449462890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a198caaabca0f524
  have hBridge2 : q11EdgeS004G014082P03AtanP5 = N3.frac (110250116064703393594043108518356226746764771267963935927914711318158409978701883038761953287587890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5c9457058ad72658
  have hBridge3 : q11EdgeS004G014082P03AtanDown = N3.frac (-12712703135) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12712703135 : Int) * (-12712703135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161612820998638828225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P03AtanDown ^ 2) = (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanDown) := pow_two q11EdgeS004G014082P03AtanDown
  have hBridge10 : (q11EdgeS004G014082P03AtanDown ^ 2) = N3.frac (161612820998638828225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110250116064703393594043108518356226746764771267963935927914711318158409978701883038761953287587890625 : Int) * (161612820998638828225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (17817832272644064620828887230153752800011858742792202332359265672225223221879010963264484263945589287586770030449462890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P03AtanP5 * (q11EdgeS004G014082P03AtanDown ^ 2)) = N3.frac (17817832272644064620828887230153752800011858742792202332359265672225223221879010963264484263945589287586770030449462890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17817832272644064620828887230153752800011858742792202332359265672225223221879010963264484263945589287586770030449462890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (17817832272644064620828887230153752800011858742792202332359265672225223221879010963264484263945589287586770030449462890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P03AtanP5 * (q11EdgeS004G014082P03AtanDown ^ 2)) = q11EdgeS004G014082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P03AtanDown ^ 2) 5 q11EdgeS004G014082P03AtanP5 q11EdgeS004G014082P03AtanP6 q11EdgeS004G014082P03AtanP5_exact hBridge19
def q11EdgeS004G014082P03AtanSeries : QI := ⟨((-7933820775924614506788292027365822774026143617892425640930695138352476812730615435050955650848546627498719857375010620018727610430259481242071713556239265 : Rat) / (819 * 2 ^ 507)), ((-7933820775612515866292368888920639872567356382937170794999696980919538268910026483440339338083065116591902619647491244307650959115315981596048578098981983 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS004G014082P03AtanShifted : QI := ⟨((72083319273336192727433328498765153510948142509110320738753110657395048233684360575091003871428039281432326623936451680676839336895687420293527929123564401646828745509099 : Rat) / (390529632568359375 * 2 ^ 507)), ((14416663854697002591282018561410378500153344049121743495766996068742853670616085577114498058498690775773878751000195128950911843608366827187869461299211203724576638556113 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS004G014082P03AtanPositive : QI := ⟨((36989082280025336120483270474157356001199267842595067934204111723055391078550954667489119545593743864422048153291914899480882402351620955587130032616393697162064252184623 : Rat) / (78105926513671875 * 2 ^ 507)), ((184945411400275500832211264539140334239815405951457929436513020902825811151368008503905701574344018093268437721014978437283699335012549741309908545920487976599448237520661 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS004G014082P03AtanValue : QI := ⟨((77671485293 : Rat) / 68719476736), ((621371882345 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6814929be356e8f0 : q11EdgeS004G014082P03AtanSeries.lo = N3.frac (-7933820775924614506788292027365822774026143617892425640930695138352476812730615435050955650848546627498719857375010620018727610430259481242071713556239265) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0637f745de3ec407 : q11EdgeS004G014082P03AtanSeries.hi = N3.frac (-7933820775612515866292368888920639872567356382937170794999696980919538268910026483440339338083065116591902619647491244307650959115315981596048578098981983) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P03AtanSeries_exact : atser q11EdgeS004G014082P03AtanRatio = q11EdgeS004G014082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G014082P03AtanRatio q11EdgeS004G014082P03AtanDown q11EdgeS004G014082P03AtanUp q11EdgeS004G014082P03AtanH0 q11EdgeS004G014082P03AtanP6 q11EdgeS004G014082P03AtanSeries
    q11EdgeS004G014082P03AtanDown_exact q11EdgeS004G014082P03AtanUp_exact q11EdgeS004G014082P03AtanH0_exact q11EdgeS004G014082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P03AtanDown = N3.frac (-12712703135) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G014082P03AtanUp = N3.frac (-25425406269) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082P03AtanH0 = N3.frac (158840580641122510267358373695613002367321667984098432358139361692043851101372775409006880606905224941706092447480036387) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_75c1e50f6290657c
  have hBridge7 : q11EdgeS004G014082P03AtanP6 = N3.frac (17817832272644064620828887230153752800011858742792202332359265672225223221879010963264484263945589287586770030449462890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a198caaabca0f524
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-12712703135 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12712703134 rfl
  have hBridge11 : q11EdgeS004G014082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (-12712703135 : Int) * (158840580641122510267358373695613002367321667984098432358139361692043851101372775409006880606905224941706092447480036387 : Int) * (((63 * 2 ^ 429 : Nat) : Int) : Int) = (-2019293147481618446194916485448720950941812590134877271187903706149344770453894884745732678327974755764307233705679281426928973245 : Int) * 549755813888 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanH0) = N3.frac (-2019293147481618446194916485448720950941812590134877271187903706149344770453894884745732678327974755764307233705679281426928973245) (((63 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G014082P03AtanDown) = N3.frac (12712703135) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12712703135) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12712703135 : Int) * (17817832272644064620828887230153752800011858742792202332359265672225223221879010963264484263945589287586770030449462890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (226512812191346375044353980989337079752725784676671589244137948657595477678856103263391778936419260405726747950618932348714599609375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G014082P03AtanDown) * q11EdgeS004G014082P03AtanP6) = N3.frac (226512812191346375044353980989337079752725784676671589244137948657595477678856103263391778936419260405726747950618932348714599609375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (226512812191346375044353980989337079752725784676671589244137948657595477678856103263391778936419260405726747950618932348714599609375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (226512812191346375044353980989337079752725784676671589244137948657595477678856103263391778936419260405726747950618932348714599609375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G014082P03AtanDown) * q11EdgeS004G014082P03AtanP6) / (13 : Rat)) = N3.frac (226512812191346375044353980989337079752725784676671589244137948657595477678856103263391778936419260405726747950618932348714599609375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt33 : ((-2019293147481618446194916485448720950941812590134877271187903706149344770453894884745732678327974755764307233705679281426928973245 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (226512812191346375044353980989337079752725784676671589244137948657595477678856103263391778936419260405726747950618932348714599609375 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (-7933820775924614506788292027365822774026143617892425640930695138352476812730615435050955650848546627498719857375010620018727610430259481242071713556239265 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanH0) - (((-q11EdgeS004G014082P03AtanDown) * q11EdgeS004G014082P03AtanP6) / (13 : Rat))) = N3.frac (-7933820775924614506788292027365822774026143617892425640930695138352476812730615435050955650848546627498719857375010620018727610430259481242071713556239265) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt38 : ((-2019293147481618446194916485448720950941812590134877271187903706149344770453894884745732678327974755764307233705679281426928973245 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (226512812191346375044353980989337079752725784676671589244137948657595477678856103263391778936419260405726747950618932348714599609375 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (-7933820775924614506759751413029713130770555016287769168881851689483216192485854053520098620661010758487532493229021793207606040188481495766133674005458015 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanH0) + (((-q11EdgeS004G014082P03AtanDown) * q11EdgeS004G014082P03AtanP6) / (13 : Rat))) = N3.frac (-7933820775924614506759751413029713130770555016287769168881851689483216192485854053520098620661010758487532493229021793207606040188481495766133674005458015) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-25425406269 : Int) * 549755813888 - (-12712703135 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G014082P03AtanUp - q11EdgeS004G014082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt48 : ((-7933820775924614506759751413029713130770555016287769168881851689483216192485854053520098620661010758487532493229021793207606040188481495766133674005458015 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 507 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (-7933820775612515866292368888920639872567356382937170794999696980919538268910026483440339338083065116591902619647491244307650959115315981596048578098981983 : Int) * ((819 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanH0) + (((-q11EdgeS004G014082P03AtanDown) * q11EdgeS004G014082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G014082P03AtanUp - q11EdgeS004G014082P03AtanDown)) = N3.frac (-7933820775612515866292368888920639872567356382937170794999696980919538268910026483440339338083065116591902619647491244307650959115315981596048578098981983) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G014082P03AtanSeries.lo = N3.frac (-7933820775924614506788292027365822774026143617892425640930695138352476812730615435050955650848546627498719857375010620018727610430259481242071713556239265) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6814929be356e8f0
  have hBridge53 : q11EdgeS004G014082P03AtanSeries.hi = N3.frac (-7933820775612515866292368888920639872567356382937170794999696980919538268910026483440339338083065116591902619647491244307650959115315981596048578098981983) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0637f745de3ec407
  have hInt54 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt56 : (-7933820775924614506788292027365822774026143617892425640930695138352476812730615435050955650848546627498719857375010620018727610430259481242071713556239265 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (-7933820775924614506788292027365822774026143617892425640930695138352476812730615435050955650848546627498719857375010620018727610430259481242071713556239265 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanH0) - (((-q11EdgeS004G014082P03AtanDown) * q11EdgeS004G014082P03AtanP6) / (13 : Rat))) = q11EdgeS004G014082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt60 : (-7933820775612515866292368888920639872567356382937170794999696980919538268910026483440339338083065116591902619647491244307650959115315981596048578098981983 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (-7933820775612515866292368888920639872567356382937170794999696980919538268910026483440339338083065116591902619647491244307650959115315981596048578098981983 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G014082P03AtanDown * q11EdgeS004G014082P03AtanH0) + (((-q11EdgeS004G014082P03AtanDown) * q11EdgeS004G014082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G014082P03AtanUp - q11EdgeS004G014082P03AtanDown)) = q11EdgeS004G014082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_51922942d01e8412 : q11EdgeS004G014082P03AtanShifted.lo = N3.frac (72083319273336192727433328498765153510948142509110320738753110657395048233684360575091003871428039281432326623936451680676839336895687420293527929123564401646828745509099) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ae4a0183c91f07c : q11EdgeS004G014082P03AtanShifted.hi = N3.frac (14416663854697002591282018561410378500153344049121743495766996068742853670616085577114498058498690775773878751000195128950911843608366827187869461299211203724576638556113) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P03AtanShifted_exact : atanS q11EdgeS004G014082P03AtanReduced = q11EdgeS004G014082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G014082P03AtanReduced q11EdgeS004G014082P03AtanRatio q11EdgeS004G014082P03AtanIndex q11EdgeS004G014082P03AtanSeries q11EdgeS004G014082P03AtanShifted
    q11EdgeS004G014082P03AtanIndex_exact q11EdgeS004G014082P03AtanRatio_exact q11EdgeS004G014082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G014082P03AtanSeries.lo = N3.frac (-7933820775924614506788292027365822774026143617892425640930695138352476812730615435050955650848546627498719857375010620018727610430259481242071713556239265) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6814929be356e8f0
  have hBridge9 : q11EdgeS004G014082P03AtanSeries.hi = N3.frac (-7933820775612515866292368888920639872567356382937170794999696980919538268910026483440339338083065116591902619647491244307650959115315981596048578098981983) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0637f745de3ec407
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (-7933820775924614506788292027365822774026143617892425640930695138352476812730615435050955650848546627498719857375010620018727610430259481242071713556239265 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (72083319273336192727433328498765153510948142509110320738753110657395048233684360575091003871428039281432326623936451680676839336895687420293527929123564401646828745509099 : Int) * 1000000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G014082P03AtanSeries.lo) = N3.frac (72083319273336192727433328498765153510948142509110320738753110657395048233684360575091003871428039281432326623936451680676839336895687420293527929123564401646828745509099) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (-7933820775612515866292368888920639872567356382937170794999696980919538268910026483440339338083065116591902619647491244307650959115315981596048578098981983 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (14416663854697002591282018561410378500153344049121743495766996068742853670616085577114498058498690775773878751000195128950911843608366827187869461299211203724576638556113 : Int) * 1000000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G014082P03AtanSeries.hi) = N3.frac (14416663854697002591282018561410378500153344049121743495766996068742853670616085577114498058498690775773878751000195128950911843608366827187869461299211203724576638556113) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G014082P03AtanShifted.lo = N3.frac (72083319273336192727433328498765153510948142509110320738753110657395048233684360575091003871428039281432326623936451680676839336895687420293527929123564401646828745509099) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51922942d01e8412
  have hBridge21 : q11EdgeS004G014082P03AtanShifted.hi = N3.frac (14416663854697002591282018561410378500153344049121743495766996068742853670616085577114498058498690775773878751000195128950911843608366827187869461299211203724576638556113) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ae4a0183c91f07c
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (72083319273336192727433328498765153510948142509110320738753110657395048233684360575091003871428039281432326623936451680676839336895687420293527929123564401646828745509099 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (72083319273336192727433328498765153510948142509110320738753110657395048233684360575091003871428039281432326623936451680676839336895687420293527929123564401646828745509099 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G014082P03AtanSeries.lo) = q11EdgeS004G014082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (14416663854697002591282018561410378500153344049121743495766996068742853670616085577114498058498690775773878751000195128950911843608366827187869461299211203724576638556113 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (14416663854697002591282018561410378500153344049121743495766996068742853670616085577114498058498690775773878751000195128950911843608366827187869461299211203724576638556113 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G014082P03AtanSeries.hi) = q11EdgeS004G014082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G014082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9f2ea915288a0ff4 : q11EdgeS004G014082P03AtanPositive.lo = N3.frac (36989082280025336120483270474157356001199267842595067934204111723055391078550954667489119545593743864422048153291914899480882402351620955587130032616393697162064252184623) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_363112c618c967e9 : q11EdgeS004G014082P03AtanPositive.hi = N3.frac (184945411400275500832211264539140334239815405951457929436513020902825811151368008503905701574344018093268437721014978437283699335012549741309908545920487976599448237520661) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P03AtanPositive_exact : atanP q11EdgeS004G014082P03AtanMagnitude = q11EdgeS004G014082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G014082P03AtanMagnitude q11EdgeS004G014082P03AtanReduced q11EdgeS004G014082P03AtanShifted q11EdgeS004G014082P03AtanPositive
    q11EdgeS004G014082P03AtanReduced_exact q11EdgeS004G014082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P03AtanMagnitude = N3.frac (703255316843949574493) (331532170887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (331532170887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331532170887499999999 rfl
  have hInt7 : (1 : Int) * 331532170887500000000 < (703255316843949574493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371723145956449574492 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G014082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G014082P03AtanShifted.lo = N3.frac (72083319273336192727433328498765153510948142509110320738753110657395048233684360575091003871428039281432326623936451680676839336895687420293527929123564401646828745509099) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51922942d01e8412
  have hBridge24 : q11EdgeS004G014082P03AtanShifted.hi = N3.frac (14416663854697002591282018561410378500153344049121743495766996068742853670616085577114498058498690775773878751000195128950911843608366827187869461299211203724576638556113) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ae4a0183c91f07c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) - (14416663854697002591282018561410378500153344049121743495766996068742853670616085577114498058498690775773878751000195128950911843608366827187869461299211203724576638556113 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (36989082280025336120483270474157356001199267842595067934204111723055391078550954667489119545593743864422048153291914899480882402351620955587130032616393697162064252184623 : Int) * 100000000000000000000 * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082P03AtanShifted.hi) = N3.frac (36989082280025336120483270474157356001199267842595067934204111723055391078550954667489119545593743864422048153291914899480882402351620955587130032616393697162064252184623) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (72083319273336192727433328498765153510948142509110320738753110657395048233684360575091003871428039281432326623936451680676839336895687420293527929123564401646828745509099 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (184945411400275500832211264539140334239815405951457929436513020902825811151368008503905701574344018093268437721014978437283699335012549741309908545920487976599448237520661 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082P03AtanShifted.lo) = N3.frac (184945411400275500832211264539140334239815405951457929436513020902825811151368008503905701574344018093268437721014978437283699335012549741309908545920487976599448237520661) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G014082P03AtanPositive.lo = N3.frac (36989082280025336120483270474157356001199267842595067934204111723055391078550954667489119545593743864422048153291914899480882402351620955587130032616393697162064252184623) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f2ea915288a0ff4
  have hBridge46 : q11EdgeS004G014082P03AtanPositive.hi = N3.frac (184945411400275500832211264539140334239815405951457929436513020902825811151368008503905701574344018093268437721014978437283699335012549741309908545920487976599448237520661) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_363112c618c967e9
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (36989082280025336120483270474157356001199267842595067934204111723055391078550954667489119545593743864422048153291914899480882402351620955587130032616393697162064252184623 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (36989082280025336120483270474157356001199267842595067934204111723055391078550954667489119545593743864422048153291914899480882402351620955587130032616393697162064252184623 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082P03AtanShifted.hi) = q11EdgeS004G014082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (184945411400275500832211264539140334239815405951457929436513020902825811151368008503905701574344018093268437721014978437283699335012549741309908545920487976599448237520661 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (184945411400275500832211264539140334239815405951457929436513020902825811151368008503905701574344018093268437721014978437283699335012549741309908545920487976599448237520661 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082P03AtanShifted.lo) = q11EdgeS004G014082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G014082P03AtanValue_exact : atanI q11EdgeS004G014082P03AtanArgument = q11EdgeS004G014082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G014082P03AtanArgument q11EdgeS004G014082P03AtanMagnitude q11EdgeS004G014082P03AtanPositive q11EdgeS004G014082P03AtanValue
    q11EdgeS004G014082P03AtanMagnitude_exact q11EdgeS004G014082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P03AtanArgument = N3.frac (703255316843949574493) (331532170887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (331532170887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331532170887499999999 rfl
  have hInt7 : (0 : Int) * 331532170887500000000 ≤ (703255316843949574493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 703255316843949574493 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G014082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082P03AtanPositive.lo = N3.frac (36989082280025336120483270474157356001199267842595067934204111723055391078550954667489119545593743864422048153291914899480882402351620955587130032616393697162064252184623) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f2ea915288a0ff4
  have hBridge10 : q11EdgeS004G014082P03AtanPositive.hi = N3.frac (184945411400275500832211264539140334239815405951457929436513020902825811151368008503905701574344018093268437721014978437283699335012549741309908545920487976599448237520661) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_363112c618c967e9
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1242743764688 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (36989082280025336120483270474157356001199267842595067934204111723055391078550954667489119545593743864422048153291914899480882402351620955587130032616393697162064252184623 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16454946445489253265796148185637345544869601354923966045260850634503923112663670430869990308928280209965716542135070225100535509679356634749296491006457595814998806888448 rfl
  have hInt13 : (36989082280025336120483270474157356001199267842595067934204111723055391078550954667489119545593743864422048153291914899480882402351620955587130032616393697162064252184623 : Int) * 1099511627776 < ((1242743764688 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16270967957183356494223411893730375471554102694261459523425863604640773899731696517975202630706918822096981142196859684037024708961758317773604682036742404185001193111551 rfl
  have hBridge14 : (rdn q11EdgeS004G014082P03AtanPositive.lo) = N3.frac (1242743764688) 1099511627776 := root129_rdn_cert (1242743764688 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1242743764690 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (184945411400275500832211264539140334239815405951457929436513020902825811151368008503905701574344018093268437721014978437283699335012549741309908545920487976599448237520661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 82274733321885470398249110032846701336401059821348026424005654255865660793376617300227376120947060197933178602894547318111555962226744422725925261271928779796254541479935 rfl
  have hInt17 : (184945411400275500832211264539140334239815405951457929436513020902825811151368008503905701574344018093268437721014978437283699335012549741309908545920487976599448237520661 : Int) * 1099511627776 ≤ (1242743764690 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 81354838691477578401848690363991903745717460424579101419427916939857824268600217443998588577228934962380309818765102227576245130978830339888580603944071220203745458520064 rfl
  have hBridge18 : (rup q11EdgeS004G014082P03AtanPositive.hi) = N3.frac (1242743764690) 1099511627776 := root129_rup_cert (1242743764690 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G014082P03AtanValue.lo = N3.frac (77671485293) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G014082P03AtanValue.hi = N3.frac (621371882345) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1242743764688 : Int) * 68719476736 = (77671485293 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G014082P03AtanPositive.lo) = q11EdgeS004G014082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1242743764690 : Int) * 549755813888 = (621371882345 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G014082P03AtanPositive.hi) = q11EdgeS004G014082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G014082P03 : EV := ⟨⟨((70600346441 : Rat) / 1099511627776), ((35300173615 : Rat) / 549755813888)⟩, ⟨((1121061021131 : Rat) / 2199023255552), ((1121061022175 : Rat) / 2199023255552)⟩, ⟨((77671485293 : Rat) / 68719476736), ((621371882345 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G014082P03AtU_exact : edge q11EdgeS004G014082P03U q11EdgeS004G014082Y = q11EdgeS004G014082P03 := by
  refine q11Edge082_exact q11EdgeS004G014082P03U q11EdgeS004G014082Y q11EdgeS004G014082P03LogArgument q11EdgeS004G014082P03AtanArgument q11EdgeS004G014082P03LogValue q11EdgeS004G014082P03AtanValue q11EdgeS004G014082P03
    q11EdgeS004G014082P03LogArgument_exact q11EdgeS004G014082P03AtanArgument_exact q11EdgeS004G014082P03LogValue_exact q11EdgeS004G014082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P03U = N3.frac (2109765950531848723479) (1400908216548182761250) := rfl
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
  have hInt17 : 0 < (1400908216548182761250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1400908216548182761249 rfl
  have hInt18 : (0 : Int) * 1400908216548182761250 ≤ (2109765950531848723479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2109765950531848723479 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G014082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1120726573238546209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120726573238546208 rfl
  have hInt22 : (0 : Int) * 1120726573238546209 ≤ (795677210130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795677210130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G014082P03LogValue.lo = N3.frac (1121061021131) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G014082P03LogValue.hi = N3.frac (1121061022175) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1121061021131 : Int) * (2199023255552 : Int) = (1121061021131 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P03LogValue.lo) = N3.frac (1121061021131) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1121061022175 : Int) * (2199023255552 : Int) = (1121061022175 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P03LogValue.hi) = N3.frac (1121061022175) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G014082P03AtanValue.lo = N3.frac (77671485293) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G014082P03AtanValue.hi = N3.frac (621371882345) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1121061021131 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1077962234421 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1077962234421) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1400908216548182761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3080629747083331055513459752960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2109765950531848723479 : Int) * (-1077962234421 : Int) * (3080629747083331055513459752960000 : Int) = (-2274248018140656603285379404670659 : Int) * 1400908216548182761250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2274248018140656603285379404670659) (3080629747083331055513459752960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (601685497477213096779972608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (795677210130000000 : Int) * (77671485293 : Int) * (601685497477213096779972608 : Int) = (482823677535840356391328125 : Int) * 1120726573238546209 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G014082Y * q11EdgeS004G014082P03AtanValue.lo) = N3.frac (482823677535840356391328125) (601685497477213096779972608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3080629747083331055513459752960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (601685497477213096779972608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3080629747083331055513459752960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2274248018140656603285379404670659 : Int) * 601685497477213096779972608 + (482823677535840356391328125 : Int) * 3080629747083331055513459752960000) * (3080629747083331055513459752960000 : Int) = (197809210842846021438220595329341 : Int) * 3080629747083331055513459752960000 * 601685497477213096779972608 := rfl
  have hBridge57 : ((q11EdgeS004G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P03AtanValue.lo)) = N3.frac (197809210842846021438220595329341) (3080629747083331055513459752960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1121061022175 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1077962233377 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1077962233377) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1400908216548182761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3080629747083331055513459752960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2109765950531848723479 : Int) * (-1077962233377 : Int) * (3080629747083331055513459752960000 : Int) = (-2274248015938060950930129337358583 : Int) * 1400908216548182761250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2274248015938060950930129337358583) (3080629747083331055513459752960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (795677210130000000 : Int) * (621371882345 : Int) * (4813483979817704774239780864 : Int) = (3862589420292939079334765625 : Int) * 1120726573238546209 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G014082Y * q11EdgeS004G014082P03AtanValue.hi) = N3.frac (3862589420292939079334765625) (4813483979817704774239780864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3080629747083331055513459752960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3080629747083331055513459752960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2274248015938060950930129337358583 : Int) * 4813483979817704774239780864 + (3862589420292939079334765625 : Int) * 3080629747083331055513459752960000) * (3080629747083331055513459752960000 : Int) = (197809213049420059844120662641417 : Int) * 3080629747083331055513459752960000 * 4813483979817704774239780864 := rfl
  have hBridge77 : ((q11EdgeS004G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P03AtanValue.hi)) = N3.frac (197809213049420059844120662641417) (3080629747083331055513459752960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3080629747083331055513459752960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (70600346441 : Int) * 3080629747083331055513459752960000 ≤ (197809210842846021438220595329341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2370236140518857694045230508015616 rfl
  have hInt80 : (197809210842846021438220595329341 : Int) * 1099511627776 < ((70600346441 : Int)+1) * 3080629747083331055513459752960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 710393606564473361468229244944383 rfl
  have hBridge81 : (rdn ((q11EdgeS004G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P03AtanValue.lo))) = N3.frac (70600346441) 1099511627776 := root129_rdn_cert (70600346441 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3080629747083331055513459752960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((70600347230 : Int)-1) * 3080629747083331055513459752960000 < (197809213049420059844120662641417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 987808214787109162127596917358591 rfl
  have hInt84 : (197809213049420059844120662641417 : Int) * 1099511627776 ≤ (70600347230 : Int) * 3080629747083331055513459752960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2092821532296221893385862835601408 rfl
  have hBridge85 : (rup ((q11EdgeS004G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P03AtanValue.hi))) = N3.frac (70600347230) 1099511627776 := root129_rup_cert (70600347230 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G014082P03.g.lo = N3.frac (70600346441) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (70600346441 : Int) * 1099511627776 = (70600346441 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P03AtanValue.lo))) = q11EdgeS004G014082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G014082P03.g.hi = N3.frac (35300173615) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (70600347230 : Int) * 549755813888 = (35300173615 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P03AtanValue.hi))) = q11EdgeS004G014082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G014082P03.l.lo = N3.frac (1121061021131) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1121061021131 : Int) * 2199023255552 = (1121061021131 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P03LogValue.lo) = q11EdgeS004G014082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G014082P03.l.hi = N3.frac (1121061022175) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1121061022175 : Int) * 2199023255552 = (1121061022175 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P03LogValue.hi) = q11EdgeS004G014082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G014082P03.a.lo = N3.frac (77671485293) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (77671485293 : Int) * 68719476736 = (77671485293 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G014082P03AtanValue.lo = q11EdgeS004G014082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G014082P03.a.hi = N3.frac (621371882345) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (621371882345 : Int) * 549755813888 = (621371882345 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G014082P03AtanValue.hi = q11EdgeS004G014082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G014082P03_exact : edge (q11EdgeS004G014082X - pinnedEdge 3) q11EdgeS004G014082Y = q11EdgeS004G014082P03 := by
  rw [q11EdgeS004G014082P03U_exact]
  exact q11EdgeS004G014082P03AtU_exact

end Li2Lean.P0.Q11Data
end
